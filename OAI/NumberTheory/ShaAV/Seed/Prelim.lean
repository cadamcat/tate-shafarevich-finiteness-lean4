-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Stages

/-!
# Asymptotics for Requests
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open Real Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness

lemma eventual_nat (g c : ℕ) : ∀ᶠ u in largeV g, c ≤ u.Y :=
  ParamV.tendsto_Y.eventually (eventually_ge_atTop c)

lemma eventual_real (g : ℕ) (c : ℝ) : ∀ᶠ u in largeV g, c ≤ u.Y :=
  (tendsto_natCast_atTop_atTop.comp ParamV.tendsto_Y).eventually (eventually_ge_atTop c)

/-- Sufficient conditions on the exceptional set for scalar divisions. -/
def Safe (X : AV) (S : Finset Nat.Primes) : Prop :=
  ∀ q ∉ S, (∀ e : Pad q, X.slack (.fin e) = 1) ∧ (∀ u : ParamV, ¬q.val ∣ u.D)

lemma safe (X : AV) : ∃ S₀, ∀ S : Finset Nat.Primes, S₀ ⊆ S → Safe X S := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have e := mem_cofinite.mp X.slack.cofinite
  refine ⟨insert p e.toFinset, fun S hs q hq => ⟨?_, ?_⟩⟩
  · by_contra hh
    exact hq (hs (Finset.mem_insert_of_mem (e.mem_toFinset.mpr hh)))
  intro u
  rw [u.D_dyadic]
  intro h
  have eq : q = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp
    (q.prop.dvd_of_dvd_pow h))
  exact hq (hs (Finset.mem_insert.mpr (.inl eq)))

variable {X : AV} {F : Amb} {d : X.Defined F} {S : Finset Nat.Primes}
variable {u : ParamV} {p : Nat.Primes} {M : ℕ} {T : Twist (X.auto d)}

lemma p_large (hp : u.P ≤ log p.val) : u.Y ≤ p.val := by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 : ℝ := Nat.cast u.base.t
                                                          let q3 := q2 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
                                                          let q4 := log q3
                                                          let q5 := OAI.NumberTheory.HeckeWeil.Money.scale 278482363070083014751422030602723479017097778822557998357728460800000000 q4
                                                          let q6 := log q2
                                                          let q7 := OAI.NumberTheory.HeckeWeil.Money.scale 2784823630700830147514220306027234790170977788225579983577284608 q6
                                                          let q8 := q7 + OAI.NumberTheory.HeckeWeil.Money.scale 278482363070083014751422030602723479017097778822557998357728460799998267 (log (rexp
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                          let q9 := log (ParamV.P u)
                                                          let q10 : ℝ := Nat.cast (Param.r u.base)
                                                          let q11 := log q10
                                                          let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 2784823630700830147514220306027234790170977788225579983577284608 (log q11)
                                                          let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 2784823630700830147514220306027234790170977788225579983577284608 (log q9) + q12
                                                          let q14 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q2
                                                          let q15 := log q14
                                                          let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 2784823630700830147514220306027234790170977788225579983577284608 q15
                                                          let q17 := q13 + (OAI.NumberTheory.HeckeWeil.Money.scale 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999664268862165146197692120027895530262104868785236876855353674825728
                                                            (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q16)
                                                          let q18 := q5 + q8 + q17
                                                          let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 8183861114813095155335168 q9
                                                          let q20 := q19 + OAI.NumberTheory.HeckeWeil.Money.scale 4017345110647475688854905230852906506305507484456982088253439999999975000000000000000000000000000000000000020726286894852456573940227067016315247343180130017636102751387648
                                                            (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                          let q21 : ℝ := Nat.cast p.val
                                                          let q22 := log q21
                                                          let q23 := log q22
                                                          let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 8183861114813095155335168 q23
                                                          let q25 := OAI.NumberTheory.HeckeWeil.Money.scale 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999664268862165146197692120027895530262104868785236876855353674825728
                                                            (log 1) + q24
                                                          let q26 := q20 + q25
                                                          have q27 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2784823630700830147514220306027234790179161649340393078732619776 2784823630700830147514220306027234790170977788225579983577284607999982670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                          let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 q22 + OAI.NumberTheory.HeckeWeil.Money.scale 278482363070083014751422030602723479017097778822557998357728460799998267
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                          have q29 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q27
                                                          have q30 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q26 _ q29
                                                          have q31 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q30
                                                          let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 2784823630700830147514220306027234790179161649340393078732619776 1 + q28
                                                          let q33 := q32 + q26
                                                          let q34 := q33 + q18
                                                          let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 2784823630700830147514220306027234790170977788225579983577284607999982670000000000000000000000000000000000002784823630700830147514220306027234790179161649340393078732619776 1 + q28 + q26
                                                          have q36 := OAI.NumberTheory.HeckeWeil.Money.payScale 278482363070083014751422030602723479017097778822557998357728460799998267 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q34
                                                            (q35 + q18) 1 q31
                                                          have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 278482363070083014751422030602723479017097778822557998357728460799998267 278482363070083014751422030602723479017097778822557998357728460799998267
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                          have q38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 q22) _ q37
                                                          have q39 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2784823630700830147514220306027234790179161649340393078732619776 1) _ q38
                                                          have q40 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q26 _ q39
                                                          have q41 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q40
                                                          have q42 := OAI.NumberTheory.HeckeWeil.Money.payScale 278482363070083014751422030602723479017097778822557998357728460799998267 1 q34
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 2784823630700830147514220306027234790179161649340393078732619776 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733 q22 + OAI.NumberTheory.HeckeWeil.Money.scale 556964726140166029502844061205446958034195557645115996715456921599996534
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q26 + q18)
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q41
                                                          have q43 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q36 q42 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                          have q44 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 278482363070083014751422030602723479017097778822557998357728460799998267 q8 _ q5 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 278482363070083014751422030602723479017097778822557998357728460799998267 _ _ q7 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 278482363070083014751422030602723479017097778822557998357728460799998267 278482363070083014751422030602723479017097778822557998357728460799998267 _)))
                                                          have q45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q33 _ q44
                                                          have q46 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q41 q45 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
                                                          have q47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q32 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 2784823630700830147514220306027234790170977788225579983577284608 q25 _ q20 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2784823630700830147514220306027234790170977788225579983577284608 _ _ q24 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999664268862165146197692120027895530262104868785236876855353674825728 2784823630700830147514220306027234790170977788225579983577284608 _)))
                                                          let q48 := q7 + OAI.NumberTheory.HeckeWeil.Money.scale 556964726140166029502844061205446958034195557645115996715456921599996534 (log (rexp
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                          let q49 := q5 + q48 + q17
                                                          have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q49 _ q47
                                                          have q51 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
                                                          have q52 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 2784823630700830147514220306027234790170977788225579983577284608 _) q50 q51
                                                          have q53 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q46 q52
                                                          have q54 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q43 q53
                                                          let q55 := OAI.NumberTheory.HeckeWeil.Money.scale 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999667053685795847027839634248201557496895039763025102435337252110336
                                                            (log 1) + q24
                                                          let q56 := q32 + (q20 + q55)
                                                          have q57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q56 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 278482363070083014751422030602723479017097778822557998357728460800000000 _ _ q17 q4
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 278482363070083014751422030602723479017097778822557998357728460800000000 _ q5 q48 q4
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 278482363070083014751422030602723479017097778822557998357728460800000000 q4)))
                                                          let q58 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q4
                                                          let q59 := q58 + q48
                                                          let q60 := q56 + (q59 + q17)
                                                          have q61 := OAI.NumberTheory.HeckeWeil.Money.payScale 2784823630700830147514220306027234790170977788225579983577284608 100000000 q60 (q56 + q49) q4 q57
                                                          have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 2784823630700830147514220306027234790170977788225579983577284608 q48 _ q58 q6
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2784823630700830147514220306027234790170977788225579983577284608 q7 _ _ q6
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2784823630700830147514220306027234790170977788225579983577284608 2784823630700830147514220306027234790170977788225579983577284608 q6)))
                                                          have q63 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q56 _ q62
                                                          have q64 := OAI.NumberTheory.HeckeWeil.Money.payScale 2784823630700830147514220306027234790170977788225579983577284608 1 q60
                                                            (q56 + (q58 + (OAI.NumberTheory.HeckeWeil.Money.scale 5569647261401660295028440612054469580341955576451159967154569216 q6 + OAI.NumberTheory.HeckeWeil.Money.scale 556964726140166029502844061205446958034195557645115996715456921599996534
                                                            (log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) + q17)) q6 q63
                                                          have q65 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                                          have q66 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q65
                                                          have q67 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q66
                                                          have q68 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q61 q64 q67
                                                          have q69 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999661484038534445367544605807589503027314697807448651275370097541120 2784823630700830147514220306027234790170977788225579983577284608
                                                            (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q69
                                                          have q71 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q13 _ q70
                                                          have q72 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q71
                                                          have q73 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q56 _ q72
                                                          have q74 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q73 q63
                                                          have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2784823630700830147514220306027234790170977788225579983577284608 2784823630700830147514220306027234790170977788225579983577284608 q15
                                                          have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999661484038534445367544605807589503027314697807448651275370097541120
                                                            (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q75
                                                          have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q13 _ q76
                                                          have q78 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q77
                                                          have q79 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q56 _ q78
                                                          have q89 := fun (q80 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                            (q81 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                                            have q83 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q80 :);
                                                            have q84 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q81 :); have q87 := (fun (q82 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                            have q85 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q84 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q82) :);
                                                            have q86 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q83 q85 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q86 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q87 :)
                                                          have q90 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q89 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                          have q91 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                                          have q92 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                                          have q93 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                          have q94 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                                          have q95 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q94 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                          have q96 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q92 q95
                                                          have q97 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q96 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                                          have q98 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q91 q97
                                                          have q99 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q98
                                                          have q100 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q99 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                                          have q101 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q100 (Param.t_big u.base)
                                                          have q102 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q101
                                                          have q103 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q90 q102
                                                          have q104 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q103
                                                          have q105 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q74 q79 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q104)
                                                          have q106 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q68 q105
                                                          have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q32 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4017345110647475688854905230852906506305507484456982088253439999999975000000000000000000000000000000000000004017345110647475688854905230852906506317313400664156201287680000 _ q20 q55 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 4017345110647475688854905230852906506305507484456982088253439999999975000000000000000000000000000000000000004017345110647475688854905230852906506317313400664156201287680000 _ _ q19 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 16708941784204980885085321836163408741025866729353479901463707648 4017345110647475688854905230852906506305507484456982088253439999999975000000000000000000000000000000000000004017345110647475688854905230852906506317313400664156201287680000 _)))
                                                          let q108 := OAI.NumberTheory.HeckeWeil.Money.scale 5569647261401660295028440612054469580341955576451159967154569216 q15
                                                          let q109 := q59 + (q13 + (OAI.NumberTheory.HeckeWeil.Money.scale 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999661484038534445367544605807589503027314697807448651275370097541120
                                                            (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q108))
                                                          have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _ q107
                                                          let q111 := q19 + OAI.NumberTheory.HeckeWeil.Money.scale 16708941784204980885085321836163408741025866729353479901463707648 (log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q55
                                                          let q112 := q32 + q111 + q109
                                                          have q113 := OAI.NumberTheory.HeckeWeil.Money.payScale 401734511064747568885490523085290650630550748445698208825343999999997500000000000000000000000000000000000000401734511064747568885490523085290650631731340066415620128768 10000 q112
                                                            (q56 + q109) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q110
                                                          have q114 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2784823630700830147514220306027234790170977788225579983577284607999982670000000000000000000000000000000000002784823630700830147514220306027234790179161649340393078732619776 q32 _ q111 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2784823630700830147514220306027234790170977788225579983577284607999982670000000000000000000000000000000000002784823630700830147514220306027234790179161649340393078732619776 _ _ q28 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2784823630700830147514220306027234790179161649340393078732619776 2784823630700830147514220306027234790170977788225579983577284607999982670000000000000000000000000000000000002784823630700830147514220306027234790179161649340393078732619776 _)))
                                                          let q115 := OAI.NumberTheory.HeckeWeil.Money.scale 2784823630700830147514220306027234790170977788225579983577284607999982670000000000000000000000000000000000005569647261401660295028440612054469580358323298680786157465239552 1 + q28
                                                          have q116 := OAI.NumberTheory.HeckeWeil.Money.payScale 401734511064747568885490523085290650630550748445698208825343999999997500000000000000000000000000000000000000401734511064747568885490523085290650631731340066415620128768 6932 q112
                                                            (q115 + q111 + q109) 1 q114
                                                          have q117 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q113 q116 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                          have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8183861114813095155335168 q9
                                                          have q119 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 16708941784204980885085321836163408741025866729353479901463707648 (log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q118
                                                          have q120 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q55 _ q119
                                                          have q121 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q115 _ q120
                                                          have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _ q121
                                                          let q123 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q9
                                                          let q124 := q123 + OAI.NumberTheory.HeckeWeil.Money.scale 16708941784204980885085321836163408741025866729353479901463707648 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8183861114813095155335168 8183861114813095155335168 q23
                                                          have q126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999667053685795847027839634248201557496895039763025102435337252110336
                                                            (log 1)) _ q125
                                                          have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q126
                                                          have q128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q115 _ q127
                                                          have q129 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _ q128
                                                          have q130 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                                          have q131 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q2 q130
                                                          have q132 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q10
                                                          have q133 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                                                          have q134 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q133 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q2 q2 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)))
                                                          have q135 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q132 q134
                                                          have q136 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q135 (Param.r_eq u.base)
                                                          have q137 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q131 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q136)
                                                          have q138 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q137
                                                          have q139 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                                                          have q140 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q10 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q139
                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _ q132 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q10 99))
                                                          have q141 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                                                          have q142 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q140 q141
                                                          have q143 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q142 (@And.left _ _ (@ParamV.P_bounds u))
                                                          have q144 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q138 q143
                                                          have q145 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q144 hp
                                                          have q146 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q122 q129 q145
                                                          have q147 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q117 q146
                                                          have q148 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q106 q147
                                                          have q149 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q54 q148
                                                          have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999661484038534445367544605807589503027314697807448651275370097541120
                                                            (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q108 _ q150
                                                          have q152 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q13 _ q151
                                                          have q153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q152
                                                          let q154 := OAI.NumberTheory.HeckeWeil.Money.scale 16367722229626190310670336 q23
                                                          have q155 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (q115 + (q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999667053685795847027839634248201557496895039763025102435337252110336
                                                            (log 1) + q154))) _ q153
                                                          have q156 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999667053685795847027839634248201557496895039763025102435337252110336 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999661484038534445367544605807589503027314697807448651275370097541120
                                                            (log 1)
                                                          have q157 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q154 _ q156
                                                          have q158 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q157
                                                          have q159 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q115 _ q158
                                                          have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q59 + (q13 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q108))) _ q159
                                                          have q161 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q171 := fun (q162 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                            (q163 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                                            have q165 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _)))
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q162 :); have q166 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q163 :); have q169 := (fun (q164 : 1 ≤ log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q167 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q166 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q164) :); have q168 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q165 q167 :);
                                                            (OAI.NumberTheory.HeckeWeil.Money.crash _ q168 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q169 :)
                                                          have q172 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q171 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                          have q173 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q161 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q90 q172
                                                          have q174 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q155 q160 q173
                                                          let q175 := OAI.NumberTheory.HeckeWeil.Money.scale 8034690221294951377709810461705813012611014968913964176506879999999949999999999999999999999999999999999999328537724330292395384240055791060524209737570473753710707349651456
                                                            (log 1) + q154
                                                          let q176 := q115 + (q124 + q175)
                                                          have q177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q75
                                                          have q178 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q13 _ q177
                                                          have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q178
                                                          have q180 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q176 _ q179
                                                          let q181 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q16
                                                          have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2784823630700830147514220306027234790170977788225579983577284608 2784823630700830147514220306027234790170977788225579983577284608
                                                            (log q11)
                                                          have q183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2784823630700830147514220306027234790170977788225579983577284608 (log q9)) _ q182
                                                          have q184 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q181 _ q183
                                                          have q185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q184
                                                          have q186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q176 _ q185
                                                          have q187 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q14
                                                          have q188 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q11
                                                          let q190 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q2)
                                                          have q193 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q190) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q14)
                                                          have q194 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q11) _ q193
                                                          have q195 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q190
                                                          have q196 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q14) _ q195
                                                          have q197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q11) _ q196
                                                          have q203 := fun (q189 : q190 = q14) (q191 : q190 ≤ q11) => have q198 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q194 q197
                                                            (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q189) :); have q201 := (fun (q192 : q11 < q14) => have q199 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q190 q11 q197 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q11)) q191)
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q11 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q11)) q194 q192) :);
                                                            have q200 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q198 q199 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q200 :) :);
                                                            (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q201 :)
                                                          have q204 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q205 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q204 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q130)
                                                          have q206 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q131 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q136)
                                                          have q207 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q203 q205 q206
                                                          have q208 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q187 _ _ _ q188 q103 q207
                                                          have q209 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q180 q186 q208
                                                          have q210 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q174 q209
                                                          have q211 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q115 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 16708941784204980885085321836163408741025866729353479901463707648 _ q124 q175 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 16708941784204980885085321836163408741025866729353479901463707648 _ _ q123 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 16708941784204980885085321836163408741025866729353479901463707648 _)))
                                                          let q212 := q13 + q181
                                                          let q213 := q59 + q212
                                                          have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q213 _ q211
                                                          let q215 := q115 + (q123 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q175)
                                                          have q216 := OAI.NumberTheory.HeckeWeil.Money.payScale 2784823630700830147514220306027234790170977788225579983577284608 6 (q215 + q213) (q176 + q213) (log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q214
                                                          have q217 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q216 q186
                                                          have q218 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2784823630700830147514220306027234790170977788225579983577284608 q13 _ q181 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2784823630700830147514220306027234790170977788225579983577284608 _ _ q12 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2784823630700830147514220306027234790170977788225579983577284608 2784823630700830147514220306027234790170977788225579983577284608 _)))
                                                          have q219 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q215 _ q218
                                                          let q221 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q11
                                                          have q223 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q11
                                                          have q228 := fun (q220 : 0 < q221) => have q226 := (fun (q222 : q11 ≤ 0) => have q224 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q223 q222 :);
                                                            (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q224 q220 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q226 :)
                                                          let q230 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q221
                                                          let q231 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q11
                                                          let q236 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q11
                                                          let q237 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q14 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q190
                                                          let q238 := q236 + q230 + q237
                                                          have q239 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q238 (q231 + q230 + q237) q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q11
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q231 q230 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q11)))
                                                          have q240 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q238 (q236 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q221 + q237) q221
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q237 q221 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q230 _ q236 q221 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q221)))
                                                          have q242 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q14
                                                          have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q190) _ q242
                                                          have q244 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q236 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q221) _ q243
                                                          have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q190
                                                          have q246 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q14) _ q245
                                                          have q247 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q236 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q221) _ q246
                                                          have q257 := fun (q229 : q230 = q231) (q232 : q190 = q14) (q233 : q190 ≤ q11) (q234 : 0 < q14) => have q241 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q239 q240
                                                            (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q229) :); have q248 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q244 q247
                                                            (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q232) :); have q249 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q241 q248 :);
                                                            have q250 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q247 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q11
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q236 q231 _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q11))) q233 :); have q255 := (fun (q235 : q221 ≤ 0) =>
                                                            have q251 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q237 q221
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q230 _ q231 q221 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q221))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q235 :);
                                                            have q252 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q14 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q237 _ q14 q243) q234) q251 :); have q253 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q250 q252 :);
                                                            have q254 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q249 q253 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q254 :) :);
                                                            (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q255 :)
                                                          have q258 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q11
                                                          have q259 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q257 q258 q205 q206 q103
                                                          have q260 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q228 q259
                                                          let q262 := log (q10 ^ 100)
                                                          let q268 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q9
                                                          let q269 := q268 + q236
                                                          let q270 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q262
                                                          let q271 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q14 + (q270 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q190)
                                                          let q272 := q268 + q231
                                                          let q273 := q272 + q271
                                                          have q274 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q269 + q271) q273 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q11
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q236 q231 _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q11)))
                                                          have q275 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q262
                                                          have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q190) _ q275
                                                          have q277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q14) _ q276
                                                          have q278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q269 _ q277
                                                          have q280 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 q190
                                                          have q281 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q262) _ q280
                                                          have q282 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q14) _ q281
                                                          have q283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q269 _ q282
                                                          let q288 := q268 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q11
                                                          have q289 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q14) _ q276
                                                          have q290 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q289
                                                          have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q11) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9)
                                                          have q292 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q14 + (q270 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q190)) _ q291
                                                          have q294 := OAI.NumberTheory.HeckeWeil.Money.payZero 36
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 2 q9 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q11 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q14 + (q270 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q190)))
                                                          have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q14
                                                          have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q270 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q190) _ q295
                                                          have q297 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q9 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q11) _ q296
                                                          have q299 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 q11
                                                          have q300 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q268 _ q299
                                                          have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q271 _ q300
                                                          have q302 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (q288 + q271) q273 q11 q301
                                                          have q309 := fun (q261 : q262 = q231) (q263 : q190 = q14) (q264 : q190 ≤ q11) (q265 : q262 ≤ q9) (q266 : 0 < q14) =>
                                                            have q279 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q274 q278 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q261) :);
                                                            have q284 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q269 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 _ _ _ q14
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q14))) q283 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q263) :);
                                                            have q285 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q283 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q269 _ _ q11
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q236 _ q268 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q11))) q264 :);
                                                            have q286 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q284 q285 :); have q287 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q279 q286 :);
                                                            have q293 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q290 q292 q265 :); have q298 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q294 q297 q266 :);
                                                            have q307 := (fun (q267 : q9 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q11) => have q303 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q288 _ q271 q9 q291) q302 q267 :); have q304 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q298 q303 :);
                                                            have q305 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q293 q304 :); have q306 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q287 q305 :);
                                                            (OAI.NumberTheory.HeckeWeil.Money.crash _ q306 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q307 :)
                                                          have q310 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q10 100
                                                          have q311 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q138 q143
                                                          have q312 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q309 q310 q205 q206 q311 q103
                                                          have q313 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 q11) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q11 _ q188 6) _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q9) q260 q312
                                                          have q314 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q217 q219 q313
                                                          let q315 := OAI.NumberTheory.HeckeWeil.Money.scale 5569647261401660295028440612054469580341955576451159967154569216 (log q9) + q12 + q181
                                                          have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q315 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 278482363070083014751422030602723479017097778822557998357728460799998267 q8 q48 q58 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 278482363070083014751422030602723479017097778822557998357728460799998267 _ _ q7 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 278482363070083014751422030602723479017097778822557998357728460799998267 278482363070083014751422030602723479017097778822557998357728460799998267 _)))
                                                          have q317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q215 _ q316
                                                          have q318 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q215 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 278482363070083014751422030602723479017097778822557998357728460799998267 _ _ q315 q4
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 278482363070083014751422030602723479017097778822557998357728460799998267 q58 _ q8 q4
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 278482363070083014751422030602723479017097778822557998357728460799998267 q4)))
                                                          let q320 : ℝ := Nat.cast u.Y
                                                          have q323 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q320
                                                          have q324 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q323
                                                          have q325 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _
                                                            (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)
                                                          have q326 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q320) _ q325
                                                          have q334 := fun (q319 : q320 ≤ q3) (q321 : rexp
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q320) =>
                                                            have q327 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q324 q326 q319 :); have q329 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q324 q321 :);
                                                            have q332 := (fun (q322 : q3 < rexp
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) =>
                                                            have q328 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q326 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q322 :); have q330 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q328 q329 :);
                                                            have q331 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q327 q330 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q331 :) :);
                                                            (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q332 :)
                                                          have q335 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q320
                                                          have q336 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
                                                          have q337 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
                                                          have q338 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
                                                          have q339 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
                                                          have q340 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
                                                          have q341 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q339 q340
                                                          have q342 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
                                                          have q343 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                                                          have q344 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q342 q343
                                                          have q345 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q341 q344
                                                          have q346 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q338 q345
                                                          have q347 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q346
                                                          have q348 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
                                                          have q349 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q347 q348
                                                          have q350 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q92 q349
                                                          have q351 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
                                                          have q352 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q350 q351
                                                          have q353 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q337 q352
                                                          have q354 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q336 q353
                                                          have q355 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q354
                                                          have q356 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q335 q355
                                                          have q357 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q356 (ParamV.y_small u)
                                                          have q358 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q334 q357 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q320 _ q320 q99 q335) (@ParamV.y_big u))
                                                          have q359 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3)
                                                            (@exp_pos _) q358
                                                          have q360 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q317 q318 q359
                                                          have q361 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q314 q360
                                                          have q362 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q210 q361
                                                          let q363 := OAI.NumberTheory.HeckeWeil.Money.scale 278482363070083014751422030602723479017097778822557998357728460799998267 q4 + q8
                                                          let q364 := q363 + q315
                                                          let q365 := OAI.NumberTheory.HeckeWeil.Money.scale 2784823630700830147514220306027234790170977788225579983577284607999982670000000000000000000000000000000000005569647261401660295028440612054469580350139437565973062309904384 1 + q28
                                                          let q366 := q123 + OAI.NumberTheory.HeckeWeil.Money.scale 589238000266542851184132096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q367 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 8034690221294951377709810461705813012611014968913964176506879999999949999999999999999999999999999999999999328537724330292395384240055791060524209737570473753710707349651456
                                                            (log 1)) _ q125
                                                          have q368 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q366 _ q367
                                                          have q369 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q365 _ q368
                                                          have q370 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q369
                                                          have q371 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2784823630700830147514220306027234790170977788225579983577284607999982670000000000000000000000000000000000005569647261401660295028440612054469580350139437565973062309904384 8183861114813095155335168 1
                                                          have q372 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q371
                                                          have q373 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q366 + q175) _ q372
                                                          have q374 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q373
                                                          have q375 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q370 q374
                                                          have q376 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q115 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589238000266542851184132096 _ q366 q175 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 589238000266542851184132096 _ _ q123 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589238000266542851184132096 _)))
                                                          have q377 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q376
                                                          let q378 := q215 + q364
                                                          have q379 := OAI.NumberTheory.HeckeWeil.Money.payScale 8183861114813095155335168 72 q378 (q115 + (q366 + q175) + q364) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q377
                                                          have q380 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q379
                                                          have q381 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q375 q380
                                                          let q382 := OAI.NumberTheory.HeckeWeil.Money.scale 8034690221294951377709810461705813012611014968913964176506879999999949999999999999999999999999999999999999328537724330292395384240055791060524209737570473753710707349651456
                                                            (log 1) + q24
                                                          let q383 := q366 + q382
                                                          have q384 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 4722366482869645213696 (q365 + q383 + q364) q378 (q23 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 72 (log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q381
                                                          have q385 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 q22
                                                          have q386 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 278482363070083014751422030602723479017097778822557998357728460799998267
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q385
                                                          have q387 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 2784823630700830147514220306027234790170977788225579983577284607999982670000000000000000000000000000000000005569647261401660295028440612054469580350139437565973062309904384 1) _ q386
                                                          have q388 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q383 _ q387
                                                          have q389 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q388
                                                          have q390 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q22
                                                          have q391 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q144 hp
                                                          have q392 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q390 72 q391
                                                          have q393 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q384 q389 q392
                                                          have q394 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q363 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2784823630700830147514220306027234790170977788225579983577284608 q13 _ q181 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2784823630700830147514220306027234790170977788225579983577284608 _ _ q12 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2784823630700830147514220306027234790170977788225579983577284608 2784823630700830147514220306027234790170977788225579983577284608 _)))
                                                          let q395 := OAI.NumberTheory.HeckeWeil.Money.scale 3466 q22 + OAI.NumberTheory.HeckeWeil.Money.scale 278482363070083014751422030602723479017097778822557998357728460799998267
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                          let q396 := OAI.NumberTheory.HeckeWeil.Money.scale 2784823630700830147514220306027234790170977788225579983577284607999982670000000000000000000000000000000000002784823630700830147514220306027234790179161649340393078732619776 1 + q395
                                                          let q397 := q123 + OAI.NumberTheory.HeckeWeil.Money.scale 356457424729706258881820199171486053142474394893140780749076561920 (log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q382
                                                          let q398 := q396 + q397
                                                          have q399 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q398 _ q394
                                                          have q400 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2784823630700830147514220306027234790170977788225579983577284608 q396 _ q397 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2784823630700830147514220306027234790170977788225579983577284608 _ _ q395 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2784823630700830147514220306027234790170977788225579983577284607999982670000000000000000000000000000000000002784823630700830147514220306027234790179161649340393078732619776 2784823630700830147514220306027234790170977788225579983577284608 _)))
                                                          have q401 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q399 q400
                                                          let q402 := OAI.NumberTheory.HeckeWeil.Money.scale 2784823630700830147514220306027234790170977788225579983577284607999982670000000000000000000000000000000000005569647261401660295028440612054469580350139437565973062309904384 1 + q395
                                                          have q403 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q402 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 356457424729706258881820199171486053141885156892874237897892429824 q366 _ q382 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 356457424729706258881820199171486053141885156892874237897892429824 _ _ q123 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589238000266542851184132096 356457424729706258881820199171486053141885156892874237897892429824 _)))
                                                          have q404 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q403
                                                          let q405 := q402 + q383 + q364
                                                          have q406 := OAI.NumberTheory.HeckeWeil.Money.payScale 2784823630700830147514220306027234790170977788225579983577284608 128 q405 (q402 + q397 + q364) (log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q404
                                                          have q407 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q406
                                                          have q408 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q401 q407
                                                          let q409 := q363 + q212
                                                          have q410 := OAI.NumberTheory.HeckeWeil.Money.payScale 8183861114813095155335168 340282366920938463463374607431768211456 (q398 + q409) q405
                                                            (log q9 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q408
                                                          have q411 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q409 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8183861114813095155335168 q397 _ q396 q9
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8183861114813095155335168 _ _ q382 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8183861114813095155335168 q123 q19 _ q9 q118)))
                                                          let q418 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q14 + (q270 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q190)
                                                          let q419 := q272 + q418
                                                          have q420 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q269 + q418) q419 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q269 q272 _ q11
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q236 q231 q268 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q11)))
                                                          have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q190
                                                          have q423 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q262) _ q422
                                                          have q424 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q14) _ q423
                                                          have q425 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q269 _ q424
                                                          let q430 := q268 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q11
                                                          have q431 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q190) _ q275
                                                          have q432 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q14) _ q431
                                                          have q433 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q430 _ q432
                                                          have q434 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q11) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9)
                                                          have q435 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q14 + (q270 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q190)) _ q434
                                                          have q437 := OAI.NumberTheory.HeckeWeil.Money.payZero 68
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 2 q9 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q11 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q14 + (q270 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q190)))
                                                          have q438 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q14
                                                          have q439 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q270 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q190) _ q438
                                                          have q440 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q9 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q11) _ q439
                                                          have q442 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q11
                                                          have q443 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q268 _ q442
                                                          have q444 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q418 _ q443
                                                          have q445 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q430 + q418) q419 q11 q444
                                                          have q452 := fun (q412 : q262 = q231) (q413 : q190 = q14) (q414 : q190 ≤ q11) (q415 : q262 ≤ q9) (q416 : 0 < q14) =>
                                                            have q421 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q420 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q418 _ q269 q262
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q262 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q270 _ _ q262 q275))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q412) :);
                                                            have q426 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q269 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 _ _ _ q14
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q14))) q425 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q413) :);
                                                            have q427 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q425 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q269 _ _ q11
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q236 _ q268 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q11))) q414 :);
                                                            have q428 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q426 q427 :); have q429 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q421 q428 :);
                                                            have q436 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q433 q435 q415 :); have q441 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q437 q440 q416 :);
                                                            have q450 := (fun (q417 : q9 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q11) => have q446 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q430 _ q418 q9 q434) q445 q417 :); have q447 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q441 q446 :);
                                                            have q448 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q436 q447 :); have q449 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q429 q448 :);
                                                            (OAI.NumberTheory.HeckeWeil.Money.crash _ q449 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q450 :)
                                                          have q453 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q452 q310 q205 q206 q311 q103
                                                          have q454 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q11) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q11 _ q188 5) _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q9) q260 q453
                                                          have q455 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q9) 128 q454
                                                          have q456 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q410 q411 q455
                                                          have q457 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q393 q456
                                                          have q458 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999664268862165146197692120027895530262104868785236876855353674825728 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999664268862165146197692120027895530262104868785236876855353674825728
                                                            (log 1)
                                                          have q459 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ q458
                                                          have q460 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q19 + OAI.NumberTheory.HeckeWeil.Money.scale 356457424729706258881820199171486053142474394893140780749076561920 (log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q459
                                                          have q461 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q396 _ q460
                                                          have q462 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q409 _ q461
                                                          have q463 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q396 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999664268862165146197692120027895530262104868785236876855353674825728 _ q20 q25 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999664268862165146197692120027895530262104868785236876855353674825728 _ _ q19 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 356457424729706258881820199171486053142474394893140780749076561920 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999664268862165146197692120027895530262104868785236876855353674825728 _)))
                                                          have q464 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q409 _ q463
                                                          let q465 := q396 + q26
                                                          have q466 := OAI.NumberTheory.HeckeWeil.Money.payScale 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999664268862165146197692120027895530262104868785236876855353674825728 1
                                                            (q396 + (q19 + OAI.NumberTheory.HeckeWeil.Money.scale 356457424729706258881820199171486053142474394893140780749076561920 (log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q25) + q409) (q465 + q409) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q464
                                                          have q467 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q363 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999664268862165146197692120027895530262104868785236876855353674825728 q181 _ q13 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999664268862165146197692120027895530262104868785236876855353674825728 _ _ q16 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4017345110647475688854905230852906506305507484456982088253439999999974999999999999999999999999999999999999664268862165146197692120027895530262104868785236876855353674825728 _)))
                                                          have q468 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q465 _ q467
                                                          have q469 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q466 q468
                                                          have q470 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q161 1
                                                          have q476 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
                                                          have q477 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q476
                                                          have q483 := fun (q471 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                            (q472 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                                            have q474 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q471 :);
                                                            have q475 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _)))
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q472 :); have q481 := (fun (q473 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q478 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q477 q473 :); have q479 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q475 q478 :);
                                                            have q480 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q474 q479 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q480 :) :);
                                                            (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q481 :)
                                                          have q484 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q483 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                          have q485 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q470 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q484
                                                          have q486 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q462 q469 q485
                                                          have q487 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 q363 _ q17 q4
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q5 q8 q4
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 278482363070083014751422030602723479017097778822557998357728460799998267 1733 q4)))
                                                          have q488 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q21
                                                          have q497 := fun (q489 : 0 < q22) (q490 : 0 ≤ q21) => have q495 := (fun (q491 : q21 ≤ 0) => have q492 := (OAI.NumberTheory.HeckeWeil.Money.DB.logZero _ q490 q491 :);
                                                            have q493 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q492 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q489 q493 :) :);
                                                            (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q495 :)
                                                          have q498 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q21
                                                          have q499 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q498
                                                          have q500 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q497 q391 q499
                                                          have q504 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q21) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)
                                                          have q505 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q320) _ q504
                                                          have q506 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q21)
                                                          have q507 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q320) _ q506
                                                          have q513 := fun (q501 : q320 ≤ q3) (q502 : q21 < q320) => have q511 := (fun (q503 : q3 < q21) => have q508 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q505 q507 q503 :);
                                                            have q509 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q508 (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q21 q320 q507
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q320 q323) q502) :); have q510 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q320 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q320 q323) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q3
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q3 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3))) q501) q509 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q510 :) :);
                                                            (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q511 :)
                                                          have q514 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q335 q498
                                                          have q524 := fun (q1 : ¬u.Y ≤ p.val) => have q515 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q514 q1 :);
                                                            have q516 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q515 :); have q517 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q513 q357 q516 :);
                                                            have q518 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q488 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q500 q517 :);
                                                            have q519 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 q35 q465 _ q22
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q396 q26 q22 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q28 q395 _ q22 q386))) q487 q518 :);
                                                            have q520 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q486 q519 :); have q521 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q457 q520 :);
                                                            have q522 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q362 q521 :); have q523 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q149 q522 :);
                                                            (OAI.NumberTheory.HeckeWeil.Money.crash _ q523 :)
                                                          exact Classical.byContradiction q524)

lemma Input.money {C : ℝ} (h : Input S u p M T) (hc : C ≤ u.Y) :
    C * (1 + log M)^2 ≤ u.P ^ 207 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := log (Nat.cast M)
   let q3 := 1 + q2
   have q4 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
   let q5 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q2
   have q6 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (OAI.NumberTheory.HeckeWeil.Money.scale 13864 1 + q5 + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)))
   have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log 1)
   have q8 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q7
   have q9 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13864 1 + q5) _ q8
   have q10 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q6 q9 q4
   let q11 := OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + q5
   let q12 := q11 + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1))
   let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 13864 1 + q5 + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1))
   have q14 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 6931 q12 q13 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 _ _ q5 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 13862 _)))
   have q15 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 10000 q12 (q11 + (OAI.NumberTheory.HeckeWeil.Money.scale 40000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1))) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 20000 _ _ q11 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20000 20000 _)))
   have q16 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q14 q15 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
   have q17 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q10 q16
   let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 13866 1 + q5 + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1))
   have q19 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 6932 q12 q18 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13864 q11 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13864 _ _ q5 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 13864 _)))
   have q20 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q15 q19 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q21 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 q13 q18 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q5 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 13864 2 _)))
   have q22 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13864 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2)
   have q23 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1)) _ q22
   have q24 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q23
   let q26 := log q2
   let q29 := -q2
   have q33 := fun (q25 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 < q26) (q27 : q2 < 0) => have q31 := (fun (q28 : q29 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 1) =>
     OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q29 q26 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.left q2) _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) 1) q27 q28) q25 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q31 :)
   let q35 := log q3
   have q38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q26) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q35)
   have q39 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)) _ q38
   have q40 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q35) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q26)
   have q41 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)) _ q40
   let q43 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q26 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q35
   have q44 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + q43)
     (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + q43) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
   have q45 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q44 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q43 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ q7))
   have q51 := fun (q34 : q35 ≤ q26) (q36 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 < q35) => have q42 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q39 q41 q34 :);
     have q49 := (fun (q37 : q26 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) => have q46 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q41 q45 q37 :);
     have q47 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q46 (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q35 q45 q39 q36) :); have q48 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q42 q47 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q48 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q49 :)
   let q53 := q3 ^ 2
   have q60 := fun (q52 : 0 < q53) (q54 : q3 ≤ 0) => have q58 := (fun (q55 : 0 ≤ q3) => have q56 := (OAI.NumberTheory.HeckeWeil.Money.DB.powZero _ 1 q55 q54 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q56 q52 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q58 :)
   let q62 := q53 * C
   have q69 := fun (q61 : 0 < q62) (q63 : 0 ≤ C) => have q67 := (fun (q64 : q53 ≤ 0) => have q65 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q64 q63 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q65 q61 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q67 :)
   have q70 := OAI.NumberTheory.HeckeWeil.Money.DB.oddSame (ParamV.P u) 103
   let q71 : ℝ := Nat.cast (Param.r u.base)
   have q72 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q71 50
   have q73 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
   have q74 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q71 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q73 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q71 q71 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q71) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q71 99))
   have q75 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
   have q76 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q74 q75
   have q77 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q76 (@And.left _ _ (@ParamV.P_bounds u))
   have q78 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q72 q77
   have q79 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q70 q78
   have q80 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q3 2
   have q81 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q80 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q53 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q3 1))
   have q82 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr C) q81
   have q83 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm C q53
   have q84 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q82 q83
   have q85 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 207
   have q86 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 206
   have q87 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q75 q86
   have q88 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 206
   have q89 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q87 q88
   have q90 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q85 q89
   have q91 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q84 q90
   have q102 := fun (q95 : 0 < q62) (q96 : 0 ≤ q53) => have q100 := (fun (q97 : C ≤ 0) => have q98 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q96 q97 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q98 q95 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q100 :)
   have q111 := fun (q105 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 < q35) (q106 : q3 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 1) => have q109 := (fun (q107 : 0 < q3) =>
     OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q105 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q3 q35 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) 1) q107 q106) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q109 :)
   let q114 : ℝ := Nat.cast u.base.t
   let q115 := q114 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
   let q116 := log q115
   let q118 := log (ParamV.P u)
   let q119 := log q118
   let q120 := q119 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q121 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q120
   let q124 := log q71
   let q125 := log q124
   let q126 := OAI.NumberTheory.HeckeWeil.Money.scale 6 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q125
   let q128 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q114
   let q129 := log q128
   let q131 := log q114
   let q132 := log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q131
   let q134 := log (ParamV.P u ^ 207)
   let q135 := log q62
   let q137 := log q53
   let q138 := q137 + log C
   let q140 := OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q116
   let q141 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q131
   let q148 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q35
   let q150 := OAI.NumberTheory.HeckeWeil.Money.scale 207 q118
   let q152 := OAI.NumberTheory.HeckeWeil.Money.scale 1000 q134
   let q153 := OAI.NumberTheory.HeckeWeil.Money.scale 1000 q137
   let q154 := OAI.NumberTheory.HeckeWeil.Money.scale 2000 q35
   let q155 := q153 + q154
   let q156 := OAI.NumberTheory.HeckeWeil.Money.scale 70438449952634261936918543738376019771392000 (log 1) + q152 + q155
   have q157 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 207000 q118
   have q158 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 488279335071660703746719345194422569055289343999930679999999999999999999999999999999999999999999999999999958523404849938824516657173254066891525139870238388 1) _ q157
   have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940166903949134257808827786043961350517428308442000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q158
   have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q156 _ q159
   let q161 := OAI.NumberTheory.HeckeWeil.Money.scale 1000 q135
   let q162 := q161 + OAI.NumberTheory.HeckeWeil.Money.scale 1000 (log C)
   let q163 := OAI.NumberTheory.HeckeWeil.Money.scale 70438449952634261936918543738376019771392000 q119
   let q164 := OAI.NumberTheory.HeckeWeil.Money.scale 70438449952634261936918543738376019771392000 q125
   let q165 := q163 + q164
   let q166 := q162 + q165
   let q167 := OAI.NumberTheory.HeckeWeil.Money.scale 70438449952634261936918543738376019771392000 q131
   let q168 := OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139200000000000 q116 + q167
   let q169 := OAI.NumberTheory.HeckeWeil.Money.scale 70438449952634261936918543738376019771392000 q129
   let q170 := OAI.NumberTheory.HeckeWeil.Money.scale 70438449952634261936918543738376019771392000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q169
   let q171 := q168 + (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q170)
   let q172 := q166 + q171
   have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ q160
   let q174 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q118
   let q175 := OAI.NumberTheory.HeckeWeil.Money.scale 488279335071660703746719345194422569055289343999930679999999999999999999999999999999999999999999999999999958523404849938824516657173254066891525139870238388 1 + q174
   let q176 := q175 + (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940166903949134257808827786043961350517428308442000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q177 := OAI.NumberTheory.HeckeWeil.Money.scale 488279335071660703746719345194422569055289343999930679999999999999999999999999999999999999999999999999999958523404849938824516657173254066891525139870238388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 207000 q118
   let q178 := q177 + (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940166903949134257808827786043961350517428308442000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q156
   have q179 := OAI.NumberTheory.HeckeWeil.Money.payScale 1000 207 (q176 + q156 + q172) (q178 + q172) q118 q173
   have q180 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1000 1000 q134
   have q181 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 70438449952634261936918543738376019771392000 (log 1)) _ q180
   have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q155 _ q181
   have q183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q176 _ q182
   have q184 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ q183
   let q186 := OAI.NumberTheory.HeckeWeil.Money.scale 70438449952634261936918543738376019771392000 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 2000 q134
   have q187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q186 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000 _ q153 q154 q137 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1000 q137))
   have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q176 _ q187
   have q189 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ q188
   have q190 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2000 2000 q35
   let q191 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q137
   have q192 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q191 _ q190
   have q193 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q186 _ q192
   have q194 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q176 _ q193
   have q195 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ q194
   let q196 := OAI.NumberTheory.HeckeWeil.Money.scale 4000 q35
   let q197 := q191 + q196
   let q198 := q186 + q197
   let q199 := q176 + q198 + q172
   have q200 := OAI.NumberTheory.HeckeWeil.Money.payScale 1000 2 (q176 + (q186 + (q191 + q154)) + q172) q199 q35 q195
   have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 488208896621708069484782426650684193035517951999930689999999999999999999999999999999999999999999999999999958523404849938824516657173254066891525139870238388 70438449952634261936918543738376019771391999999990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q174 _ q204
   have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940166903949134257808827786043961350517428308442000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q205
   have q207 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q206
   have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ q207
   let q209 := OAI.NumberTheory.HeckeWeil.Money.scale 488208896621708069484782426650684193035517951999930689999999999999999999999999999999999999999999999999999958523404849938824516657173254066891525139870238388 1 + q174
   let q210 := q209 + (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940166903949134257808827786043961350517428308442000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q211 := q210 + q198
   let q212 := q211 + q172
   have q213 := OAI.NumberTheory.HeckeWeil.Money.payScale 7043844995263426193691854373837601977139199999999000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q212 q199 1 q208
   have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 7043844995263426193691854373837601977139199999999000 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q215 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940166903949134257808827786043961350517428308442000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q214
   have q216 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q209 _ q215
   have q217 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q216
   have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ q217
   have q219 := OAI.NumberTheory.HeckeWeil.Money.payScale 7043844995263426193691854373837601977139199999999000 1 q212 (q209 + (OAI.NumberTheory.HeckeWeil.Money.scale 14087689990526852387383708747675203954278399999998000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940166903949134257808827786043961350517428308442000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q198 + q172) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q218
   have q221 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 7043844995263426193691854373837601977139199999999000 7043844995263426193691854373837601977139199999999000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q222 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q170 _ q221
   have q223 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q168 _ q222
   have q224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q166 _ q223
   have q225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q211 _ q224
   have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q210 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70438449952634261936918543738376019771390000 q186 _ q197 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70438449952634261936918543738376019771390000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 70438449952634261936918543738376019771392000 70438449952634261936918543738376019771390000 _)))
   let q230 := OAI.NumberTheory.HeckeWeil.Money.scale 14087689990526852387383708747675203954278399999998000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q170
   let q231 := q166 + (q168 + q230)
   have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q231 _ q229
   have q234 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q166 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7043844995263426193691854373837601977139200000000000 _ q168 q230 q116
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7043844995263426193691854373837601977139200000000000 _ _ q167 q116 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 7043844995263426193691854373837601977139200000000000 q116)))
   let q235 := OAI.NumberTheory.HeckeWeil.Money.scale 140876899905268523873837087476752039542782000 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 2000 q134
   let q236 := q210 + (q235 + q197)
   have q237 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q236 _ q234
   let q238 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q116
   let q239 := q238 + q167
   let q240 := q236 + (q166 + (q239 + q230))
   have q241 := OAI.NumberTheory.HeckeWeil.Money.payScale 70438449952634261936918543738376019771392000 100000000 q240 (q236 + q231) q116 q237
   have q242 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q166 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70438449952634261936918543738376019771392000 q239 _ q230 q131
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 70438449952634261936918543738376019771392000 q167 _ q238 q131
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 70438449952634261936918543738376019771392000 70438449952634261936918543738376019771392000 q131)))
   have q243 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q236 _ q242
   let q244 := q238 + OAI.NumberTheory.HeckeWeil.Money.scale 140876899905268523873837087476752039542784000 q131 + q230
   have q245 := OAI.NumberTheory.HeckeWeil.Money.payScale 70438449952634261936918543738376019771392000 1 q240 (q236 + (q166 + q244)) q131 q243
   have q249 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q244 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000 _ q162 q165 q135 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000 _ q161 _ q135
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1000 q135)))
   have q250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q236 _ q249
   have q251 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q210 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1000 q197 _ q235 q137 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000 q191 q153 q196 q137
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1000 q137)))
   let q252 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q135
   have q253 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q252 + OAI.NumberTheory.HeckeWeil.Money.scale 1000 (log C) + q165 + q244) _ q251
   have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1000 1000 (log C)
   have q255 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ q254
   have q256 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q165 _ q255
   have q257 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q244 _ q256
   let q258 := q153 + q196
   let q259 := q235 + q258
   let q260 := q210 + q259
   have q261 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q260 _ q257
   have q262 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q253 q261
   have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70438449952634261936918543738376019771392000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q169 _ q265
   have q267 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 14087689990526852387383708747675203954278399999998000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q266
   have q268 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q239 _ q267
   let q269 := q252 + OAI.NumberTheory.HeckeWeil.Money.scale 2000 (log C) + q165
   have q270 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q269 _ q268
   have q271 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q260 _ q270
   have q272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q269 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70438449952634261936918543738376019771392000 q239 _ q230 q131
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 70438449952634261936918543738376019771392000 q167 _ q238 q131
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 70438449952634261936918543738376019771392000 70438449952634261936918543738376019771392000 q131)))
   have q273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q260 _ q272
   have q274 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q271 q273
   have q275 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 70438449952634261936918543738376019771392000 70438449952634261936918543738376019771392000 q129
   have q276 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q275
   have q277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 14087689990526852387383708747675203954278399999998000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q276
   have q278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q239 _ q277
   have q279 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q269 _ q278
   have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q260 _ q279
   have q282 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 70438449952634261936918543738376019771392000 488208896621708069484782426650684193035517951999930689999999999999999999999999999999999999999999999999999958523334411488871882395236335523153149120098846388 1
   have q283 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q174 _ q282
   have q284 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940166903949134257808827786043961350517428308442000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q283
   have q285 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q259 _ q284
   let q286 := q239 + (OAI.NumberTheory.HeckeWeil.Money.scale 14087689990526852387383708747675203954278399999998000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 140876899905268523873837087476752039542784000 q129))
   let q287 := q269 + q286
   have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q287 _ q285
   let q289 := OAI.NumberTheory.HeckeWeil.Money.scale 70438449952634261936918543738376019771392000 1 + q174
   let q290 := q289 + (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940166903949134257808827786043961350517428308442000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q259 + q287
   have q291 := OAI.NumberTheory.HeckeWeil.Money.payScale 70438449952634261936918543738376019771391999999989999999999999999999999999999999999999999999999999999999994015774695064041535477598663327536163485802748 6931 q290
     (q260 + q287) 1 q288
   have q292 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940166903949134257808827786043961350517428308442000 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940157746950640415354775986633275361634858027480000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q293 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q292
   have q294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q289 _ q293
   have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q259 _ q294
   have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q287 _ q295
   let q297 := q289 + (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1408768999052685238738370874767520395427839999999799999999999999999999999999999999999999999999999999999999880324650899774673163603772677236712152286335922000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q259 + q287
   have q298 := OAI.NumberTheory.HeckeWeil.Money.payScale 70438449952634261936918543738376019771391999999989999999999999999999999999999999999999999999999999999999994015774695064041535477598663327536163485802748 10000 q290 q297 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q296
   have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940158169581340131160347608144537791890976655832000 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940166481318434542003256164532698920261309680090000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q305 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q304
   have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q289 _ q305
   have q307 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q259 _ q306
   have q308 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q287 _ q307
   let q309 := q289 + (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940158169581340131160347608144537791890976655832000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q259 + q287
   have q310 := OAI.NumberTheory.HeckeWeil.Money.payScale 70438449952634261936918543738376019771391999999989999999999999999999999999999999999999999999999999999999994016648131843454200325616453269892026130968009 10000 q309 q297 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q308
   have q311 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 70438449952634261936918543738376019771392000 488279335071660703746719345194422569055289343999930679999999999999999999999999999999999999999999999999999958523404849938824516657173254066891525139870238388 1
   have q312 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q174 _ q311
   have q313 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940158169581340131160347608144537791890976655832000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q312
   have q314 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q259 _ q313
   have q315 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q287 _ q314
   let q316 := OAI.NumberTheory.HeckeWeil.Money.scale 488279335071660703746719345194422569055289343999930679999999999999999999999999999999999999999999999999999958523475288388777150919110172610629901159641630388 1 + q174
   let q317 := q316 + (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940158169581340131160347608144537791890976655832000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q318 := OAI.NumberTheory.HeckeWeil.Money.payScale 70438449952634261936918543738376019771391999999989999999999999999999999999999999999999999999999999999999994016648131843454200325616453269892026130968009 6932 q309
     (q317 + q259 + q287) 1 q315
   have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q287 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1000 _ q259 q317 q134 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000 _ q235 q258 q134
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1000 q152 _ _ q134 q180)))
   have q321 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1000 q135
   have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2000 (log C)) _ q321
   have q323 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q165 _ q322
   have q324 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q286 _ q323
   let q325 := OAI.NumberTheory.HeckeWeil.Money.scale 140876899905268523873837087476752039542782000 (log 1) + q152 + q258
   let q326 := q317 + q325
   have q327 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q326 _ q324
   let q330 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q169
   let q331 := q161 + OAI.NumberTheory.HeckeWeil.Money.scale 2000 (log C)
   have q332 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q331 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 70438449952634261936918543738376019771392000 q164 _ q163 q125
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 70438449952634261936918543738376019771392000 70438449952634261936918543738376019771392000 q125))
   have q333 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q239 + (OAI.NumberTheory.HeckeWeil.Money.scale 14087689990526852387383708747675203954278399999998000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q330)) _ q332
   have q334 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q326 _ q333
   let q336 := OAI.NumberTheory.HeckeWeil.Money.scale 140876899905268523873837087476752039542784000 q125
   let q337 := q331 + (q163 + q336)
   have q338 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q337 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 7043844995263426193691854373837601977139199999999000 _ _ q239 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7043844995263426193691854373837601977139199999999000 _ _ q330 _ q221))
   have q339 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q326 _ q338
   let q340 := OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q330
   have q341 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q340 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7043844995263426193691854373837601977139199999999000 q238 _ q167 q116
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 7043844995263426193691854373837601977139199999999000 q116))
   have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q337 _ q341
   have q343 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q326 _ q342
   let q347 := OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000 q116 + q167 + q340
   have q348 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q347 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 70438449952634261936918543738376019771392000 _ _ q331 q119
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70438449952634261936918543738376019771392000 _ q163 q336 q119 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70438449952634261936918543738376019771392000 q119)))
   let q349 := q175 + (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940167185702934068345875533718136304021507394008000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q325
   have q350 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q349 _ q348
   have q351 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 488279335071660703746719345194422569055289343999930679999999999999999999999999999999999999999999999999999958523404849938824516657173254066891525139870238388 70438449952634261936918543738376019771392000 1
   have q352 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q174 _ q351
   have q353 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940167185702934068345875533718136304021507394008000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q352
   have q354 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ q353
   let q355 := q337 + q347
   have q356 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q355 _ q354
   have q357 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q350 q356
   have q358 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940158169581340131160347608144537791890976655832000 9016121593937185527925573598512130530738176000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q359 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q358
   have q360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q316 _ q359
   have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ q360
   have q362 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q355 _ q361
   let q363 := q326 + q355
   have q364 := OAI.NumberTheory.HeckeWeil.Money.payScale 70438449952634261936918543738376019771392000 128 q363 (q316 + (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940167185702934068345875533718136304021507394008000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q325 + q355) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q362
   have q365 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q364
   have q366 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q357 q365
   let q367 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q119 + q336
   let q368 := q331 + q367 + q347
   have q369 := OAI.NumberTheory.HeckeWeil.Money.payScale 207000 340282366920938463463374607431768211456 (q349 + q368) q363 q120 q366
   let q371 := q177 + (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940167185702934068345875533718136304021507394008000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q372 := q371 + q325
   have q373 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q372 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000 _ _ q347 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000 q162 q331 q367 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1000 _ _ q161 _ q254)))
   let q374 := q162 + q367
   have q375 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q374 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000 _ q168 q340 q116 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000 _ _ q167 q116
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 7043844995263426193691854373837601977139199999999000 1000 q116)))
   have q376 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q372 _ q375
   have q379 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 70438449952634261936918543738376019771390000 70438449952634261936918543738376019771392000 (log 1)
   have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q152 _ q379
   have q381 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ q380
   have q382 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q371 _ q381
   let q383 := q374 + (q168 + q340)
   have q384 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q383 _ q382
   let q385 := OAI.NumberTheory.HeckeWeil.Money.scale 70438449952634261936918543738376019771390000 (log 1) + q152
   let q386 := q385 + q258
   have q387 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940167185702934068345875533718136304021507394008000 140876899905268523873837087476752039542784000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q388 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q387
   have q389 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q177 _ q388
   have q390 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q386 _ q389
   have q391 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q383 _ q390
   let q392 := q177 + (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940167326579833973614399407555223780773546936792000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q393 := q392 + q386
   have q394 := OAI.NumberTheory.HeckeWeil.Money.payScale 70438449952634261936918543738376019771392000 2 (q371 + q386 + q383) (q393 + q383) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q391
   have q395 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q393 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 70438449952634261936918543738376019771392000 _ q171 q374 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 70438449952634261936918543738376019771392000 q340 _ q168 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 70438449952634261936918543738376019771392000 q330 q170 _ _ q266)))
   have q396 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q394 q395
   let q398 := q374 + q171
   have q399 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q398 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2000 _ q386 q392 q35 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2000 q155 q258 q385 q35
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2000 q154 q196 q153 q35 q190)))
   let q400 := q385 + q155
   have q401 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940167326579833973614399407555223780773546936792000 2000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q402 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q401
   have q403 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q177 _ q402
   have q404 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q400 _ q403
   have q405 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q398 _ q404
   let q406 := q177 + (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940167326579833973614399407555223780773546936794000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q407 := OAI.NumberTheory.HeckeWeil.Money.payScale 2000 1 (q392 + q400 + q398) (q406 + q400 + q398) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q405
   have q408 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q406 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2000 q385 _ q155 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2000 _ _ q152 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 70438449952634261936918543738376019771390000 2000 _)))
   have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q398 _ q408
   have q410 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q407 q409
   have q412 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 704384499526342619369185437383760197713919999999899999999999999999999999999999999999999999999999999999999940166903949134257808827786043961350517428308442000 422630699715805571621511262430256118628352000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q413 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7043844995263426193691854373837601977139199999999000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q412
   have q414 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q177 _ q413
   have q415 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q156 _ q414
   let q416 := q162 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q119 + q164) + q171
   have q417 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q416 _ q415
   let q418 := q406 + q156
   have q419 := OAI.NumberTheory.HeckeWeil.Money.payScale 70438449952634261936918543738376019771392000 6 (q178 + q416) (q418 + q416) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q417
   have q420 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q171 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 70438449952634261936918543738376019771392000 _ q367 q162 q125
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 70438449952634261936918543738376019771392000 q164 q336 _ q125
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 70438449952634261936918543738376019771392000 70438449952634261936918543738376019771392000 q125)))
   have q421 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q418 _ q420
   have q422 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q419 q421
   have q423 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q171 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 70438449952634261936918543738376019771392000 _ q165 q162 q119
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70438449952634261936918543738376019771392000 _ q163 q164 q119 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70438449952634261936918543738376019771392000 q119)))
   have q424 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q178 _ q423
   have q433 := fun (q112 : log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q113 : log C ≤ q116)
     (q117 : q121 ≤ q118) (q122 : log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q116) (q123 : q126 < q119)
     (q127 : q129 ≤ q125) (q130 : q129 = q132) (q133 : q134 < q135) (q136 : q135 = q138) (q139 : q140 = q141) (q142 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q143 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q144 : log 1 = 0) (q145 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q146 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q147 : q137 = q148) (q149 : q134 = q150) => have q185 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q179 q184 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q149) :);
     have q201 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q147 :); have q202 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q189 q200 q201 :); have q203 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q185 q202 :);
     have q220 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q213 q219 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q146) :); have q226 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q218 q225
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q145) :); have q227 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q220 q226 :); have q228 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q203 q227 :);
     have q233 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 70438449952634261936918543738376019771390000 _) q232 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q144) :);
     have q246 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q139 :); have q247 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q241 q245 q246 :); have q248 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q233 q247 :);
     have q263 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q136 :); have q264 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q250 q262 q263 :); have q281 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q274 q280
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q130) :); have q299 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q291 q298 q143 :); have q300 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q281 q299 :);
     have q301 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q264 q300 :); have q302 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q248 q301 :); have q303 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q228 q302 :);
     have q319 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q310 q318 q142 :); have q328 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q320 q327 q133 :);
     have q329 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q319 q328 :); have q335 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 70438449952634261936918543738376019771392000 _ _ q326 q129 (@OAI.NumberTheory.HeckeWeil.Money.payRight 70438449952634261936918543738376019771392000 _ q286 _ q129 q278)) q334 q127 :);
     have q344 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q339 q343 q122 :); have q345 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q335 q344 :); have q346 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q329 q345 :);
     have q370 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q369 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 207000 q349 _ q368 q118 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 207000 _ _ q325 q118
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 207000 q175 q177 _ q118 q158))) q117 :); have q377 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q373 q376 q113 :);
     have q378 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q370 q377 :); have q397 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q384 q396 q112 :);
     have q425 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q422 q424 q123 :); have q431 := (fun (q151 : q35 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) =>
     have q411 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q399 q410 q151 :); have q426 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q411 q425 :); have q427 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q397 q426 :);
     have q428 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q378 q427 :); have q429 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q346 q428 :); have q430 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q303 q429 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q430 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q431 :)
   have q434 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q435 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q434 2
   have q441 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
   have q442 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q441
   have q448 := fun (q436 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q437 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q439 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q436 :); have q440 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q437 :); have q446 := (fun
     (q438 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q443 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q442 q438 :);
     have q444 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q440 q443 :); have q445 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q439 q444 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q445 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q446 :)
   have q449 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q448 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q450 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q435 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q449
   have q451 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q115
   let q453 : ℝ := Nat.cast u.Y
   have q456 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q453 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q115) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 C)
   have q457 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q453
   have q458 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q115) _ q457
   have q459 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 C) _ q458
   have q467 := fun (q452 : C ≤ q453) (q454 : q453 ≤ q115) => have q460 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q456 q459 q452 :); have q461 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q459
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q115 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q115 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q115))) q454 :); have q465 := (fun (q455 : q115 < C) =>
     have q462 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q115 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q115
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q115))) q456 q455 :); have q463 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q461 q462 :); have q464 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q460 q463 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q464 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q465 :)
   have q468 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q453
   have q469 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q114
   have q470 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
   have q471 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q472 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
   have q473 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q474 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
   have q475 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
   have q476 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
   have q477 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q475 q476
   have q478 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
   have q479 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
   have q480 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q478 q479
   have q481 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q477 q480
   have q482 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q474 q481
   have q483 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q482
   have q484 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
   have q485 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q483 q484
   have q486 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q473 q485
   have q487 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
   have q488 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q486 q487
   have q489 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q472 q488
   have q490 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q470 q489
   have q491 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q469 q490
   have q492 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q468 q491
   have q493 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q492 (ParamV.y_small u)
   have q494 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q467 hc q493
   have q496 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q118
   let q498 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q124
   have q500 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q124
   have q505 := fun (q497 : 0 < q498) => have q503 := (fun (q499 : q124 ≤ 0) => have q501 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q500 q499 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q501 q497 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q503 :)
   let q507 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q498
   let q508 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q124
   let q510 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q114)
   let q514 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q124
   let q515 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q128 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q510
   let q516 := q514 + q507 + q515
   have q517 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q516 (q508 + q507 + q515) q124 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q124 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q508 q507 q124
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q124)))
   have q518 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q516 (q514 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q498 + q515) q498 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q515 q498
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q507 _ q514 q498 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q498)))
   have q520 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q128
   have q521 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q510) _ q520
   have q522 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q514 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q498) _ q521
   have q523 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q510
   have q524 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q128) _ q523
   have q525 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q514 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q498) _ q524
   have q535 := fun (q506 : q507 = q508) (q509 : q510 = q128) (q511 : q510 ≤ q124) (q512 : 0 < q128) => have q519 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q517 q518 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q506) :);
     have q526 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q522 q525 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q509) :); have q527 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q519 q526 :);
     have q528 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q525 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q124 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q514 q508 _ q124
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q124))) q511 :); have q533 := (fun (q513 : q498 ≤ 0) => have q529 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q515 q498
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q507 _ q508 q498 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q498))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q513 :); have q530 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q128 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q515 _ q128 q521) q512) q529 :);
     have q531 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q528 q530 :); have q532 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q527 q531 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q532 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q533 :)
   have q536 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q124
   have q537 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q114 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q538 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have q539 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q537 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q538)
   have q540 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q114 q538
   have q541 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q71
   have q542 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
   have q543 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q542 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q114 q114 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q469))
   have q544 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q541 q543
   have q545 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q544 (Param.r_eq u.base)
   have q546 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q540 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q545)
   have q556 := fun (q547 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q548 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q550 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q547 :); have q551 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q548 :); have q554 := (fun (q549 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q552 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q551 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q549) :);
     have q553 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q550 q552 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q553 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q554 :)
   have q557 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q556 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q558 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q559 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q560 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q559 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q475
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q561 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q473 q560
   have q562 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q561 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q563 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q558 q562
   have q564 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q563
   have q565 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q564 q469
   have q566 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q565 (Param.t_big u.base)
   have q567 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q566
   have q568 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q557 q567
   have q569 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q535 q536 q539 q546 q568
   have q570 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q505 q569
   let q572 := log (q71 ^ 100)
   let q578 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q118
   let q579 := q578 + q514
   let q580 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q572
   let q581 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q128 + (q580 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q510)
   let q582 := q578 + q508
   let q583 := q582 + q581
   have q584 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q579 + q581) q583 q124 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q124 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q514 q508 _ q124
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q124)))
   have q585 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q572
   have q586 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q510) _ q585
   have q587 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q128) _ q586
   have q588 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q579 _ q587
   have q590 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q510
   have q591 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q572) _ q590
   have q592 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q128) _ q591
   have q593 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q579 _ q592
   let q598 := q578 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q124
   have q599 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q128) _ q586
   have q600 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q598 _ q599
   have q601 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q118
   have q602 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q124) _ q601
   have q603 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q128 + (q580 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q510)) _ q602
   have q605 := OAI.NumberTheory.HeckeWeil.Money.payZero 68
     (OAI.NumberTheory.HeckeWeil.Money.scale 2 q118 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q128 + (q580 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q510)))
   have q606 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q128
   have q607 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q580 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q510) _ q606
   have q608 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q118 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q124) _ q607
   have q610 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q124
   have q611 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q578 _ q610
   have q612 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q581 _ q611
   have q613 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q598 + q581) q583 q124 q612
   have q620 := fun (q571 : q572 = q508) (q573 : q510 = q128) (q574 : q510 ≤ q124) (q575 : q572 ≤ q118) (q576 : 0 < q128) => have q589 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q584 q588
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q571) :); have q594 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q579 q128
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 _ _ _ q128 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q128))) q593 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q573) :);
     have q595 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q593 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q579 _ _ q124 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q514 _ q578 q124
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q124))) q574 :); have q596 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q594 q595 :); have q597 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q589 q596 :);
     have q604 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q600 q603 q575 :); have q609 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q605 q608 q576 :); have q618 := (fun
     (q577 : q118 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q124) => have q614 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q598 _ q581 q118 q602) q613 q577 :);
     have q615 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q609 q614 :); have q616 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q604 q615 :); have q617 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q597 q616 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q617 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q618 :)
   have q621 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q71 100
   have q622 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q540 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q545)
   have q623 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q622
   have q624 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q623 q77
   have q625 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q620 q621 q539 q546 q624 q568
   have q626 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q124) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q124 q125
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q124) 5) _ _ _ q496 q570 q625
   have q627 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q496 128 q626
   have q631 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q453
   have q632 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q115 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q631
   have q633 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q115
   have q634 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q633
   have q635 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q453) _ q634
   have q643 := fun (q628 : q453 ≤ q115) (q629 : rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q453) =>
     have q636 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q632 q635 q628 :); have q638 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q632 q629 :); have q641 := (fun (q630 : q115 < rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) => have q637 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q635
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q630 :);
     have q639 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q637 q638 :); have q640 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q636 q639 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q640 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q641 :)
   have q644 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q643 q493 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q453 _ q453 q564 q468) (@ParamV.y_big u))
   have q645 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ q451 (@exp_pos _) q644
   let q652 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q128 + (q580 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q510)
   let q653 := q582 + q652
   have q654 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q579 + q652) q653 q124 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q579 q582 _ q124 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q514 q508 q578 q124
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q124)))
   have q656 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 q510
   have q657 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q572) _ q656
   have q658 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q128) _ q657
   have q659 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q579 _ q658
   let q664 := q578 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q124
   have q665 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q510) _ q585
   have q666 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q128) _ q665
   have q667 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q664 _ q666
   have q668 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q124) _ q601
   have q669 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q128 + (q580 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q510)) _ q668
   have q671 := OAI.NumberTheory.HeckeWeil.Money.payZero 36
     (OAI.NumberTheory.HeckeWeil.Money.scale 2 q118 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q128 + (q580 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q510)))
   have q672 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q128
   have q673 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q580 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q510) _ q672
   have q674 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q118 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q124) _ q673
   have q676 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 q124
   have q677 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q578 _ q676
   have q678 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q652 _ q677
   have q679 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (q664 + q652) q653 q124 q678
   have q686 := fun (q646 : q572 = q508) (q647 : q510 = q128) (q648 : q510 ≤ q124) (q649 : q572 ≤ q118) (q650 : 0 < q128) => have q655 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q654
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q652 _ q579 q572 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q572 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q580 _ _ q572 q585)))
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q646) :); have q660 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q579 q128
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 _ _ _ q128 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q128))) q659 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q647) :);
     have q661 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q659 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q579 _ _ q124 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q514 _ q578 q124
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q124))) q648 :); have q662 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q660 q661 :); have q663 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q655 q662 :);
     have q670 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q667 q669 q649 :); have q675 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q671 q674 q650 :); have q684 := (fun
     (q651 : q118 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q124) => have q680 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q664 _ q652 q118 q668) q679 q651 :);
     have q681 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q675 q680 :); have q682 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q670 q681 :); have q683 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q663 q682 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q683 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q684 :)
   have q687 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q686 q621 q539 q546 q624 q568
   have q688 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 q124) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q124 q125
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q124) 6) _ _ _ q496 q570 q687
   have q689 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q128
   have q690 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q124
   have q694 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q128
   have q695 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q510) _ q694
   have q696 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q124) _ q695
   have q697 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q510
   have q698 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q128) _ q697
   have q699 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q124) _ q698
   have q705 := fun (q691 : q510 = q128) (q692 : q510 ≤ q124) => have q700 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q696 q699 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q691) :); have q703 := (fun (q693 : q124 < q128) =>
     have q701 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q510 q124 q699 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q124
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q124)) q692) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q124 q128 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q124
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q124)) q696 q693) :); have q702 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q700 q701 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q702 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q703 :)
   have q706 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q705 q539 q546
   have q707 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q689 _ _ _ q690 q568 q706
   have q708 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q568
   have q709 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q623 q77
   have q710 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q70 q709
   have q713 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q469
   have q714 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q713
   have q715 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q716 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 207
   have q723 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6933 1 1
   have q724 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q5 _ q723
   let q725 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3
   let q726 := q725 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q727 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q726 _ q724
   have q728 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6934 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2)
   have q729 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q726 _ q728
   have q730 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q727 q729
   let q733 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q2
   let q734 := OAI.NumberTheory.HeckeWeil.Money.scale 3 1 + q733
   let q735 := q734 + q726
   have q736 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q735 (OAI.NumberTheory.HeckeWeil.Money.scale 6934 1 + q733 + q726) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q726 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 6931 _)))
   have q737 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q735 (q734 + (q725 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q726 _ q734 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q725 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
   have q740 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q735 (OAI.NumberTheory.HeckeWeil.Money.scale 6935 1 + q733 + q726) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q734 _ q726 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q733 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 6932 _)))
   have q742 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 6933 1 + q5 + q726) (OAI.NumberTheory.HeckeWeil.Money.scale 6935 1 + q5 + q726) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q726 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q5 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6933 2 _)))
   have q749 := fun (q718 : q3 = q3) (q719 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     (q720 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q721 : q2 ≤ 0) =>
     have q731 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q718 :); have q732 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q3))) q730 q731 :); have q738 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q736 q737 q719 :);
     have q739 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q732 q738 :); have q741 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q737 q740 q720 :); have q747 := (fun (q722 : OAI.NumberTheory.HeckeWeil.Money.scale 2 1 < q3) =>
     have q743 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q742 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q726 _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q725 _ _ q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q3))) q722 :); have q744 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q2 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q726 q2
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q5 q733 _ q2 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q721) q743 :);
     have q745 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q741 q744 :); have q746 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q739 q745 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q746 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q747 :)
   let q772 := log (ParamV.P u ^ 103)
   let q778 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 5000 q134
   let q779 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q26
   let q780 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q137
   let q781 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q35
   let q782 := q780 + q781
   let q783 := q778 + (q779 + q782)
   have q784 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1035000 q118
   have q785 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 11794186837479727143640563893585086209064959999653399999999999999999999999999999999999999999999999999999998998149875602387065619738484397751003022654366084 1) _ q784
   have q786 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554756134037059367362990001061868369986122050000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q785
   have q787 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q783 _ q786
   let q788 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q135
   let q789 := q788 + OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log C)
   let q790 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 q125
   let q791 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 q119 + q790
   let q792 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q772 + q791
   let q793 := q789 + q792
   let q794 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 q131
   let q795 := OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105728000000000000 q116 + q794
   let q796 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 q129
   let q797 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q796
   let q798 := q795 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q797)
   let q799 := q793 + q798
   have q800 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q799 _ q787
   let q801 := OAI.NumberTheory.HeckeWeil.Money.scale 11794186837479727143640563893585086209064959999653399999999999999999999999999999999999999999999999999999998998149875602387065619738484397751003022654366084 1 + q174 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554756134037059367362990001061868369986122050000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q802 := OAI.NumberTheory.HeckeWeil.Money.scale 11794186837479727143640563893585086209064959999653399999999999999999999999999999999999999999999999999999998998149875602387065619738484397751003022654366084 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1035000 q118
   let q803 := q802 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554756134037059367362990001061868369986122050000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q804 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 207 (q801 + q783 + q799) (q803 + q783 + q799) q118 q800
   have q805 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q134
   have q806 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 (log 1)) _ q805
   have q807 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q779 + q782) _ q806
   have q808 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q801 _ q807
   have q809 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q799 _ q808
   let q811 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q134
   have q812 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q811 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ q782 q779 q137 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q191 q780 q781 q137
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q137)))
   have q813 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q801 _ q812
   have q814 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q799 _ q813
   have q815 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q811 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q779 q35 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q781 _ q191 q35
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q35)))
   have q816 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q801 _ q815
   have q817 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q799 _ q816
   let q818 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q35
   let q819 := q779 + (q191 + q818)
   let q820 := q811 + q819
   let q821 := q801 + q820
   have q822 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 (q801 + (q811 + (q779 + (q191 + q781))) + q799) (q821 + q799) q35 q817
   have q826 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q798 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q792 q789 q772 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q791 q772
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q772)))
   have q827 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q821 _ q826
   have q828 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1030000 q118
   have q829 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 11794186837479727143640563893585086209064959999653399999999999999999999999999999999999999999999999999999998998149875602387065619738484397751003022654366084 1) _ q828
   have q830 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554756134037059367362990001061868369986122050000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q829
   have q831 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q820 _ q830
   let q832 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q772 + q791
   let q833 := q789 + q832
   let q834 := q833 + q798
   have q835 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q834 _ q831
   let q836 := OAI.NumberTheory.HeckeWeil.Money.scale 1030000 q118
   let q837 := OAI.NumberTheory.HeckeWeil.Money.scale 11794186837479727143640563893585086209064959999653399999999999999999999999999999999999999999999999999999998998149875602387065619738484397751003022654366084 1 + q836
   let q838 := q837 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554756134037059367362990001061868369986122050000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q820 + q834
   have q839 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 103 (q821 + q834) q838 q118 q835
   have q842 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 11792485425645122451323247020547927368007679999653449999999999999999999999999999999999999999999999999999998998149875602387065619738484397751003022654366084 1701411834604692317316873037158841057279999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q843 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q836 _ q842
   have q844 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554756134037059367362990001061868369986122050000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q843
   have q845 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q820 _ q844
   have q846 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q834 _ q845
   let q847 := OAI.NumberTheory.HeckeWeil.Money.scale 11792485425645122451323247020547927368007679999653449999999999999999999999999999999999999999999999999999998998149875602387065619738484397751003022654366084 1 + q836
   let q848 := q847 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554756134037059367362990001061868369986122050000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q849 := q848 + q820
   let q850 := q849 + q834
   have q851 := OAI.NumberTheory.HeckeWeil.Money.payScale 170141183460469231731687303715884105727999999995000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q850 q838 1 q846
   have q852 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 170141183460469231731687303715884105727999999995000 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q853 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554756134037059367362990001061868369986122050000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q852
   have q854 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q847 _ q853
   have q855 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q820 _ q854
   have q856 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q834 _ q855
   have q857 := OAI.NumberTheory.HeckeWeil.Money.payScale 170141183460469231731687303715884105727999999995000 1 q850 (q847 + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554756134037059367362990001061868369986122050000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q820 + q834) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q856
   have q859 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 170141183460469231731687303715884105727999999995000 170141183460469231731687303715884105727999999995000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q860 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q797 _ q859
   have q861 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q795 _ q860
   have q862 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q833 _ q861
   have q863 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q849 _ q862
   have q868 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q848 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1701411834604692317316873037158841057280000 q811 _ q819 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1701411834604692317316873037158841057280000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000 1701411834604692317316873037158841057280000 _)))
   let q869 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q797
   let q870 := q833 + (q795 + q869)
   have q871 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q870 _ q868
   have q873 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q833 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 170141183460469231731687303715884105728000000000000 _ q795 q869 q116
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 170141183460469231731687303715884105728000000000000 q238 _ q794 q116 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 170141183460469231731687303715884105728000000000000 q116)))
   let q874 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q134
   let q875 := q848 + (q874 + q819)
   have q876 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q875 _ q873
   let q877 := q238 + q794
   let q878 := q875 + (q833 + (q877 + q869))
   have q879 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057280000 100000000 q878 (q875 + q870) q116 q876
   have q880 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q833 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1701411834604692317316873037158841057280000 q877 _ q869 q131
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1701411834604692317316873037158841057280000 q794 _ q238 q131
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000 1701411834604692317316873037158841057280000 q131)))
   have q881 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q875 _ q880
   let q882 := q238 + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 q131 + q869
   have q883 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057280000 1 q878 (q875 + (q833 + q882)) q131 q881
   have q887 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q882 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ q789 q832 q135 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q252 q788 _ q135
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q135)))
   have q888 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q875 _ q887
   have q889 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q874 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ q779 q137 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q191 q780 q818 q137
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q137)))
   have q890 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q848 _ q889
   have q891 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q252 + OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log C) + q832 + q882) _ q890
   have q892 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 (log C)
   have q893 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ q892
   have q894 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q832 _ q893
   have q895 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q882 _ q894
   let q896 := q780 + q818
   let q897 := q779 + q896
   let q898 := q874 + q897
   let q899 := q848 + q898
   have q900 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q899 _ q895
   have q901 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q891 q900
   have q904 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057280000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q905 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q796 _ q904
   have q906 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q905
   have q907 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q877 _ q906
   let q908 := q252 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log C) + q832
   have q909 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q908 _ q907
   have q910 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q899 _ q909
   have q911 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q908 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1701411834604692317316873037158841057280000 q877 _ q869 q131
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1701411834604692317316873037158841057280000 q794 _ q238 q131
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000 1701411834604692317316873037158841057280000 q131)))
   have q912 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q899 _ q911
   have q913 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q910 q912
   have q914 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000 1701411834604692317316873037158841057280000 q129
   have q915 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q914
   have q916 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q915
   have q917 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q877 _ q916
   have q918 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q908 _ q917
   have q919 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q899 _ q918
   have q921 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000 11792485425645122451323247020547927368007679999653449999999999999999999999999999999999999999999999999999998998148174190552460927421167524713844181597086084 1
   have q922 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q836 _ q921
   have q923 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554756134037059367362990001061868369986122050000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q922
   have q924 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q898 _ q923
   let q925 := q877 + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 q129))
   let q926 := q908 + q925
   have q927 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q926 _ q924
   let q928 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 1 + q836
   let q929 := q928 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554756134037059367362990001061868369986122050000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q898 + q926
   have q930 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064867564 6931 q929 (q899 + q926) 1 q927
   have q931 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554756134037059367362990001061868369986122050000 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554534950498560757361738807567037720648675640000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q932 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q931
   have q933 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q928 _ q932
   have q934 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q898 _ q933
   have q935 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q926 _ q934
   let q936 := q928 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999998999999999999999999999999999999999999999999999999999999999997109291084535620124724728808628906090634797690000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q898 + q926
   have q937 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064867564 10000 q929 q936 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q935
   have q943 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554545158969568385515642708805260673695019320000 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554745925566051739209086099823645416939778370000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q944 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q943
   have q945 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q928 _ q944
   have q946 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q898 _ q945
   have q947 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q926 _ q946
   let q948 := q928 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554545158969568385515642708805260673695019320000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q898 + q926
   have q949 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999855474592556605173920908609982364541693977837 10000 q948 q936 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q947
   have q950 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000 11794186837479727143640563893585086209064959999653399999999999999999999999999999999999999999999999999999998998149875602387065619738484397751003022654366084 1
   have q951 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q836 _ q950
   have q952 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554545158969568385515642708805260673695019320000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q951
   have q953 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q898 _ q952
   have q954 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q926 _ q953
   let q955 := OAI.NumberTheory.HeckeWeil.Money.scale 11794186837479727143640563893585086209064959999653399999999999999999999999999999999999999999999999999999998998151577014221670312055801270788161863711646084 1 + q836
   let q956 := q955 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554545158969568385515642708805260673695019320000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q957 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999855474592556605173920908609982364541693977837 6932 q948
     (q956 + q898 + q926) 1 q954
   have q959 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q926 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ q898 q956 q134 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ q874 q897 q134
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ _ q134 q805)))
   have q960 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q135
   have q961 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log C)) _ q960
   have q962 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q832 _ q961
   have q963 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q925 _ q962
   let q964 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 5000 q134
   have q965 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q956 + (q964 + q897)) _ q963
   have q968 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q956 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q897 q964 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q779 q896 q26
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q26)))
   let q969 := q788 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log C)
   have q970 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q969 + q832 + q925) _ q968
   have q971 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q772
   have q972 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q791 _ q971
   have q973 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q969 _ q972
   have q974 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q925 _ q973
   let q975 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q26 + q896
   let q976 := q964 + q975
   let q977 := q956 + q976
   have q978 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q977 _ q974
   have q981 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000 1701411834604692317316873037158841057280000 q125
   have q982 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 q119) _ q981
   have q983 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q772) _ q982
   have q984 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q969 _ q983
   let q985 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q796
   let q986 := q877 + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q985)
   have q987 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q986 _ q984
   have q988 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q977 _ q987
   have q990 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554534950498560757361738807567037720648675640000 10208471007628153903901238222953046343680000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q991 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q990
   have q992 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q955 _ q991
   have q993 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q976 _ q992
   let q994 := q969 + q792
   let q995 := q994 + q986
   have q996 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q995 _ q993
   let q997 := q955 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554534950498560757361738807567037720648675640000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q976
   have q998 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057280000 6 (q997 + q995) (q977 + q995) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q996
   have q999 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q998 q988
   have q1000 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q772) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1701411834604692317316873037158841057280000 _ _ q790 q119
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000 1701411834604692317316873037158841057280000 q119))
   have q1001 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q969 _ q1000
   have q1002 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q986 _ q1001
   have q1003 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q997 _ q1002
   let q1008 := q969 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q772 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 q119 + q790))
   have q1009 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1008 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 170141183460469231731687303715884105727999999995000 _ _ q877 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 170141183460469231731687303715884105727999999995000 _ _ q985 _ q859))
   have q1010 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q997 _ q1009
   let q1011 := OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q985
   have q1012 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1011 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 170141183460469231731687303715884105727999999995000 q238 _ q794 q116
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 170141183460469231731687303715884105727999999995000 q116))
   have q1013 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1008 _ q1012
   have q1014 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q997 _ q1013
   have q1016 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 11794186837479727143640563893585086209064959999653399999999999999999999999999999999999999999999999999999998998149875602387065619738484397751003022654366084 1701411834604692317316873037158841057280000 1
   have q1017 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q836 _ q1016
   have q1018 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554752731213390157978355367315794052304007480000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1017
   have q1019 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q976 _ q1018
   let q1020 := OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000 q116 + q794 + q1011
   let q1021 := q1008 + q1020
   have q1022 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1021 _ q1019
   have q1023 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1701411834604692317316873037158841057280000 _ _ _ q119
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1701411834604692317316873037158841057280000 q994 q1008 _ q119 q1001)) q1022
   have q1024 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554534950498560757361738807567037720648675640000 217780714829400616616559748756331655331840000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1025 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1024
   have q1026 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q955 _ q1025
   have q1027 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q976 _ q1026
   have q1028 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1021 _ q1027
   let q1029 := q997 + q1021
   have q1030 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057280000 128 q1029 (q955 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554752731213390157978355367315794052304007480000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q976 + q1021) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1028
   have q1031 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1030
   have q1032 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1023 q1031
   let q1033 := q994 + q1020
   have q1034 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 340282366920938463463374607431768211456 (q837 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554752731213390157978355367315794052304007480000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q976 + q1033) q1029 q120 q1032
   have q1035 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1030000 5000 q118
   have q1036 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 11794186837479727143640563893585086209064959999653399999999999999999999999999999999999999999999999999999998998149875602387065619738484397751003022654366084 1) _ q1035
   have q1037 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554752731213390157978355367315794052304007480000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1036
   have q1038 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q976 _ q1037
   have q1039 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1033 _ q1038
   have q1042 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q788 _ q892
   have q1043 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q792 _ q1042
   have q1044 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1020 _ q1043
   let q1045 := q802 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554752731213390157978355367315794052304007480000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1046 := q1045 + q976
   have q1047 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1046 _ q1044
   have q1048 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q793 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ q795 q1011 q116 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ q794 q116
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 170141183460469231731687303715884105727999999995000 5000 q116)))
   have q1049 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1046 _ q1048
   have q1051 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000 1701411834604692317316873037158841057280000 (log 1)
   have q1052 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5000 q134) _ q1051
   have q1053 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q975 _ q1052
   have q1054 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1045 _ q1053
   let q1055 := q793 + (q795 + q1011)
   have q1056 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1055 _ q1054
   let q1057 := q778 + q975
   have q1058 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554752731213390157978355367315794052304007480000 3402823669209384634633746074317682114560000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1059 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1058
   have q1060 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q802 _ q1059
   have q1061 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1057 _ q1060
   have q1062 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1055 _ q1061
   let q1063 := q802 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554756134037059367362990001061868369986122040000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1064 := q1063 + q1057
   have q1065 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057280000 2 (q1045 + q1057 + q1055) (q1064 + q1055) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1062
   have q1066 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1064 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1701411834604692317316873037158841057280000 _ q798 q793 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1701411834604692317316873037158841057280000 q1011 _ q795 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1701411834604692317316873037158841057280000 q985 q797 _ _ q905)))
   have q1067 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1065 q1066
   have q1069 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q35
   have q1070 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q780 _ q1069
   have q1071 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q26) _ q1070
   have q1072 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q778 _ q1071
   have q1073 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1063 _ q1072
   have q1074 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q799 _ q1073
   let q1075 := q778 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q26 + q782)
   have q1076 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998554756134037059367362990001061868369986122040000 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1077 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1076
   have q1078 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q802 _ q1077
   have q1079 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1075 _ q1078
   have q1080 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q799 _ q1079
   have q1081 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 1 (q1063 + q1075 + q799) (q803 + q1075 + q799) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1080
   have q1082 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q803 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q778 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q779 q782 q26
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q26)))
   have q1083 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q799 _ q1082
   have q1084 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1081 q1083
   have q1085 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) 1
   have q1093 := fun (q1087 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 ≤ q35) (q1088 : 0 < q3) => have q1091 := (fun
     (q1089 : q3 < OAI.NumberTheory.HeckeWeil.Money.scale 2 1) => OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ q3 q35 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) 1) q1088 q1089) q1087 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1091 :)
   have q1106 := fun (q750 : q3 = q3 → 0 < q2 → 1 < q3) (q751 : (log C ≤ q116) → (q121 ≤ q118) → (log 1 < q35) → (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q116) → (q126 < q119) → (q129 ≤ q125) → (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < log 1) → (q129 = q132) → (q134 < q135) → (q135 = q138) → (q140 = q141) → (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) → (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) → (log 1 = 0) → (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) → (OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) → (q137 = q148) → (q134 = q150) → (@LT.lt ℝ _ 0 1) → OAI.NumberTheory.HeckeWeil.Money.scale 1
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 ≤ q35) (q752 : q3 = q3 → OAI.NumberTheory.HeckeWeil.Money.scale 2 1 ≤ q3 → q3 ≤ q733) (q753 : log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q754 : log C ≤ q116) (q755 : q121 ≤ q118) (q756 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q116) (q757 : q126 < q119) (q758 : q129 ≤ q125) (q759 : log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < log 1) (q760 : q129 = q132) (q761 : q134 < q135) (q762 : q135 = q138) (q763 : q140 = q141) (q764 : @LE.le ℝ _ 0 1) (q765 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q766 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q767 : log 1 = 0) (q768 : (q2 ≤ ParamV.P u ^ 103 :)) (q769 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q770 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q771 : q772 = OAI.NumberTheory.HeckeWeil.Money.scale 103 q118) (q773 : q137 = q148) (q774 : q3 = q3) (q775 : q134 = q150) (q776 : @LT.lt ℝ _ 0 1) => have q810 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q804 q809
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q775) :); have q823 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q773 :); have q824 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q814 q822 q823 :);
     have q825 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q810 q824 :); have q840 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q771 :); have q841 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q827 q839 q840 :);
     have q858 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q851 q857 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q770) :); have q864 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q856 q863
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q769) :); have q865 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q858 q864 :); have q866 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q841 q865 :);
     have q867 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q825 q866 :); have q872 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 1701411834604692317316873037158841057280000 _) q871
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q767) :); have q884 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q763 :); have q885 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q879 q883 q884 :);
     have q886 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q872 q885 :); have q902 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q762 :); have q903 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q888 q901 q902 :);
     have q920 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q913 q919 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q760) :); have q938 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q930 q937 q766 :);
     have q939 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q920 q938 :); have q940 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q903 q939 :); have q941 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q886 q940 :);
     have q942 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q867 q941 :); have q958 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q949 q957 q765 :);
     have q966 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q959 q965 q761 :); have q967 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q958 q966 :); have q989 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1701411834604692317316873037158841057280000 _ _ q977 q129 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1701411834604692317316873037158841057280000 _ q925 _ q129 q917)) q988 q758 :);
     have q1004 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q999 q1003 q757 :); have q1005 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q989 q1004 :);
     have q1015 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1010 q1014 q756 :); have q1040 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1034 q1039 q755 :);
     have q1041 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1015 q1040 :); have q1050 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1047 q1049 q754 :);
     have q1068 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1056 q1067 q753 :); have q1104 := (fun (q777 : 0 < q2) => have q979 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q777 q768 :);
     have q980 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q970 q978 q979 :); have q1006 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q980 q1005 :); have q1007 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q967 q1006 :);
     have q1086 := (OAI.NumberTheory.HeckeWeil.Money.DB.addNP _ _ q764 q777 :); have q1094 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q776 (q750 q774 q777) :); have q1095 := (q751 q754 q755 q1094 q756 q757 q758 q759 q760 q761 q762 q763 q765 q766 q767 q769 q770 q773 q775 q776 :);
     have q1096 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1093 q1095 q1086 :); have q1097 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) _ q733 _ q1085 q1086
     (q752 q774 q1096) :); have q1098 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1074 q1084 q1097 :); have q1099 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1068 q1098 :);
     have q1100 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1050 q1099 :); have q1101 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1041 q1100 :); have q1102 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1007 q1101 :);
     have q1103 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q942 q1102 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1103 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1104 :)
   let q1112 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q2
   have q1113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1112 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)
   have q1114 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q1113
   have q1115 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1112 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q3) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 1)
   have q1121 := fun (q1107 : q3 = q3) (q1108 : 0 < q2) => have q1110 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1107 :); have q1111 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payPlus 1 _ _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q2
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q5 _ q2 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2)))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3))) q1110 :); have q1119 := (fun (q1109 : q3 ≤ 1) => have q1116 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1114 q1115 q1109 :);
     have q1117 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1116 (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q2
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q1112 q5 _ q2 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2))) q1108) :); have q1118 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1111 q1117 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q1118 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1119 :)
   have q1122 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1121
   let q1144 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 q134
   let q1145 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 q137
   let q1146 := OAI.NumberTheory.HeckeWeil.Money.scale 3466 q35
   let q1147 := q1145 + q1146
   let q1148 := OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985283576405195934190567356330916051693242151542 (log 1) + q1144 + q1147
   have q1149 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 358731 q118
   have q1150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 122069833767915175936679836298605642263822335999982670000000000000000000000000000000000000000000000000000000122069833767915175936679836298605642263822336 1) _ q1149
   have q1151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999975000000000000000000000000000000000000000000000000000000000908515127489076710462375377137573903011414016
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1150
   have q1152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1148 _ q1151
   let q1153 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 q135
   let q1154 := OAI.NumberTheory.HeckeWeil.Money.scale 122069833767915175936679836298605642263822336 q125
   let q1155 := OAI.NumberTheory.HeckeWeil.Money.scale 122069833767915175936679836298605642263822336 q119 + q1154
   let q1156 := q1153 + OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log C) + q1155
   let q1157 := OAI.NumberTheory.HeckeWeil.Money.scale 122069833767915175936679836298605642263822336 q131
   let q1158 := OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233600000000 q116 + q1157
   let q1159 := OAI.NumberTheory.HeckeWeil.Money.scale 122069833767915175936679836298605642263822336 q129
   let q1160 := OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985283576405195934190567356330916051693242151542 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1159
   let q1161 := OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q1160
   let q1162 := q1156 + (q1158 + q1161)
   have q1163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1162 _ q1152
   let q1164 := OAI.NumberTheory.HeckeWeil.Money.scale 122069833767915175936679836298605642263822335999982670000000000000000000000000000000000000000000000000000000122069833767915175936679836298605642263822336 1 + q174
   let q1165 := q1164 + (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999975000000000000000000000000000000000000000000000000000000000908515127489076710462375377137573903011414016
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1166 := OAI.NumberTheory.HeckeWeil.Money.scale 122069833767915175936679836298605642263822335999982670000000000000000000000000000000000000000000000000000000122069833767915175936679836298605642263822336 1 + OAI.NumberTheory.HeckeWeil.Money.scale 358731 q118
   let q1167 := q1166 + (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999975000000000000000000000000000000000000000000000000000000000908515127489076710462375377137573903011414016
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1168 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 207 (q1165 + q1148 + q1162) (q1167 + q1148 + q1162) q118 q1163
   have q1169 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 q134
   have q1170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985283576405195934190567356330916051693242151542 (log 1)) _ q1169
   have q1171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1147 _ q1170
   have q1172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1165 _ q1171
   have q1173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1162 _ q1172
   have q1176 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 q137
   have q1177 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1146 _ q1176
   let q1178 := OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985283576405195934190567356330916051693242151542
     (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 3466 q134
   have q1179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1178 _ q1177
   have q1180 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1165 _ q1179
   have q1181 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1162 _ q1180
   have q1182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1165 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3466 _ _ q1178 q35 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3466 q1146 _ q191 q35
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3466 3466 q35)))
   have q1183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1162 _ q1182
   let q1184 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 q35
   let q1185 := q191 + q1184
   let q1186 := q1178 + q1185
   let q1187 := q1165 + q1186 + q1162
   have q1188 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 2 (q1165 + (q1178 + (q191 + q1146)) + q1162) q1187 q35 q1183
   have q1192 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 122069833767915175936679836298605642263822336 122069833767915175936679836298605642263822335999982670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q1193 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q174 _ q1192
   have q1194 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999975000000000000000000000000000000000000000000000000000000000908515127489076710462375377137573903011414016
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1193
   have q1195 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1186 _ q1194
   have q1196 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1162 _ q1195
   let q1197 := OAI.NumberTheory.HeckeWeil.Money.scale 122069833767915175936679836298605642263822336 1 + q174
   let q1198 := q1197 + (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999975000000000000000000000000000000000000000000000000000000000908515127489076710462375377137573903011414016
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1199 := q1198 + q1186
   let q1200 := q1199 + q1162
   have q1201 := OAI.NumberTheory.HeckeWeil.Money.payScale 12206983376791517593667983629860564226382233599998267 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1200 q1187 1 q1196
   have q1202 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12206983376791517593667983629860564226382233599998267 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q1203 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999975000000000000000000000000000000000000000000000000000000000908515127489076710462375377137573903011414016 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1202
   have q1204 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1197 _ q1203
   have q1205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1186 _ q1204
   have q1206 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1162 _ q1205
   have q1207 := OAI.NumberTheory.HeckeWeil.Money.payScale 12206983376791517593667983629860564226382233599998267 1 q1200 (q1197 + (OAI.NumberTheory.HeckeWeil.Money.scale 24413966753583035187335967259721128452764467199996534
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999975000000000000000000000000000000000000000000000000000000000908515127489076710462375377137573903011414016
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1186 + q1162) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q1206
   have q1209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1156 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 12206983376791517593667983629860564226382233599998267 q1161 _ q1158 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 12206983376791517593667983629860564226382233599998267 _ _ q1160 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 12206983376791517593667983629860564226382233599998267 12206983376791517593667983629860564226382233599998267 _)))
   have q1210 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1199 _ q1209
   have q1214 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1198 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 122069833767915175936679836298605642263818870 q1178 _ q1185 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 122069833767915175936679836298605642263818870 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985283576405195934190567356330916051693242151542 122069833767915175936679836298605642263818870 _)))
   let q1215 := OAI.NumberTheory.HeckeWeil.Money.scale 24413966753583035187335967259721128452764467199996534 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q1160
   let q1216 := q1156 + (q1158 + q1215)
   have q1217 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1216 _ q1214
   have q1220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1156 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 12206983376791517593667983629860564226382233600000000 _ q1158 q1215 q116
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 12206983376791517593667983629860564226382233600000000 q238 _ q1157 q116 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 12206983376791517593667983629860564226382233600000000 q116)))
   let q1221 := OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985405646238963849366504036167214657335505970412
     (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 3466 q134
   let q1222 := q1198 + (q1221 + q1185)
   have q1223 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1222 _ q1220
   let q1224 := q238 + q1157
   let q1225 := q1222 + (q1156 + (q1224 + q1215))
   have q1226 := OAI.NumberTheory.HeckeWeil.Money.payScale 122069833767915175936679836298605642263822336 100000000 q1225 (q1222 + q1216) q116 q1223
   have q1227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1156 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 122069833767915175936679836298605642263822336 q1224 _ q1215 q131
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 122069833767915175936679836298605642263822336 q1157 _ q238 q131
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 122069833767915175936679836298605642263822336 122069833767915175936679836298605642263822336 q131)))
   have q1228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1222 _ q1227
   let q1229 := q238 + OAI.NumberTheory.HeckeWeil.Money.scale 244139667535830351873359672597211284527644672 q131 + q1215
   have q1230 := OAI.NumberTheory.HeckeWeil.Money.payScale 122069833767915175936679836298605642263822336 1 q1225 (q1222 + (q1156 + q1229)) q131 q1228
   have q1234 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 q135
   have q1235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log C)) _ q1234
   have q1236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1155 _ q1235
   have q1237 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1229 _ q1236
   have q1238 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1222 _ q1237
   have q1239 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q252 + OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log C) + q1155 + q1229) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ _ q1198 q137
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q1185 _ q1221 q137 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 q191 q1145 q1184 q137 q1176)))
   have q1240 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 (log C)
   have q1241 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ q1240
   have q1242 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1155 _ q1241
   have q1243 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1229 _ q1242
   let q1244 := q1145 + q1184
   let q1245 := q1221 + q1244
   let q1246 := q1198 + q1245
   have q1247 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1246 _ q1243
   have q1248 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1239 q1247
   have q1251 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985161506571428019014630676494617446050978329206 122069833767915175936679836298605642263822336
     (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1252 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1159 _ q1251
   have q1253 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24413966753583035187335967259721128452764467199996534 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1252
   have q1254 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1224 _ q1253
   let q1255 := q252 + OAI.NumberTheory.HeckeWeil.Money.scale 3466 (log C) + q1155
   have q1256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1255 _ q1254
   have q1257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1246 _ q1256
   have q1258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1255 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 122069833767915175936679836298605642263822336 q1224 _ q1215 q131
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 122069833767915175936679836298605642263822336 q1157 _ q238 q131
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 122069833767915175936679836298605642263822336 122069833767915175936679836298605642263822336 q131)))
   have q1259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1246 _ q1258
   have q1260 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1257 q1259
   have q1261 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 122069833767915175936679836298605642263822336 122069833767915175936679836298605642263822336 q129
   have q1262 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985161506571428019014630676494617446050978329206 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1261
   have q1263 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24413966753583035187335967259721128452764467199996534 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1262
   have q1264 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1224 _ q1263
   have q1265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1255 _ q1264
   have q1266 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1246 _ q1265
   have q1269 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 732419002607491055620079017791633853582934016 176096124881585654842296359345940049428479999999975000000000000000000000000000000000000000000000000000000000176096124881585654842296359345940049428480000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1270 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1269
   have q1271 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1197 _ q1270
   have q1272 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1245 _ q1271
   let q1273 := OAI.NumberTheory.HeckeWeil.Money.scale 244139667535830351873359672597211284527644672 q129
   let q1274 := q1224 + (OAI.NumberTheory.HeckeWeil.Money.scale 24413966753583035187335967259721128452764467199996534 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985161506571428019014630676494617446050978329206
     (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1273))
   let q1275 := q1255 + q1274
   have q1276 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1275 _ q1272
   let q1277 := q1197 + (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 732419002607491055620079017791633853582934016
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1245 + q1275
   have q1278 := OAI.NumberTheory.HeckeWeil.Money.payScale 17609612488158565484229635934594004942847999999997500000000000000000000000000000000000000000000000000000000017609612488158565484229635934594004942848 10000 q1277 (q1246 + q1275)
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1276
   have q1279 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 122069833767915175936679836298605642263822336 122069833767915175936679836298605642263822335999982670000000000000000000000000000000000000000000000000000000122069833767915175936679836298605642263822336 1
   have q1280 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q174 _ q1279
   have q1281 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 732419002607491055620079017791633853582934016
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1280
   have q1282 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1245 _ q1281
   have q1283 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1275 _ q1282
   let q1284 := OAI.NumberTheory.HeckeWeil.Money.scale 122069833767915175936679836298605642263822335999982670000000000000000000000000000000000000000000000000000000244139667535830351873359672597211284527644672 1 + q174
   let q1285 := q1284 + (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 732419002607491055620079017791633853582934016
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1286 := OAI.NumberTheory.HeckeWeil.Money.payScale 17609612488158565484229635934594004942847999999997500000000000000000000000000000000000000000000000000000000017609612488158565484229635934594004942848 6932 q1277
     (q1285 + q1245 + q1275) 1 q1283
   have q1292 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1275 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ q1245 q1285 q134 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q1221 q1244 q134
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q1144 _ _ q134 q1169)))
   let q1293 := q1285 + (OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985405646238963849366504036167214657335505970412
     (log 1) + q1144 + q1244)
   have q1294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1293 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 q1255 _ q1274 q135 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ _ q1155 q135
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 q252 q1153 _ q135 q1234)))
   have q1296 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985161506571428019014630676494617446050978329206 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1297 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1273 _ q1296
   have q1298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24413966753583035187335967259721128452764467199996534 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1297
   have q1299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1224 _ q1298
   let q1300 := q1153 + OAI.NumberTheory.HeckeWeil.Money.scale 3466 (log C)
   let q1301 := q1300 + q1155
   have q1302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1301 _ q1299
   have q1303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1293 _ q1302
   have q1304 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985405646238963849366504036167214657335505970412 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985161506571428019014630676494617446050978329206
     (log 1)
   have q1305 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1144 _ q1304
   have q1306 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1244 _ q1305
   have q1307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1285 _ q1306
   have q1308 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1301 + (q1224 + (OAI.NumberTheory.HeckeWeil.Money.scale 24413966753583035187335967259721128452764467199996534 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1273)))) _ q1307
   have q1311 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1261
   have q1312 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24413966753583035187335967259721128452764467199996534 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1311
   have q1313 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1224 _ q1312
   have q1314 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1301 _ q1313
   let q1315 := OAI.NumberTheory.HeckeWeil.Money.scale 352192249763171309684592718691880098856959999999949999999999999999999999999999999999999999999999999999999970567152810391868381134712661832103386484299618 (log 1) + q1144 + q1244
   let q1316 := q1285 + q1315
   have q1317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1316 _ q1314
   let q1318 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1159
   let q1319 := q1224 + (OAI.NumberTheory.HeckeWeil.Money.scale 24413966753583035187335967259721128452764467199996534 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q1318)
   have q1320 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1319 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 122069833767915175936679836298605642263822336 q1155 _ q1300 q125
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 122069833767915175936679836298605642263822336 q1154 _ _ q125
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 122069833767915175936679836298605642263822336 122069833767915175936679836298605642263822336 q125)))
   have q1321 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1316 _ q1320
   have q1323 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 732419002607491055620079017791633853582934016 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1324 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1323
   have q1325 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1284 _ q1324
   have q1326 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1315 _ q1325
   let q1327 := q1301 + q1319
   have q1328 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1327 _ q1326
   let q1329 := q1284 + (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1315
   have q1330 := OAI.NumberTheory.HeckeWeil.Money.payScale 122069833767915175936679836298605642263822336 6 (q1329 + q1327) (q1316 + q1327) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1328
   have q1331 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1330 q1321
   have q1332 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1319 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 122069833767915175936679836298605642263822336 q1155 _ q1300 q119
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 122069833767915175936679836298605642263822336 _ _ q1154 q119
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 122069833767915175936679836298605642263822336 122069833767915175936679836298605642263822336 q119)))
   have q1333 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1329 _ q1332
   let q1337 := q1300 + (OAI.NumberTheory.HeckeWeil.Money.scale 244139667535830351873359672597211284527644672 q119 + q1154)
   have q1338 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12206983376791517593667983629860564226382233599998267 12206983376791517593667983629860564226382233599998267 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q1339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1318 _ q1338
   have q1340 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1224 _ q1339
   have q1341 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1337 _ q1340
   have q1342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1329 _ q1341
   have q1343 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q1318) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 12206983376791517593667983629860564226382233599998267 q238 _ q1157 q116 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 12206983376791517593667983629860564226382233599998267 q116))
   have q1344 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1337 _ q1343
   have q1345 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1329 _ q1344
   let q1347 := OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267 q116 + q1157
   let q1348 := q1347 + (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q1318)
   have q1349 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1348 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 122069833767915175936679836298605642263822336 q1155 _ q1300 q119
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 122069833767915175936679836298605642263822336 _ _ q1154 q119
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 122069833767915175936679836298605642263822336 122069833767915175936679836298605642263822336 q119)))
   let q1350 := q1164 + (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 15624938722293142519895019046221522209769259008
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1315
   have q1351 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1350 _ q1349
   have q1352 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 122069833767915175936679836298605642263822335999982670000000000000000000000000000000000000000000000000000000122069833767915175936679836298605642263822336 122069833767915175936679836298605642263822336 1
   have q1353 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q174 _ q1352
   have q1354 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 15624938722293142519895019046221522209769259008
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1353
   have q1355 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1315 _ q1354
   let q1356 := q1337 + q1348
   have q1357 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1356 _ q1355
   have q1358 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1351 q1357
   have q1359 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 15624938722293142519895019046221522209769259008 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1359
   have q1361 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1284 _ q1360
   have q1362 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1315 _ q1361
   have q1363 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1356 _ q1362
   let q1364 := q1329 + q1356
   have q1365 := OAI.NumberTheory.HeckeWeil.Money.payScale 122069833767915175936679836298605642263822336 128 q1364 (q1284 + (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 15624938722293142519895019046221522209769259008
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1315 + q1356) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1363
   have q1366 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1365
   have q1367 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1358 q1366
   let q1368 := q1301 + q1348
   have q1369 := OAI.NumberTheory.HeckeWeil.Money.payScale 358731 340282366920938463463374607431768211456 (q1350 + q1368) q1364 q120 q1367
   let q1372 := q1166 + (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 15624938722293142519895019046221522209769259008
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1373 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985283576405195934190567356330916051693242148076 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985283576405195934190567356330916051693242151542
     (log 1)
   have q1374 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1144 _ q1373
   have q1375 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1244 _ q1374
   have q1376 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1372 _ q1375
   have q1377 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1368 _ q1376
   let q1378 := OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985283576405195934190567356330916051693242148076 (log 1) + q1144
   let q1379 := q1378 + q1244
   have q1380 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15624938722293142519895019046221522209769259008 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985283576405195934190567356330916051693242151542
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1381 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1380
   have q1382 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1166 _ q1381
   have q1383 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1379 _ q1382
   have q1384 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1368 _ q1383
   let q1385 := q1166 + (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 176096124881585654842296359345940049428479999999975000000000000000000000000000000000000000000000000000000000908515127489076710462375377137573903011410550
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1386 := q1385 + q1379
   have q1387 := OAI.NumberTheory.HeckeWeil.Money.payScale 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985283576405195934190567356330916051693242151542 1 (q1372 + q1379 + q1368)
     (q1386 + q1368) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1384
   have q1388 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985283576405195934190567356330916051693242151542 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1389 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1159 _ q1388
   have q1390 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1389
   have q1391 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1347 _ q1390
   have q1392 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1301 _ q1391
   have q1393 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1386 _ q1392
   have q1394 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1387 q1393
   have q1395 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q434 1
   have q1398 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1347 + q1161) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q1300 q1155 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ _ q1153 _ q1240))
   have q1399 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1386 _ q1398
   have q1400 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1161 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ _ q1157 q116
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 12206983376791517593667983629860564226382233599998267 1733 q116))
   have q1401 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1156 _ q1400
   have q1402 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1386 _ q1401
   have q1404 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3466 3466 q35
   have q1405 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1145 _ q1404
   have q1406 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1378 _ q1405
   have q1407 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1385 _ q1406
   have q1408 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1162 _ q1407
   let q1409 := q1378 + q1147
   have q1410 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176096124881585654842296359345940049428479999999975000000000000000000000000000000000000000000000000000000000908515127489076710462375377137573903011410550 3466 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1411 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12206983376791517593667983629860564226382233599998267
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1410
   have q1412 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1166 _ q1411
   have q1413 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1409 _ q1412
   have q1414 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1162 _ q1413
   have q1415 := OAI.NumberTheory.HeckeWeil.Money.payScale 3466 1 (q1385 + q1409 + q1162) (q1167 + q1409 + q1162) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1414
   have q1416 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1167 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3466 q1378 _ q1147 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3466 _ _ q1144 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176096124881585654842296359345940049428479999999974999999999999999999999999999999999999999999999999999999985283576405195934190567356330916051693242148076 3466 _)))
   have q1417 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1162 _ q1416
   have q1418 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1415 q1417
   have q1427 := fun (q1123 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → q35 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 → log 1 < q35 → 1 < OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1124 : log C ≤ q116) (q1125 : q121 ≤ q118)
     (q1126 : log 1 < q35) (q1127 : log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q116) (q1128 : q126 < q119)
     (q1129 : q129 ≤ q125) (q1130 : log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < log 1) (q1131 : q129 = q132) (q1132 : q134 < q135) (q1133 : q135 = q138) (q1134 : q140 = q141)
     (q1135 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
     (q1136 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1137 : log 1 = 0) (q1138 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q1139 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q1140 : q137 = q148) (q1141 : q134 = q150) (q1142 : @LT.lt ℝ _ 0 1) => have q1174 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1141 :); have q1175 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1168 q1173 q1174 :);
     have q1189 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1140 :); have q1190 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1181 q1188 q1189 :); have q1191 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1175 q1190 :);
     have q1208 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1201 q1207 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1139) :); have q1211 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1206 q1210
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1138) :); have q1212 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1208 q1211 :); have q1213 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1191 q1212 :);
     have q1218 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1137 :); have q1219 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 122069833767915175936679836298605642263818870 _) q1217 q1218 :); have q1231 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1134 :);
     have q1232 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1226 q1230 q1231 :); have q1233 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1219 q1232 :); have q1249 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1133 :);
     have q1250 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1238 q1248 q1249 :); have q1267 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1131 :);
     have q1268 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1260 q1266 q1267 :); have q1287 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1278 q1286 q1135 :);
     have q1288 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1268 q1287 :); have q1289 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1250 q1288 :); have q1290 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1233 q1289 :);
     have q1291 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1213 q1290 :); have q1295 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1292 q1294 q1132 :);
     have q1309 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1303 q1308 q1130 :); have q1310 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1295 q1309 :);
     have q1322 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1317 q1321 q1129 :); have q1334 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1331 q1333 q1128 :);
     have q1335 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1322 q1334 :); have q1336 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1310 q1335 :);
     have q1346 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1342 q1345 q1127 :); have q1370 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1369 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 358731 q1350 _ q1368 q118
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 358731 _ _ q1315 q118 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 358731 q1164 q1166 _ q118 q1150))) q1125 :); have q1371 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1346 q1370 :);
     have q1403 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1399 q1402 q1124 :); have q1425 := (fun (q1143 : q35 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) =>
     have q1396 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1395 q1142
     (q1123 q1136 q1143 q1126) :); have q1397 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1377 q1394 q1396 :); have q1419 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1408 q1418 q1143 :);
     have q1420 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1403 q1419 :); have q1421 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1397 q1420 :); have q1422 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1371 q1421 :);
     have q1423 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1336 q1422 :); have q1424 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1291 q1423 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1424 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1425 :)
   let q1432 := OAI.NumberTheory.HeckeWeil.Money.scale 3862 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 3862 q35
   let q1433 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13862 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1432
   have q1434 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q1433 (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13862 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1432) 1
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
   have q1435 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q1433 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 23862 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1432) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q1432 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 13862 10000 _)))
   let q1437 := OAI.NumberTheory.HeckeWeil.Money.scale 3862 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q35
   have q1438 := OAI.NumberTheory.HeckeWeil.Money.payScale 3862 1 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 23862 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1437)
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1437) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3862 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3862 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 23862 3862 _)))
   have q1439 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1438 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3862 q1437 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3862 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3862 3862 _)))
   have q1442 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3862 3862 (log 1)
   have q1443 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q35) _ q1442
   have q1444 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1443
   have q1445 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3862 q35
   have q1446 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3862 (log 1)) _ q1445
   have q1447 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1446
   have q1449 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 2 q1433 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1432) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 _ _ q1432 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 13862 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 13862 13862 _)))
   have q1455 := fun (q1428 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1429 : q35 < OAI.NumberTheory.HeckeWeil.Money.scale 1
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q1430 : log 1 < q35) => have q1436 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1434 q1435 q1428 :);
     have q1440 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3862 _ q1432 _ q35 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3862 _ _ _ q35
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3862 q35))) q1439 q1429 :); have q1441 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1436 q1440 :);
     have q1448 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1444 q1447 q1430 :); have q1453 := (fun (q1431 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
     have q1450 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1449 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q1432 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _))) q1431 :); have q1451 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1448 q1450 :); have q1452 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1441 q1451 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q1452 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1453 :)
   have q1456 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1455
   have q1457 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1427 q1456
   have q1461 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q733 + q725) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 1)
   have q1462 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q725 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q2)
   have q1463 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 1) _ q1462
   have q1464 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1461 q1463
   have q1472 := fun (q1458 : q3 = q3) (q1459 : OAI.NumberTheory.HeckeWeil.Money.scale 2 1 ≤ q3) => have q1465 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1458 :); have q1466 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q725 _ q733 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q3))) q1464 q1465 :); have q1470 := (fun (q1460 : q733 < q3) =>
     have q1467 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q2 q1463) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q3
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q725 _ q733 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q3))) q1460 :); have q1468 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1467
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 1)))
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q733 q3 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3))) q1459) :);
     have q1469 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1466 q1468 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1469 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1470 :)
   have q1473 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1472
   have q1483 := fun (q1474 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1475 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q1477 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q1474 :); have q1478 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q1475 :); have q1481 := (fun (q1476 : 1 ≤ log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q1479 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1478 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q1476) :); have q1480 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1477 q1479 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1480 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1481 :)
   have q1484 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1483 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q1485 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q434 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q557 q1484
   have q1486 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos
   have q1487 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 103
   have q1488 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 102
   have q1489 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q75 q1488
   have q1490 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 102
   have q1491 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1489 q1490
   have q1492 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1487 q1491
   have q1493 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q1492
   have q1494 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1493 (@logM _ _ d _ _ _ _ _ h)
   have q1495 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 103
   have q1504 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6931 1 1
   have q1505 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1112 _ q1504
   have q1506 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1505
   have q1507 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2)
   have q1508 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1507
   have q1509 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1506 q1508
   let q1512 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q1112
   let q1513 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q1514 := q1512 + q1513
   have q1515 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q1514 (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q1112 + q1513) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q1112 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
   have q1516 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q1514 (q1512 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1513 _ q1512 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
   have q1519 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q1514 (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q1112 + q1513) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q1512 _ q1513 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q1112 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 _)))
   have q1526 := fun (q1500 : q3 = q3) (q1501 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     (q1502 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q1510 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1500 :);
     have q1511 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1509 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3
     (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3))) q1510 :); have q1517 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1515 q1516 q1501 :); have q1518 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1511 q1517 :);
     have q1520 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1516 q1519 q1502 :); have q1524 := (fun (q1503 : q29 < -q3) => have q1521 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payNeg 1 _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q1513 q2 q1507)) (@OAI.NumberTheory.HeckeWeil.Money.payNeg 1 _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q1513 _ q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)))) q1503 :); have q1522 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1520 q1521 :);
     have q1523 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1518 q1522 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1523 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1524 :)
   have q1527 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1526 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q1530 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.left q2) 1
   have q1536 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13862 2 1
   have q1537 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1112 _ q1536
   have q1538 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1537
   have q1539 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13864 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q2)
   have q1540 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1539
   have q1541 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1538 q1540
   let q1544 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q1545 := q1512 + q1544
   have q1546 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 6931 q1545 (OAI.NumberTheory.HeckeWeil.Money.scale 13862 1 + q1112 + q1544) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 q1512 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 _ _ q1112 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13862 _)))
   have q1547 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 10000 q1545 (q1512 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 40000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 20000 q1544 _ q1512 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20000 20000 _)))
   let q1550 := OAI.NumberTheory.HeckeWeil.Money.scale 13864 1 + q1112
   have q1551 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 6932 q1545 (q1550 + q1544) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13864 q1512 _ q1544 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13864 _ _ q1112 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13864 _)))
   have q1554 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q3)
   have q1555 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13864 1 + q733) _ q1554
   have q1556 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1555
   have q1563 := fun (q1531 : q3 = q3) (q1532 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     (q1533 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q1534 : q3 < 0) =>
     have q1542 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1531 :); have q1543 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1541 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q3))) q1542 :); have q1548 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1546 q1547 q1532 :);
     have q1549 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1543 q1548 :); have q1552 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1547 q1551 q1533 :); have q1553 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q1544 q1550 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 q3))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q1534 :);
     have q1561 := (fun (q1535 : OAI.NumberTheory.HeckeWeil.Money.scale 2 q29 < -q3) => have q1557 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q29
     (@OAI.NumberTheory.HeckeWeil.Money.payNeg 2 _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q1550 _ _ q2 q1539))) q1556 q1535 :); have q1558 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1553 q1557 :);
     have q1559 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1552 q1558 :); have q1560 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1549 q1559 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1560 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1561 :)
   have q1568 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Nat.cast M)
   have q1569 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast M)
   have q1570 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ q1569
   have q1571 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast p.val)
   have q1572 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_lt _ _ _ _ OAI.NumberTheory.HeckeWeil.Money.Translate.nzero q1571
   have q1573 := Nat.Prime.pos (@Subtype.prop ℕ (fun p => Nat.Prime p) p)
   have q1574 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1572 q1573
   have q1575 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q1571 q1569
   have q1576 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1575 (@ple _ _ d _ _ _ _ _ h)
   have q1577 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1574 q1576
   have q1578 := OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q1570 q1577
   have q1579 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q1568 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q1578
   have q1580 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q1550 _ q8) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q1550 _ _ q2 q22) q1579
   have q1584 := fun (q1 : (¬C * q3 ^ 2 ≤ ParamV.P u ^ 207 :)) => have q92 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q91 q1 :); have q93 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q92 :);
     have q94 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q79 q93 :); have q103 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q102 q94 (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q3 1) :);
     have q104 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q69 q94 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q103) :); have q495 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right C) _ _ _ q451 q103 q494 :); have q711 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q710 q93 :); have q712 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q94 :);
     have q717 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q433 q450 q495 q627 q645 q688 q707 q708 q711 q712 q714 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one
     (@log_exp _) q715 (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q3 2) q716 :);
     have q1496 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1106 q1122 q1457 q1473 q450 q495 q627 q645 q688 q707 q1485 q708 q711 q712 q714 q1486 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one q1494
     (@log_exp _) q715 q1495 (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q3 2) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q716 OAI.NumberTheory.HeckeWeil.Money.DB.onePos :);
     have q1497 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q749 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q1496 :);
     have q1498 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q111 q717 q1497 :); have q1499 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q60 q104 q1498 :); have q1528 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.left q3) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.left q2) q1499 q1527 :); have q1529 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q51 q1528 q717 :);
     have q1564 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1563 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q1499 :);
     have q1565 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.left q3) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q29) _ q1530 q1499 q1564 :);
     have q1566 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q33 q1529 q1565 :); have q1567 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q21 q24 q1566 :);
     have q1581 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1567 q1580 :); have q1582 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q20 q1581 :); have q1583 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q17 q1582 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q1583 :)
   exact Classical.byContradiction q1584)

lemma Input.height {r : ℝ} (h : Input S u p M T)
    (hr : (M : ℝ)^2 * r ≤ u.P ^ 207) : r ≤ ((u.D : ℝ) ^ 2)⁻¹ := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (ParamV.D u)
   let q3 : ℝ := Nat.cast (Param.r u.base)
   let q4 := log q3
   have q5 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q6 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q5 2
   have q12 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
   have q13 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q12
   have q19 := fun (q7 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q8 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q10 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q7 :); have q11 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q8 :); have q17 := (fun
     (q9 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q14 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q13 q9 :); have q15 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q11 q14 :);
     have q16 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q10 q15 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q16 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q17 :)
   have q20 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q19 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q21 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q6 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q20
   have q22 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q25 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q26 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q23 q26
   have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q27 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q22 q28
   have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q29
   let q31 : ℝ := Nat.cast u.base.t
   have q32 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q31
   have q33 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q30 q32
   have q34 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q33 (Param.t_big u.base)
   have q35 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q34
   have q36 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q21 q35
   let q38 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q31)
   let q39 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q31
   have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q38) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q39)
   have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q42
   have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q39) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q38)
   have q45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q44
   have q51 := fun (q37 : q38 = q39) (q40 : q38 ≤ q4) => have q46 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q43 q45 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q37) :); have q49 := (fun (q41 : q4 < q39) =>
     have q47 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q38 q4 q45 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)) q40)
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q4 q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)) q43 q41) :);
     have q48 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q46 q47 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q48 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q49 :)
   have q52 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q31 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q53 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have q54 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q52 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q53)
   have q55 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q31 q53
   have q56 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
   have q57 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q56 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q31 q31 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q32))
   have q58 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q57
   have q59 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q58 (Param.r_eq u.base)
   have q60 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q55 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q59)
   have q61 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q51 q54 q60
   have q62 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) q36 q61
   let q64 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q4
   have q66 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q4
   have q71 := fun (q63 : q64 ≤ 0) => have q69 := (fun (q65 : 0 < q4) => have q67 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q66 q65 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q67 q63 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q69 :)
   let q73 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q64
   let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q4
   let q76 := log (q3 ^ 100)
   let q77 := log (ParamV.P u)
   let q80 := q2 ^ 2
   let q81 := log q80
   let q82 := log q2
   let q83 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q82
   let q84 := log q80⁻¹
   let q85 := log (Nat.cast M ^ 2)
   let q86 := log (Nat.cast M)
   let q87 := log (ParamV.P u ^ 207)
   let q88 := log (ParamV.P u ^ 200000000)
   let q89 := log (Nat.cast M ^ 2 * r)
   let q90 := log (Nat.cast p.val)
   let q100 := log q90
   let q106 := log q31
   let q120 := log q77
   let q121 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q120
   let q122 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310451515 (log q4)
   let q123 := q122 + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653284822 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q124 := q121 + q123
   let q125 := log q39
   let q126 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310451515 q125
   let q127 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310451515 q106
   let q128 := q127 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310451515 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q129 := q126 + q128
   let q130 := q124 + q129
   let q131 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653284822
     (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 1733 q100
   let q132 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286375000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391349090 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q131
   have q133 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104515150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   let q134 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 q77 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310451515
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q135 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q134 _ q133
   have q136 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q135
   have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q130 _ q136
   let q138 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q134
   let q139 := q138 + q132
   let q140 := q139 + q130
   let q141 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104515150000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q134
   let q142 := q141 + q132
   have q143 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310451515 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q140 (q142 + q130) 1 q137
   have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310451515 589709341873986357182028194679254310451515
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q145 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 q77) _ q144
   have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q145
   have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q146
   have q148 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q130 _ q147
   have q149 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310451515 1 q140
     (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733 q77 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620903030
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q132 + q130)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q148
   have q151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310451515 q128 _ q126 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310451515 _ _ q127 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310451515 589709341873986357182028194679254310451515 _)))
   have q152 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q139 _ q151
   have q154 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653284822 589709341873986357182028194679254310451515
     (log 1)
   have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 q100) _ q154
   have q156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286375000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391349090 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q155
   have q157 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q138 _ q156
   have q158 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q124 + (q126 + (q127 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620903030 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))) _ q157
   let q162 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q106 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620903030 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q126 + q162) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310451515 _ q123 q121 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310451515 _ _ q122 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342833307 589709341873986357182028194679254310451515 _)))
   let q164 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999929495875550549996939633024962389648963736337
     (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 1733 q100
   let q165 := q138 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286375000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391349090 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q164)
   have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q163
   have q167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310451515 q162 _ q126 q106
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310451515 _ q127 _ q106 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310451515 q106)))
   have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q167
   have q169 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q166 q168
   let q170 := q121 + (q122 + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342833307 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   have q171 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q170 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310451515 q126 _ q162 q125
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310451515 589709341873986357182028194679254310451515 q125))
   have q172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q171
   let q175 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620903030 q125
   let q176 := q170 + (q175 + q162)
   have q177 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3538256051243918143092169168075525862709090 8507059173023461586584365185794205286375000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ q177
   have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q138 _ q178
   have q180 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q176 _ q179
   let q181 := OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862709090 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q164
   let q182 := q138 + q181 + q176
   have q183 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528637500000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q182 (q165 + q176) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q180
   have q184 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q176 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104515150000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 q138 _ q181 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104515150000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q134 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104515150000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _)))
   let q185 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104515150000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q134 + q181
   have q186 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528637500000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q182 (q185 + q176) 1 q184
   have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q170 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310451515 _ q162 q175 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310451515 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310451515 589709341873986357182028194679254310451515 _)))
   have q189 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q185 _ q188
   have q190 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q170 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310451515 _ q128 q175 q106
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310451515 _ q127 _ q106 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310451515 q106)))
   have q191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q185 _ q190
   have q196 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 q77
   have q197 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310451515
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q196
   have q198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104515150000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1) _ q197
   have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q181 _ q198
   let q200 := q175 + q128
   let q201 := q170 + q200
   have q202 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q201 _ q199
   let q203 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q77 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310451515
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q204 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104515150000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q203
   have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 q100
   have q206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999929495875550549996939633024962389648963736337 (log 1)) _ q205
   have q207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862709090 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q206
   have q208 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q204 _ q207
   have q209 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q201 _ q208
   have q211 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342833307 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q212 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q122 _ q211
   have q213 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q121 _ q212
   have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q200 _ q213
   let q215 := OAI.NumberTheory.HeckeWeil.Money.scale 3466 q100
   have q216 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q204 + (OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862709090 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999929495875550549996939633024962389648963736337
     (log 1) + q215))) _ q214
   have q217 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999929495875550549996939633024962389648963736337 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342833307
     (log 1)
   have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q215 _ q217
   have q219 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862709090 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q218
   have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q204 _ q219
   let q221 := q122 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q222 := q121 + q221
   have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q222 + q200) _ q220
   have q231 := fun (q224 : 0 < q39) (q225 : 0 ≤ q31) => have q229 := (fun (q226 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q227 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q226 q225 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q227 q224 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q229 :)
   have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310451515 589709341873986357182028194679254310451515 q125
   have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q128 _ q235
   have q237 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q222 _ q236
   let q238 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572749999999999999999999999999999999999999999999999999999999999857812332417352021164901993535420789306569644 (log 1) + q215
   let q239 := q204 + (OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862709090 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q238)
   have q240 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q239 _ q237
   have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q129 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310451515 q221 _ q121 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310451515 q122 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310451515 589709341873986357182028194679254310451515 _)))
   have q242 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q239 _ q241
   let q246 := q222 + q129
   have q247 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3538256051243918143092169168075525862709090 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q238 _ q247
   have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q204 _ q248
   have q250 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q246 _ q249
   let q251 := q204 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q238)
   have q252 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310451515 6 (q251 + q246) (q239 + q246) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q250
   have q253 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q252 q242
   have q254 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q251 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310451515 q222 _ q129 q120
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310451515 q121 _ q221 q120
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310451515 q120)))
   have q255 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q77
   have q262 := fun (q256 : 0 < q64) => have q260 := (fun (q257 : q4 ≤ 0) => have q258 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q66 q257 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q258 q256 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q260 :)
   let q266 := OAI.NumberTheory.HeckeWeil.Money.scale 75482795759870253719299608918944551738015744 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q238
   let q267 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104515150000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q203 + q266
   have q268 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q267 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q129 q120
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q221 q120
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310451515 589709341873986357182028194679254310453248 q120)))
   let q269 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620904763 q120 + q221 + q129
   have q270 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q269 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q204 q266 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q203 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104515150000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q271 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q268 q270
   have q272 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q269 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 75482795759870253719299608918944551738015744 _ q266 q204 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ _ q238 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 75482795759870253719299608918944551738015744 _)))
   let q273 := q251 + q269
   have q274 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q273 (q204 + q266 + q269) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q272
   have q275 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q274
   have q276 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q271 q275
   let q277 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310451515 q120
   let q278 := q277 + q221 + q129
   have q279 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q267 + q278) q273 (q120 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q276
   have q284 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653284822 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653284822
     (log 1)
   have q285 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q215 _ q284
   have q286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 75482795759870253719299608918944551738015744 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q285
   have q287 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q141 _ q286
   have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q278 _ q287
   have q289 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 75482795759870253719299608918944551738015744 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653284822
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q290 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653284822 (log 1) + q215
   have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q290 _ q289
   have q292 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q141 _ q291
   have q293 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q278 _ q292
   let q294 := q141 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286375000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391300566 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q290)
   have q295 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653284822 1
     (q141 + (OAI.NumberTheory.HeckeWeil.Money.scale 75482795759870253719299608918944551738015744 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q290) + q278) (q294 + q278) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q293
   have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653284822 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q297 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q122 _ q296
   have q298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q277 _ q297
   have q299 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q129 _ q298
   have q300 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q294 _ q299
   have q301 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q295 q300
   let q303 := q277 + q123 + q129
   have q304 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286374999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653284822 (log 1)) _ q205
   have q305 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286375000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391300566 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q304
   have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q141 _ q305
   have q307 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q303 _ q306
   have q308 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q303 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 48524 _ q132 q141 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48524 _ _ q131 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286375000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391300566 48524 _)))
   have q309 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 28
     (q141 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286375000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391300566 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q131) + q303) (q142 + q303) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q308
   have q310 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q142 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q124 q129 q120 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 q277 q121 q123 q120
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310451515 1733 q120)))
   have q311 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q309 q310
   have q312 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q90
   have q313 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q255 28
   have q323 := fun (q72 : q73 = q74 → q38 = q39 → 0 < q64 → q4 ≤ q38 → 0 < q39) (q75 : q76 = q74 → q73 = q74 → q76 ≤ q77 → 0 < q64 → OAI.NumberTheory.HeckeWeil.Money.scale 32 q4 ≤ q77)
     (q78 : q76 = q74 → q73 = q74 → q76 ≤ q77 → 0 < q64 → OAI.NumberTheory.HeckeWeil.Money.scale 64 q4 < q77)
     (q79 : q81 = q83 → q84 = -q81 → q85 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q86 → q87 = OAI.NumberTheory.HeckeWeil.Money.scale 207 q77 → q88 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q77 → q76 = q74 → q73 = q74 → q89 = q85 + log r → q76 ≤ q77 → q82 ≤ q88 → q84 < log r → q90 ≤ q86 → q89 ≤ q87 → 0 < q64 → q90 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 268435456 q77)
     (q91 : log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q92 : q39 ≤ q4) (q93 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q94 : q89 ≤ q87) (q95 : q89 = q85 + log r) (q96 : q90 ≤ q86) (q97 : q84 < log r) (q98 : q82 ≤ q88) (q99 : q77 ≤ q100) (q101 : 0 < q90) (q102 : q76 ≤ q77) (q103 : q4 ≤ q38)
     (q104 : q38 = q39) (q105 : log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q106)
     (q107 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q108 : log 1 = 0) (q109 : 0 ≤ q31) (q110 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q111 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q112 : q73 = q74) (q113 : q76 = q74) (q114 : q88 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q77) (q115 : q87 = OAI.NumberTheory.HeckeWeil.Money.scale 207 q77) (q116 : q85 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q86)
     (q117 : q84 = -q81) (q118 : q81 = q83) => have q150 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q143 q149 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q111) :);
     have q153 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q148 q152 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q110) :); have q159 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310451515 _) q158 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q108) :); have q160 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q153 q159 :);
     have q161 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q150 q160 :); have q187 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q183 q186 q107 :);
     have q192 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q189 q191 q105 :); have q193 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q187 q192 :);
     have q210 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q202 q209 q99 :); have q302 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q288 q301 q91 :); have q321 := (fun (q119 : 0 < q64) =>
     have q173 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ (q72 q112 q104 q119 q103) :); have q174 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q169 q172 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q173) :);
     have q194 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q174 q193 :); have q195 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q161 q194 :); have q232 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q231
     (q72 q112 q104 q119 q103) q109 :); have q233 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q5 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q232 q93 :);
     have q234 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q216 q223 q233 :); have q243 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q240 q242 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q39 q125
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q39) _ q4 _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) (q72 q112 q104 q119 q103) q92) :); have q244 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q234 q243 :);
     have q245 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q210 q244 :); have q263 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q262 q119 :); have q264 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _
     (OAI.NumberTheory.HeckeWeil.Money.scale 64 q4) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q4 _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) 6) _ _ _ q255 q263 (q78 q113 q112 q102 q119) :);
     have q265 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q253 q254 q264 :); have q280 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q4) _
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q4 _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) 5) _ _ _ q255 q263 (q75 q113 q112 q102 q119) :);
     have q281 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q255 128 q280 :); have q282 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q279 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 q267 _ q278 q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q141 q266 q77 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q203 q134 _ q77 q197))) q281 :); have q283 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q265 q282 :);
     have q314 := (q79 q118 q117 q116 q115 q114 q113 q112 q95 q102 q98 q97 q96 q94 q119 :); have q315 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q312 _ (OAI.NumberTheory.HeckeWeil.Money.scale 268435456 q77) _ q313 q101 q314 :);
     have q316 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q307 q311 q315 :); have q317 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q302 q316 :); have q318 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q283 q317 :);
     have q319 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q245 q318 :); have q320 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q195 q319 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q320 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q321 :)
   let q329 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q64
   let q330 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q39 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q38
   let q331 := q74 + q329 + q330
   have q332 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q331 (q74 + q73 + q330) q64 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q64 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q73 q74 q64
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q64)))
   have q333 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q331 (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4 + q329 + q330) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q330 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q74 _ q329 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q4)))
   have q337 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q38
   have q338 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q39) _ q337
   have q339 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4 + q329) _ q338
   have q340 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q39
   have q341 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q38) _ q340
   have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4 + q329) _ q341
   have q345 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4 + q329 + (OAI.NumberTheory.HeckeWeil.Money.scale 200 q39 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q38))
   have q346 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q64)
   have q347 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q39 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q38) _ q346
   have q355 := fun (q324 : q73 = q74) (q325 : q38 = q39) (q326 : 0 < q64) (q327 : q4 ≤ q38) => have q334 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q324 :);
     have q335 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q332 q333 q334 :); have q336 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q325 :);
     have q343 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q339 q342 q336 :); have q344 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q335 q343 :);
     have q348 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q345 q347 q326 :); have q349 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q74 _ q73 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q4))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q330 _ q38 q338) q327 :); have q353 := (fun (q328 : q39 ≤ 0) =>
     have q350 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 100 _ _ _ q39 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ _ q39 q341)
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) q328) q349 :); have q351 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q348 q350 :); have q352 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q344 q351 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q352 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q353 :)
   have q356 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q355
   let q362 := OAI.NumberTheory.HeckeWeil.Money.scale 25 q77
   let q363 := q362 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q4
   let q364 := OAI.NumberTheory.HeckeWeil.Money.scale 17 q64
   let q365 := OAI.NumberTheory.HeckeWeil.Money.scale 25 q76
   let q366 := q364 + q365
   let q367 := q362 + OAI.NumberTheory.HeckeWeil.Money.scale 2500 q4
   have q368 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 100 (q363 + q366) (q367 + q366) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2500 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2500 _ _ _ q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2500 q4)))
   let q370 := OAI.NumberTheory.HeckeWeil.Money.scale 50 q76
   let q371 := q329 + q370
   let q372 := q363 + q371
   have q373 := OAI.NumberTheory.HeckeWeil.Money.payScale 17 1 q372 (q363 + (q364 + q370)) q64 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17 _ _ q363 q64 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17 q329 q364 _ q64
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17 q64)))
   let q374 := q362 + OAI.NumberTheory.HeckeWeil.Money.scale 1700 q4
   have q375 := OAI.NumberTheory.HeckeWeil.Money.payScale 17 100 q372 (q374 + q371) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1700 q363 _ q371 q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1700 _ _ q362 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1700 q4)))
   let q380 := q329 + q365
   let q381 := q367 + q380
   have q382 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 32 (q374 + q380) q381 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 800 q374 q367 _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 800 _ _ q362 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1700 800 q4)))
   have q384 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17 q64
   have q385 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q365 _ q384
   have q386 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q367 _ q385
   have q393 := fun (q357 : q76 = q74) (q358 : q73 = q74) (q359 : q76 ≤ q77) (q360 : 0 < q64) => have q369 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q368 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q366 _ q363 q76
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q365 _ q364 q76 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q76))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q357) :);
     have q376 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q358 :); have q377 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q373 q375 q376 :); have q378 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q369 q377 :);
     have q379 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 _ q371 q374 q76 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q365 q370 q329 q76
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q76))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q374 _ _ q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q362 _ _ q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q77))) q359 :); have q387 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.payZero 17 q381) q386 q360 :); have q391 := (fun
     (q361 : q77 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q4) => have q383 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q374 _ _ q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q362 _ _ q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q77))) q382 q361 :); have q388 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q383 q387 :);
     have q389 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q379 q388 :); have q390 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q378 q389 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q390 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q391 :)
   have q394 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q393
   let q400 := OAI.NumberTheory.HeckeWeil.Money.scale 9 q64
   let q401 := q400 + q365
   have q402 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 100 (q363 + q401) (q367 + q401) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2500 q363 q367 _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2500 _ _ q362 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2500 q4)))
   have q404 := OAI.NumberTheory.HeckeWeil.Money.payScale 9 1 q372 (q363 + (q400 + q370)) q64 (@OAI.NumberTheory.HeckeWeil.Money.payRight 9 q371 _ q363 q64 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9 q329 q400 q370 q64
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 9 q64)))
   let q405 := q362 + OAI.NumberTheory.HeckeWeil.Money.scale 900 q4
   have q406 := OAI.NumberTheory.HeckeWeil.Money.payScale 9 100 q372 (q405 + q371) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 900 q363 _ q371 q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 900 _ _ q362 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 900 q4)))
   have q410 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q76
   have q411 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q329 _ q410
   have q412 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q405 _ q411
   have q414 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 900 1600 q4
   have q415 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q362 _ q414
   have q416 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q380 _ q415
   have q417 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 64 (q405 + q380) q381 q4 q416
   have q419 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q365 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 9 q64)
   have q420 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q367 _ q419
   have q427 := fun (q395 : q76 = q74) (q396 : q73 = q74) (q397 : q76 ≤ q77) (q398 : 0 < q64) => have q403 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q402 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q401 _ q363 q76
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q365 q370 q400 q76 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q76))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q395) :);
     have q407 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q396 :); have q408 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q404 q406 q407 :); have q409 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q403 q408 :);
     have q413 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q412 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q405 _ q380 q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q362 _ _ q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q77))) q397 :); have q421 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.payZero 9 q381) q420 q398 :); have q425 := (fun
     (q399 : q77 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q4) => have q418 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q405 _ q380 q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q362 _ _ q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q77))) q417 q399 :); have q422 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q418 q421 :);
     have q423 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q413 q422 :); have q424 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q409 q423 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q424 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q425 :)
   have q428 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q427
   let q444 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q90
   let q445 := OAI.NumberTheory.HeckeWeil.Money.scale 13687070500 q4
   let q446 := OAI.NumberTheory.HeckeWeil.Money.scale 536870912 q77 + q445
   let q447 := q444 + q446
   let q448 := q83 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q84
   let q449 := OAI.NumberTheory.HeckeWeil.Money.scale 136870705 q64
   have q450 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q449 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q81)
   have q451 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q448 _ q450
   have q452 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q447 _ q451
   let q453 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q85
   let q454 := q453 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q86 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q89)
   let q455 := OAI.NumberTheory.HeckeWeil.Money.scale 136870705 q76
   let q456 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q88 + q455
   let q457 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log r) + OAI.NumberTheory.HeckeWeil.Money.scale 1 q87 + q456
   let q458 := q454 + q457
   have q459 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q458 _ q452
   let q460 := q449 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q81
   have q461 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q84) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q82)
   have q462 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q460 _ q461
   have q463 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q447 _ q462
   have q464 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q458 _ q463
   have q465 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q447 + (q460 + q448) + q458) (q447 + (q460 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q82 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q84)) + q458) q82 q464
   have q468 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q82 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q84) _ q450
   have q469 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q447 _ q468
   have q470 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q458 _ q469
   have q471 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q470
   have q472 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q82) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q84)
   have q473 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q449 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q81) _ q472
   have q474 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q447 _ q473
   have q475 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q458 _ q474
   have q477 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q89) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q86)
   have q478 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q453 _ q477
   have q479 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q457 _ q478
   let q480 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q82 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q84
   let q481 := q449 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q81 + q480
   let q482 := q447 + q481
   have q483 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q482 _ q479
   let q484 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q86 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q89
   have q485 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q482 + (q453 + q484 + q457)) (q482 + q458) q86 q483
   have q486 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q482 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q457 q85 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q453 _ q484 q85
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q85)))
   let q490 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q85 + q484
   have q491 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log r)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q87)
   have q492 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q456 _ q491
   have q493 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q490 _ q492
   have q494 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q482 _ q493
   have q495 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q481 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 207 q446 _ q444 q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 207 _ _ q445 q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 536870912 207 q77)))
   let q496 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log r) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q87
   let q497 := q496 + q456
   let q498 := q490 + q497
   have q499 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q498 _ q495
   let q500 := q444 + (OAI.NumberTheory.HeckeWeil.Money.scale 536871119 q77 + q445) + q481
   have q501 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 207 (q482 + q498) (q500 + q498) q77 q499
   have q504 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q490 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q456 q496 q88 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q455 q88
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q88)))
   have q505 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q500 _ q504
   have q506 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q481 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 400000000 _ _ q444 q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 400000000 _ _ q445 q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 536871119 400000000 q77)))
   let q507 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q88 + q455
   let q508 := q490 + (q496 + q507)
   have q509 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q508 _ q506
   let q510 := q444 + (OAI.NumberTheory.HeckeWeil.Money.scale 936871119 q77 + q445)
   let q511 := q510 + q481 + q508
   have q512 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 200000000 (q500 + q508) q511 q77 q509
   have q516 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13687070500 q4
   have q517 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 936871119 q77) _ q516
   have q518 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q444 _ q517
   have q519 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q481 _ q518
   have q520 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q508 _ q519
   let q521 := q444 + (OAI.NumberTheory.HeckeWeil.Money.scale 936871119 q77 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q4)
   let q522 := q521 + q481
   have q523 := OAI.NumberTheory.HeckeWeil.Money.payScale 136870705 100 (q522 + q508) q511 q4 q520
   have q524 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q490 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 136870705 q507 _ q496 q76 (@OAI.NumberTheory.HeckeWeil.Money.payRight 136870705 q455 _ _ q76
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 136870705 136870705 q76)))
   have q525 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q522 _ q524
   have q527 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 136870705 q64
   have q528 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q81) _ q527
   have q529 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q480 _ q528
   have q530 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q521 _ q529
   let q531 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q88 + OAI.NumberTheory.HeckeWeil.Money.scale 273741410 q76
   let q532 := q490 + (q496 + q531)
   have q533 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q532 _ q530
   let q534 := q329 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q81
   let q535 := q534 + q480
   let q536 := q521 + q535 + q532
   have q537 := OAI.NumberTheory.HeckeWeil.Money.payScale 136870705 1 q536 (q522 + q532) q64 q533
   let q543 := q510 + q535
   have q544 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q85)
   let q545 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log r) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q87
   have q546 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q545 + q531) _ q544
   have q547 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q543 _ q546
   have q548 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log r)
   have q549 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q87) _ q548
   have q550 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q531 _ q549
   have q551 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q490 _ q550
   have q552 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q543 _ q551
   have q553 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q547 q552
   have q554 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q545 + q531) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q484 _ q453 q89 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q89
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q89)))
   have q555 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q543 _ q554
   have q557 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 136870705 136870705 q76
   have q558 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q88) _ q557
   have q559 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q545 _ q558
   let q560 := q453 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q86 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q89)
   have q561 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q560 _ q559
   have q562 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q543 _ q561
   have q563 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q535 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 136870705 _ _ q444 q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 136870705 _ _ q445 q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 936871119 136870705 q77)))
   let q564 := q560 + (q545 + q507)
   have q565 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q564 _ q563
   let q568 := OAI.NumberTheory.HeckeWeil.Money.scale 1073741824 q77 + q445
   let q569 := q444 + q568
   have q570 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q569 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q480 q534 q82 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q83 _ _ q82
     (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q82)))
   have q571 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q564 _ q570
   have q572 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q455 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q88)
   have q573 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q545 _ q572
   have q574 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q560 _ q573
   have q575 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q569 + (q534 + (q83 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q84))) _ q574
   have q577 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q560 + (q545 + q456)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q569 q84 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q448 _ q534 q84
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q83 q84 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q84))))
   have q581 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q568 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q90)
   let q582 := q534 + q448
   have q583 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q582 _ q581
   have q584 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q560 + q497) _ q583
   let q585 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q90 + q568 + q582
   have q586 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q585 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q560 _ q497 q86 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q453 q86
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q86 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q86))))
   have q588 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q86) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q89)
   have q589 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q453 _ q588
   have q590 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q497 _ q589
   have q591 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q585 _ q590
   have q594 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 536870912 536870912 q77
   have q595 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q445 _ q594
   have q596 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q90) _ q595
   have q597 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q582 _ q596
   have q598 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q458 _ q597
   have q599 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 268435456 (OAI.NumberTheory.HeckeWeil.Money.scale 0 q90 + q446 + q582 + q458) (q585 + q458) q77 q598
   have q608 := fun (q429 : q81 = q83) (q430 : q84 = -q81) (q431 : q85 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q86) (q432 : q87 = OAI.NumberTheory.HeckeWeil.Money.scale 207 q77)
     (q433 : q88 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q77) (q434 : q76 = q74) (q435 : q73 = q74) (q436 : q89 = q85 + log r) (q437 : q76 ≤ q77) (q438 : q82 ≤ q88) (q439 : q84 < log r) (q440 : q90 ≤ q86) (q441 : q89 ≤ q87)
     (q442 : 0 < q64) => have q466 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q429 :); have q467 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q459 q465 q466 :);
     have q476 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q471 q475 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q430) :); have q487 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q485 q486
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q431) :); have q488 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q476 q487 :); have q489 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q467 q488 :);
     have q502 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q432 :); have q503 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q494 q501 q502 :); have q513 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q433 :);
     have q514 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q505 q512 q513 :); have q515 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q503 q514 :); have q526 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q523 q525
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q434) :); have q538 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q435 :); have q539 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q537
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 136870705 100 q536 _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13687070500 _ _ q532 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13687070500 q521 q510 q535 q4 q518))) q538 :);
     have q540 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q526 q539 :); have q541 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q515 q540 :); have q542 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q489 q541 :);
     have q556 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q553 q555 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q436) :); have q566 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q562 q565 q437 :);
     have q567 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q556 q566 :); have q576 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q571 q575 q438 :); have q578 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q577
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q497 q560 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q545 q496 q456 _ q549))) q439 :);
     have q579 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q576 q578 :); have q580 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q567 q579 :); have q587 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q584 q586 q440 :);
     have q592 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q591 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q458 q585 q87 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q497 q457 q454 q87 q492)) q441 :);
     have q593 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q587 q592 :); have q601 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 136870705 _)
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 136870705 _ _ q458 q64 (@OAI.NumberTheory.HeckeWeil.Money.payRight 136870705 q582 _ q447 q64 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 136870705 q534 _ q448 q64 q528))) q442 :);
     have q606 := (fun (q443 : OAI.NumberTheory.HeckeWeil.Money.scale 268435456 q77 < q90) => have q600 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q599 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q458 q90
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q447 q582 q90 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q444 q446 q90 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q90)))) q443 :);
     have q602 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q600 q601 :); have q603 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q593 q602 :); have q604 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q580 q603 :);
     have q605 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q542 q604 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q605 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q606 :)
   have q609 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q608
   have q610 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q5 1
   have q616 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
   have q617 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q616
   have q623 := fun (q611 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q612 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q614 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q611 :); have q615 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q612 :); have q621 := (fun
     (q613 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q618 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q617 q613 :);
     have q619 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q615 q618 :); have q620 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q614 q619 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q620 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q621 :)
   have q624 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q623 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q625 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q610 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q624
   have q635 := fun (q626 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q627 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q629 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q626 :); have q630 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q627 :); have q633 := (fun (q628 : 1 ≤ log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q631 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q630 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q628) :);
     have q632 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q629 q631 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q632 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q633 :)
   have q636 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q635 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q645 := fun (q637 : 0 < q90) (q638 : @LE.le ℝ _ 0 (Nat.cast p.val)) => have q643 := (fun (q639 : @LE.le ℝ _ (Nat.cast p.val) 0) => have q640 := (OAI.NumberTheory.HeckeWeil.Money.DB.logZero _ q638 q639 :);
     have q641 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q640 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q637 q641 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q643 :)
   have q646 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q55 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q59)
   have q647 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q646
   have q648 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
   have q649 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q648 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q3 99))
   have q650 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
   have q651 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q649 q650
   have q652 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q651 (@And.left _ _ (@ParamV.P_bounds u))
   have q653 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q647 q652
   have q654 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q653 (@low _ _ d _ _ _ _ _ h)
   have q655 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast p.val)
   have q656 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q655
   have q657 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q645 q654 q656
   have q658 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast M)
   have q659 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q655 q658
   have q660 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q659 (@ple _ _ d _ _ _ _ _ h)
   have q661 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q657 q660
   have q662 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q661
   have q663 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q80) (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q2 1)
   have q664 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q2 2
   have q665 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have q666 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q665
   have q667 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q2 1
   have q668 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q666 q667
   have q669 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q664 q668
   have q670 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q669
   have q671 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr r) q670
   have q676 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (Nat.cast M) 2
   have q677 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q658 q665
   have q678 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (Nat.cast M) 1
   have q679 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q677 q678
   have q680 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q676 q679
   have q681 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q680 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr r)
   have q682 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 207
   have q683 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 206
   have q684 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q650 q683
   have q685 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 206
   have q686 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q684 q685
   have q687 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q682 q686
   have q688 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q681 q687
   have q689 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q688 hr
   have q692 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q657 q660
   have q693 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 200000000 q653
   have q694 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.B
   have q695 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999
   have q696 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q650 q695
   have q697 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199999999
   have q698 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q696 q697
   have q699 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q694 q698
   have q700 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q699
   have q701 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q700 (ParamV.D_real u)
   have q702 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q693 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q701)
   have q703 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q702
   have q704 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q80) q703
   have q706 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q701
   have q707 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q702 q706
   have q708 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q653 (@low _ _ d _ _ _ _ _ h)
   have q709 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q647 q652
   have q710 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q59
   have q711 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q646 q710
   have q712 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q32
   have q713 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q714 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q4
   have q715 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q3 100
   have q716 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 200000000
   have q717 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 207
   have q718 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (Nat.cast M) 2
   have q722 := fun (q1 : (¬r ≤ (q2 ^ 2)⁻¹ :)) => have q672 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q671 q1 :); have q673 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q672 :);
     have q674 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q663 q673 :); have q675 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q662 q674 :); have q690 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q675 q689 :);
     have q691 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q675 :); have q705 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q704 q673 :);
     have q719 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q323 q356 q394 q428 q609 q625 q61 q636 q690 q691 q692 q705 q707 q708 q654 q709 q711 q54 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q31
     (@exp_pos _) q34) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper log_one q712 (@log_exp _) q713 q714 q715 q716 q717 q718 (log_inv q80) (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q2 2) :);
     have q720 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q71 q719 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q62 q720 :)
   exact Classical.byContradiction q722)

lemma log_grid (u : ParamV) :
    log (u.D ^ ((2 * u.dim)^2) : ℕ) ≤ stepCost u := by
  rw [Nat.cast_pow, log_pow]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := 2 * u.dim
   let q3 : ℝ := Nat.cast (Param.r u.base)
   let q4 := log q3
   have q5 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q4
   have q6 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q7 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q6 2
   have q13 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
   have q14 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q13
   have q20 := fun (q8 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q9 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q11 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q8 :); have q12 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q9 :); have q18 := (fun
     (q10 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q15 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q14 q10 :); have q16 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q12 q15 :);
     have q17 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q11 q16 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q17 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q18 :)
   have q21 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q20 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q22 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q7 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q21
   have q23 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q26 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q26 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q24 q27
   have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q28 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q23 q29
   have q31 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q30
   let q32 : ℝ := Nat.cast u.base.t
   have q33 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q32
   have q34 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q31 q33
   have q35 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q34 (Param.t_big u.base)
   have q36 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q35
   have q37 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q22 q36
   let q39 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q32)
   let q40 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q32
   have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q39) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q40)
   have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q43
   have q45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q40) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q39)
   have q46 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q45
   have q52 := fun (q38 : q39 = q40) (q41 : q39 ≤ q4) => have q47 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q44 q46 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q38) :); have q50 := (fun (q42 : q4 < q40) =>
     have q48 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q39 q4 q46 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)) q41)
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q4 q40 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)) q44 q42) :);
     have q49 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q47 q48 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q49 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q50 :)
   have q53 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q32 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q54 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have q55 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q53 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q54)
   have q56 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q32 q54
   have q57 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
   have q58 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q57 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q32 q32 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q33))
   have q59 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q58
   have q60 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q59 (Param.r_eq u.base)
   have q61 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q56 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q60)
   have q62 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q52 q55 q61
   have q63 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) q37 q62
   have q64 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q5 q63
   let q66 := log (ParamV.P u ^ 200000000)
   let q67 := log (ParamV.P u)
   let q68 := OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q67
   let q69 := log (Nat.cast (ParamV.D u))
   let q70 := OAI.NumberTheory.HeckeWeil.Money.scale 268435456 q67
   let q73 : ℝ := Nat.cast u.dim
   let q74 := log q73
   let q75 := q32 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
   let q76 := log q75
   let q77 := log q69
   let q78 := log q67
   let q79 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q73
   let q80 := q79 ^ 2
   let q81 := q69 * q80
   let q82 := log q81
   let q83 := log q80
   let q84 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q4
   let q85 := q84 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1000000 999999
   let q86 := log q85
   let q87 := log q84
   let q88 := q84 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 49
   let q89 := log q88
   let q90 := log (q3 ^ 100)
   let q91 := log q79
   let q92 := OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q76
   let q93 := log q32
   let q94 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q4
   let q95 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q84
   let q96 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q91
   have q125 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q69
   have q126 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q67
   have q127 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q126 28
   have q135 := fun (q128 : 0 < q81) (q129 : 0 ≤ q80) => have q133 := (fun (q130 : q69 ≤ 0) => have q131 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q130 q129 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q131 q128 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q133 :)
   have q150 := fun (q65 : q66 = q68 → q69 ≤ q66 → 0 < q69 → q69 ≤ q70) (q71 : q66 = q68 → q69 ≤ q66 → 0 < q69 → q69 < q70) (q72 : q74 ≤ q76 → q77 < OAI.NumberTheory.HeckeWeil.Money.scale 28 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q78 → log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → q40 ≤ q4 → log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 1 → q82 = q77 + q83 → OAI.NumberTheory.HeckeWeil.Money.scale 1000000 q86 = OAI.NumberTheory.HeckeWeil.Money.scale 1000001 q87 → OAI.NumberTheory.HeckeWeil.Money.scale 50 q89 = OAI.NumberTheory.HeckeWeil.Money.scale 51 q87 → q90 ≤ q67 → q91 = log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q74 → q4 ≤ q39 → q39 = q40 → q92 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q93 → log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q93 → OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) → log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 → log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) → OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 → log 1 = 0 → q67 ≤ q85 → 0 ≤ q32 → q88 < q81 → q90 = q94 → log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q95 = q94 → q83 = q96 → q84 ≤ 0)
     (q97 : q74 ≤ q76) (q98 : log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q99 : q40 ≤ q4) (q100 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q101 : q69 ≤ q66) (q102 : q90 ≤ q67) (q103 : q91 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q74) (q104 : q4 ≤ q39) (q105 : q39 = q40)
     (q106 : q92 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q93) (q107 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q93) (q108 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q109 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q110 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
     (q111 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q112 : log 1 = 0) (q113 : q67 ≤ q85) (q114 : 0 ≤ q32) (q115 : q88 < q81)
     (q116 : 0 < OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1000000 999999) (q117 : q90 = q94) (q118 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q119 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q120 : q66 = q68) (q121 : q95 = q94) (q122 : q83 = q96) (q123 : 0 ≤ q80) => have q148 := (fun (q124 : 0 ≤ q84) => have q136 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpNN _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 49) q124 :);
     have q137 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q136 q115 :); have q138 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q135 q137 q123 :);
     have q139 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ q125 _ q70 _ q127 q138 (q65 q120 q101 q138) :); have q140 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q139 q113 :);
     have q141 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q125 _ q70 _ q127 q138 (q71 q120 q101 q138) :); have q142 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q137 :);
     have q143 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 1000000 999999 q124 :); have q144 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 50 49 q124 :);
     have q145 := (q72 q97 q141 q98 q99 q100 q142 q143 q144 q102 q103 q104 q105 q106 q107 q108 q109 q110 q111 q112 q113 q114 q115 q117 q118 q119 q121 q122 :);
     have q146 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpZeroPos _ _ q116 q124 q145 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q140 q146 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q148 :)
   have q155 := OAI.NumberTheory.HeckeWeil.Money.payScale 524288 200000000 (OAI.NumberTheory.HeckeWeil.Money.scale 524288 q69 + (OAI.NumberTheory.HeckeWeil.Money.scale 104857600000000 q67 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q66))
     (OAI.NumberTheory.HeckeWeil.Money.scale 524288 q69 + (OAI.NumberTheory.HeckeWeil.Money.scale 209715200000000 q67 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q66)) q67 (@OAI.NumberTheory.HeckeWeil.Money.payRight 104857600000000 _ _ _ q67
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 104857600000000 _ _ _ q67 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 104857600000000 104857600000000 q67)))
   have q158 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 524288 q69
   have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 209715200000000 q67 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q66) _ q158
   have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 524288 q66
   have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 209715200000000 q67) _ q160
   have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q69) _ q161
   have q165 := OAI.NumberTheory.HeckeWeil.Money.payScale 390625 268435456 (OAI.NumberTheory.HeckeWeil.Money.scale 0 q69 + (OAI.NumberTheory.HeckeWeil.Money.scale 104857600000000 q67 + OAI.NumberTheory.HeckeWeil.Money.scale 524288 q66))
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 q69 + (OAI.NumberTheory.HeckeWeil.Money.scale 209715200000000 q67 + OAI.NumberTheory.HeckeWeil.Money.scale 524288 q66)) q67 (@OAI.NumberTheory.HeckeWeil.Money.payRight 104857600000000 _ _ _ q67
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 104857600000000 _ _ _ q67 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 104857600000000 104857600000000 q67)))
   have q171 := fun (q151 : q66 = q68) (q152 : q69 ≤ q66) (q153 : 0 < q69) => have q156 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q151 :); have q157 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 524288 _ _ _ q66 (@OAI.NumberTheory.HeckeWeil.Money.payRight 524288 _ _ _ q66 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 524288 q66))) q155 q156 :);
     have q163 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q159 q162 q152 :); have q164 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q157 q163 :); have q169 := (fun (q154 : q70 < q69) =>
     have q166 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q165 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 390625 _ _ _ q69 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 390625 q69)) q154 :);
     have q167 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q166 (@OAI.NumberTheory.HeckeWeil.Money.payLt 133662 _ _ _ _ q69 (@OAI.NumberTheory.HeckeWeil.Money.payZero 133663 _)
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 133663 _ _ _ q69 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 390625 133663 q69)) q153) :); have q168 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q164 q167 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q168 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q169 :)
   have q172 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q171
   have q182 := fun (q173 : q66 = q68) (q174 : q69 ≤ q66) (q175 : 0 < q69) => have q177 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 524288 _ _ _ q66 q68
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 524288 _ _ _ q66 (@OAI.NumberTheory.HeckeWeil.Money.payRight 524288 _ _ _ q66 q160)) q155 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q66 q68 q173))
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 524288 _ _ _ q69 q66 q159 q162 q174) :); have q180 := (fun (q176 : q70 ≤ q69) => have q178 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 390625 _ _ _ q70 q69 q165 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 390625 _ _ _ q69 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 390625 q69)) q176)
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 133662 _ _ _ _ q69 (@OAI.NumberTheory.HeckeWeil.Money.payZero 133663 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 133663 _ _ _ q69
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 390625 133663 q69)) q175) :); have q179 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q177 q178 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q179 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q180 :)
   have q183 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q182
   let q214 := OAI.NumberTheory.HeckeWeil.Money.scale 181008384000000 q87
   let q215 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q89
   let q216 := q214 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q215)
   have q217 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q83
   let q218 := OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log q4)
   have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q218 _ q217
   have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q74) _ q219
   have q221 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q216 _ q220
   let q222 := OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q91
   let q223 := OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994703351892037575 (log 1) + q222
   let q224 := OAI.NumberTheory.HeckeWeil.Money.scale 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197388800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023578885496775
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q223)
   have q225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q224 _ q221
   let q226 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q82
   let q227 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q77 + q226
   let q228 := log q40
   let q229 := OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 q228
   let q230 := q229 + OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 q93
   let q231 := q227 + (OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994699802885496775 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q230)
   let q232 := OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q76
   let q233 := OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q78
   let q234 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q86
   let q235 := q234 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   let q236 := q231 + (q232 + q233 + q235)
   have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ q225
   have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918400000000 354918400000000 q91
   have q239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994703351892037575 (log 1)) _ q238
   have q240 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197388800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023578885496775 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q239
   have q241 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q240
   let q242 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q83 + q218
   let q243 := OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q74 + q242
   let q244 := q243 + q216
   have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q244 _ q241
   have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ q245
   let q247 := OAI.NumberTheory.HeckeWeil.Money.scale 709836800000000 q91
   let q248 := OAI.NumberTheory.HeckeWeil.Money.scale 51197388800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023578885496775 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994703351892037575 (log 1) + q247)
   let q249 := OAI.NumberTheory.HeckeWeil.Money.scale 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q248 + q244 + q236
   have q250 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200000000 2 (q224 + q244 + q236) q249 q91 q246
   have q253 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q253
   have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q248 _ q254
   have q256 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q244 _ q255
   have q257 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ q256
   let q258 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q248 + q244
   let q259 := q258 + q236
   have q260 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549002991616 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q259 q249 1 q257
   have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549002991616 3549002991616 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q262 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q261
   have q263 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q248 _ q262
   have q264 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q244 _ q263
   have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ q264
   have q266 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549002991616 1 q259 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098005983232
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q248 + q244 + q236)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q265
   have q269 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q235 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549002991616 q233 _ q232 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3549002991616 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549002991616 3549002991616 _)))
   have q270 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q231 _ q269
   have q271 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q258 _ q270
   have q273 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994703351892037575 7098013081600 (log 1)
   have q274 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q247 _ q273
   have q275 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197388800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023578885496775 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q274
   have q276 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q275
   have q277 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q244 _ q276
   let q278 := OAI.NumberTheory.HeckeWeil.Money.scale 7098005983232 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q78
   let q279 := q232 + q278
   have q280 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q231 + (q279 + q235)) _ q277
   have q282 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q283 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q282
   have q284 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ q283
   have q285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q279 _ q284
   have q286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q231 _ q285
   let q287 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197388800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023578885496775
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994710449905119175 (log 1) + q247))
   let q288 := q287 + q244
   have q289 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q286
   let q290 := q231 + (q279 + (q234 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q291 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549006540800 1 (q288 + q290) (q288 + (q231 + (q279 + (q234 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q289
   have q292 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
   have q293 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q292
   have q294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ q293
   have q295 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q279 _ q294
   have q296 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q231 _ q295
   have q297 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q296
   have q298 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q291 q297
   have q299 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549006540800 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q300 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q215 _ q299
   have q301 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q214 _ q300
   have q302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ q301
   have q303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q287 _ q302
   have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q290 _ q303
   let q309 := OAI.NumberTheory.HeckeWeil.Money.scale 7098013081600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q215
   let q310 := q214 + q309
   let q311 := q243 + q310
   have q312 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197388800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016480872415175 7098013081600 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q313 := OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994706900898578375 (log 1) + q247
   have q314 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q313 _ q312
   have q315 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q314
   have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q311 _ q315
   have q317 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q290 _ q316
   let q318 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197388800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016480872415175
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q313) + q311
   have q319 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549006540800 2 (q318 + q290) (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197388800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023578885496775
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q313) + q311 + q290) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q317
   have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994706900898578375 3549006540800 (log 1)
   have q321 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q247 _ q320
   have q322 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197388800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023578885496775 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q321
   have q323 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q322
   have q324 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q311 _ q323
   have q325 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q290 _ q324
   have q326 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q319 q325
   have q327 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q292
   have q328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ q327
   have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q279 _ q328
   have q330 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q231 _ q329
   have q331 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q318 _ q330
   let q333 := q234 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   have q334 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q333 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 354918400000000 _ q232 q278 q76 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 354918400000000 q76))
   have q335 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q231 _ q334
   have q336 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q318 _ q335
   let q337 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q76
   let q338 := q337 + q278
   let q339 := q338 + q333
   let q340 := q318 + (q231 + q339)
   have q341 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549184 100000000 q340 (q318 + (q231 + (q279 + q333))) q76 q336
   have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994699802885496775 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549184 _ _ q229 q93 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549006540800 3549184 q93))
   have q343 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q227 _ q342
   have q344 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q339 _ q343
   have q345 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q318 _ q344
   let q346 := OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994699802885496775 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q229 + OAI.NumberTheory.HeckeWeil.Money.scale 3549010089984 q93)
   let q347 := q227 + q346
   let q348 := q347 + q339
   have q349 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549184 1 q340 (q318 + q348) q93 q345
   have q352 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994706900898578375 (log 1)) _ q238
   have q353 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197388800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016480872415175 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q352
   have q354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q353
   have q355 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q311 _ q354
   have q356 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q348 _ q355
   have q357 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197388800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016480872415175 354918400000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q358 := OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994706900898578375 (log 1) + q222
   have q359 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q358 _ q357
   have q360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q359
   have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q311 _ q360
   have q362 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q348 _ q361
   let q363 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197388800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000371399272415175
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q358)
   have q364 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q363 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 354918400000000 q243 _ q310 q74 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 354918400000000 _ _ q242 q74
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918400000000 354918400000000 q74)))
   have q365 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q348 _ q364
   have q366 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q362 q365
   let q370 := OAI.NumberTheory.HeckeWeil.Money.scale 709836800000000 q74
   let q371 := q370 + q242
   have q372 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q371 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 181008384000000 _ q214 q309 q87 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 181008384000000 q87))
   have q373 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q363 _ q372
   have q374 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q348 _ q373
   let q375 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q87
   let q376 := q363 + (q371 + (q375 + q309)) + q348
   have q377 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549184000000 51 q376 (q363 + (q371 + q310) + q348) q87 q374
   have q378 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q371 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 q309 _ q375 q89 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 q215 _ _ q89
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 177459200000000 q89)))
   have q379 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q363 _ q378
   have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q348 _ q379
   let q381 := OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q89
   let q382 := OAI.NumberTheory.HeckeWeil.Money.scale 7098013081600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q381
   let q383 := q363 + (q371 + (q375 + q382))
   let q384 := q383 + q348
   have q385 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549184000000 50 q376 q384 q89 q380
   have q387 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q347 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ q333 q338 q86 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 _ q234 _ q86
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q86)))
   have q388 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q383 _ q387
   let q389 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q86
   let q390 := q338 + (q389 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   let q391 := q347 + q390
   let q392 := q383 + q391
   have q393 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200 1000000 q392 q384 q86 q388
   have q394 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q363 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459377459200 _ _ q371 q87 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459377459200 q375 _ q382 q87
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459377459200 q87)))
   have q395 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q391 _ q394
   let q396 := OAI.NumberTheory.HeckeWeil.Money.scale 177459377459200 q87 + q382
   let q397 := q363 + (q371 + q396)
   have q398 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200 1000001 q392 (q397 + q391) q87 q395
   have q400 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q390 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 _ q227 q346 q82 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ q226 _ q82
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q82)))
   have q401 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q397 _ q400
   have q402 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 177459200000000 q77
   have q403 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q82) _ q402
   have q404 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q346 _ q403
   have q405 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q390 _ q404
   have q406 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q397 _ q405
   let q407 := OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q77 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q82
   let q408 := q407 + q346 + q390
   have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q408 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ _ q363 q83 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 q371 _ q396 q83
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 q242 _ q370 q83 q219)))
   have q410 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q406 q409
   let q416 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q83
   let q417 := q370 + (q416 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q4))
   have q418 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q381 _ q299
   have q419 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459377459200 q87) _ q418
   have q420 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q417 _ q419
   have q421 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q363 _ q420
   have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q408 _ q421
   have q423 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q396 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549006540800 _ _ q370 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549006540800 _ q218 q416 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3549006540800 _)))
   have q424 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q363 _ q423
   have q425 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q408 _ q424
   have q426 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q422 q425
   have q427 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459377459200 3549006540800 q87
   have q428 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q381) _ q427
   have q429 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q417 _ q428
   have q430 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q363 _ q429
   have q431 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q408 _ q430
   have q433 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994696253878955975 3549006540800 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q434 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q229 + OAI.NumberTheory.HeckeWeil.Money.scale 3549184 q93) _ q433
   have q435 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q407 _ q434
   have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q390 _ q435
   let q437 := q417 + (q214 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q381))
   let q438 := q363 + q437
   have q439 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q438 _ q436
   have q440 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994699802885496775 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549006540800 _ _ q229 q93 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549184 3549006540800 q93))
   have q441 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q407 _ q440
   have q442 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q390 _ q441
   have q443 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q438 _ q442
   have q444 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q439 q443
   have q445 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549006540800 3549006540800 q228
   have q446 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 q93) _ q445
   have q447 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994696253878955975 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q446
   have q448 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q407 _ q447
   have q449 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q390 _ q448
   have q450 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q438 _ q449
   have q453 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 371399272415175 51197388800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q454 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q358 _ q453
   have q455 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q454
   have q456 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q437 _ q455
   let q457 := OAI.NumberTheory.HeckeWeil.Money.scale 7098013081600 q228
   let q458 := q407 + (OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994696253878955975 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q457 + OAI.NumberTheory.HeckeWeil.Money.scale 3549184 q93))
   let q459 := q458 + q390
   have q460 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q459 _ q456
   let q461 := OAI.NumberTheory.HeckeWeil.Money.scale 371399272415175 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q358
   let q462 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q461 + q437 + q459
   have q463 := OAI.NumberTheory.HeckeWeil.Money.payScale 5119738880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q462 (q438 + q459) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q460
   let q464 := OAI.NumberTheory.HeckeWeil.Money.scale 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q461 + q437 + q459
   have q465 := OAI.NumberTheory.HeckeWeil.Money.payScale 5119738880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q462 q464 1
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q459 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q437 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q461 _ q254)))
   have q469 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918400000000 16480872415175 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q470 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q358 _ q469
   have q471 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q470
   have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q437 _ q471
   have q473 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q459 _ q472
   let q474 := OAI.NumberTheory.HeckeWeil.Money.scale 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q358)
   let q475 := q474 + q437
   let q476 := q475 + q459
   have q477 := OAI.NumberTheory.HeckeWeil.Money.payScale 866456675 19021 q476 q464 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q473
   have q478 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q282
   have q479 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q389 _ q478
   have q480 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q338 _ q479
   have q481 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q458 _ q480
   have q482 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q475 _ q481
   let q483 := q389 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   have q484 := OAI.NumberTheory.HeckeWeil.Money.payScale 866456675 4096 q476 (q475 + (q458 + (q338 + q483))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q482
   have q486 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q483 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549002991616 q233 q278 q337 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3549002991616 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549002991616 3549002991616 _)))
   have q487 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q458 _ q486
   have q488 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q475 _ q487
   have q489 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994696253878955975 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549002991616 _ _ q457 q93 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549184 3549002991616 q93))
   have q490 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q407 _ q489
   let q491 := q337 + q233
   let q492 := q491 + q483
   have q493 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q492 _ q490
   have q494 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q475 _ q493
   have q496 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 177459200000000 q89
   have q497 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q496
   have q498 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q214 _ q497
   have q499 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q417 _ q498
   have q500 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q474 _ q499
   let q501 := q457 + OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 q93
   have q502 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q407 + (OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994696253878955975 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q501) + q492) _ q500
   have q503 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q82
   have q504 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q77) _ q503
   have q505 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994696253878955975 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q501) _ q504
   have q506 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q492 _ q505
   let q507 := q417 + q216
   let q508 := q474 + q507
   have q509 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q508 _ q506
   let q516 := OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q77 + q226
   have q517 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994696253878955975 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q518 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q501 _ q517
   have q519 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q516 _ q518
   have q520 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q492 _ q519
   have q521 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q508 _ q520
   have q522 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994706900898578375 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994696253878955975
     (log 1)
   have q523 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q522
   have q524 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q523
   have q525 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q524
   have q526 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q507 _ q525
   let q527 := q516 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q501)
   have q528 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q527 + q492) _ q526
   have q536 := fun (q529 : 0 < q40) (q530 : 0 ≤ q32) => have q534 := (fun (q531 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q532 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q531 q530 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q532 q529 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q534 :)
   have q540 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q483 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ q233 q337 q78 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ _ _ q78
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q78)))
   have q541 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q527 _ q540
   let q542 := OAI.NumberTheory.HeckeWeil.Money.scale 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 102394777599999999999999999999999999999999999999999999999999999999999999999999999999999999999999989403154777534350 (log 1) + q222))
   let q543 := q542 + q507
   have q544 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q543 _ q541
   have q545 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q86
   have q546 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q545
   have q547 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q337 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q78)) _ q546
   have q548 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q527 _ q547
   have q549 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q543 _ q548
   have q556 := fun (q550 : 0 < q84) => have q554 := (fun (q551 : q4 ≤ 0) => have q552 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q5 q551 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q552 q550 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q554 :)
   let q561 := q337 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q78) + q235
   have q562 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 q93) _ q445
   have q563 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q562
   have q564 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q516 _ q563
   have q565 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q561 _ q564
   have q566 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q543 _ q565
   have q567 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q216 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549006540800 _ _ q370 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549006540800 _ q218 q416 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3549006540800 _)))
   have q568 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q542 _ q567
   let q569 := q516 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q230) + q561
   have q570 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q569 _ q568
   have q574 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994703351892037575 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994699802885496775
     (log 1)
   have q575 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q574
   have q576 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q575
   have q577 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q576
   let q578 := q416 + q218
   let q579 := q370 + q578 + q216
   have q580 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q579 _ q577
   have q581 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q569 _ q580
   have q582 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918400000000 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994699802885496775 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q583 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q223 _ q582
   have q584 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q583
   have q585 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q579 _ q584
   have q586 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q569 _ q585
   let q587 := OAI.NumberTheory.HeckeWeil.Money.scale 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999995054721285496775
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q223) + q579
   have q588 := OAI.NumberTheory.HeckeWeil.Money.payScale 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994699802885496775 1
     (OAI.NumberTheory.HeckeWeil.Money.scale 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q223) + q579 + q569) (q587 + q569) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q586
   have q589 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994699802885496775 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q590 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q230 _ q589
   have q591 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q516 _ q590
   have q592 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q561 _ q591
   have q593 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q587 _ q592
   have q594 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q588 q593
   have q596 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q587 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 q231 _ q561 q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 q227 q516 _ q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 _ _ q226 q77 q402)))
   have q597 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197388799999999999999999999999999999999999999999999999999999999999999999999999999999999999999995054721285496775 4968857600000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q598 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q223 _ q597
   have q599 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35490029916160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549002991616
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q598
   have q600 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q579 _ q599
   let q601 := q231 + q561
   have q602 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q601 _ q600
   let q603 := q224 + q579
   have q604 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200000000 28 (q587 + q601) (q603 + q601) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q602
   have q605 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q235 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ q233 q337 q78 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ _ _ q78
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q78)))
   have q606 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q231 _ q605
   have q607 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q603 _ q606
   have q608 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q604 q607
   have q610 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q224 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 354918400000000 _ _ q216 q74 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 354918400000000 _ q370 q578 q74
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918400000000 354918400000000 q74)))
   have q611 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q231 + (q491 + q235)) _ q610
   have q612 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q231 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 354918400000000 q491 _ q235 q76 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 354918400000000 q337 q232 q233 q76
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 354918400000000 q76)))
   have q613 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q224 + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q74 + q578 + q216)) _ q612
   have q622 := fun (q184 : q95 = q94 → q39 = q40 → 0 < q84 → q4 ≤ q39 → 0 < q40) (q185 : q95 = q94 → q90 = q94 → q90 ≤ q67 → 0 < q84 → OAI.NumberTheory.HeckeWeil.Money.scale 32 q4 ≤ q67) (q186 : q74 ≤ q76)
     (q187 : q77 < OAI.NumberTheory.HeckeWeil.Money.scale 28 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q78) (q188 : log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q189 : q40 ≤ q4) (q190 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q191 : q82 = q77 + q83)
     (q192 : OAI.NumberTheory.HeckeWeil.Money.scale 1000000 q86 = OAI.NumberTheory.HeckeWeil.Money.scale 1000001 q87) (q193 : OAI.NumberTheory.HeckeWeil.Money.scale 50 q89 = OAI.NumberTheory.HeckeWeil.Money.scale 51 q87) (q194 : q90 ≤ q67)
     (q195 : q91 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q74) (q196 : q4 ≤ q39) (q197 : q39 = q40) (q198 : q92 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q93) (q199 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q93) (q200 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q201 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q202 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
     (q203 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q204 : log 1 = 0) (q205 : q67 ≤ q85) (q206 : 0 ≤ q32) (q207 : q88 < q81)
     (q208 : q90 = q94) (q209 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q210 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q211 : q95 = q94) (q212 : q83 = q96) => have q251 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q212 :); have q252 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q237 q250 q251 :);
     have q267 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q260 q266 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q210) :); have q268 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q252 q267 :);
     have q272 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q265 q271 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q209) :); have q281 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 7098013081600 _) q280 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q204) :); have q305 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q298 q304
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q202) :); have q306 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q281 q305 :); have q307 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q272 q306 :);
     have q308 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q268 q307 :); have q332 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q326 q331 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q201) :);
     have q350 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q198 :); have q351 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q341 q349 q350 :); have q367 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q356 q366
     (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q91 _ q195) :); have q368 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q351 q367 :); have q369 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q332 q368 :);
     have q386 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q377 q385 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q193) :); have q399 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q393 q398
     (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q192) :); have q411 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q401 q410 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q82 _ q191) :);
     have q412 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q399 q411 :); have q413 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q386 q412 :); have q414 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q369 q413 :);
     have q415 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q308 q414 :); have q466 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q463 q465 q203 :);
     have q485 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q477 q484 q200 :); have q495 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q488 q494 q199 :);
     have q595 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q581 q594 q188 :); have q609 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q596 q608 q187 :);
     have q614 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q611 q613 q186 :); have q615 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q609 q614 :); have q616 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q595 q615 :);
     have q620 := (fun (q213 : 0 < q84) => have q432 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q426 q431 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q87 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ q4 q213)) :);
     have q451 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ (q184 q211 q197 q213 q196) :); have q452 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q444 q450 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q451) :);
     have q467 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q452 q466 :); have q468 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q432 q467 :); have q510 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 49) q213 :); have q511 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q510 q207 :); have q512 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q502 q509 q511 :);
     have q513 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q495 q512 :); have q514 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q485 q513 :); have q515 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q468 q514 :);
     have q537 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q536 (q184 q211 q197 q213 q196) q206 :); have q538 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q6 _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q537 q190 :); have q539 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q521 q528 q538 :); have q557 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q556 q213 :);
     have q558 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q4) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q4 _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) 5) _ _ _ q126 q557
     (q185 q211 q208 q194 q213) :); have q559 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q558 q205 :); have q560 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q544 q549 q559 :);
     have q571 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q566 q570 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q40 q228 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q40) _ q4 _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) (q184 q211 q197 q213 q196) q189) :); have q572 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q560 q571 :); have q573 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q539 q572 :);
     have q617 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q573 q616 :); have q618 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q515 q617 :); have q619 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q415 q618 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q619 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q620 :)
   let q628 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q84
   let q629 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q40 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q39
   let q630 := q94 + q628 + q629
   have q631 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q630 (q94 + q95 + q629) q84 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q84 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q95 q94 q84
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q84)))
   have q632 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q630 (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4 + q628 + q629) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q629 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q94 _ q628 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q4)))
   have q636 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q39
   have q637 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q40) _ q636
   have q638 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4 + q628) _ q637
   have q639 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q40
   have q640 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q39) _ q639
   have q641 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4 + q628) _ q640
   have q644 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4 + q628 + (OAI.NumberTheory.HeckeWeil.Money.scale 200 q40 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q39))
   have q645 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q84)
   have q646 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q40 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q39) _ q645
   have q654 := fun (q623 : q95 = q94) (q624 : q39 = q40) (q625 : 0 < q84) (q626 : q4 ≤ q39) => have q633 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q623 :);
     have q634 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q631 q632 q633 :); have q635 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q624 :);
     have q642 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q638 q641 q635 :); have q643 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q634 q642 :);
     have q647 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q644 q646 q625 :); have q648 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q94 _ q95 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q4))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q629 _ q39 q637) q626 :); have q652 := (fun (q627 : q40 ≤ 0) =>
     have q649 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 100 _ _ _ q40 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ _ q40 q640)
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) q627) q648 :); have q650 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q647 q649 :); have q651 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q643 q650 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q651 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q652 :)
   have q655 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q654
   let q661 := OAI.NumberTheory.HeckeWeil.Money.scale 25 q67 + OAI.NumberTheory.HeckeWeil.Money.scale 25 q90
   let q662 := OAI.NumberTheory.HeckeWeil.Money.scale 2500 q4 + q628 + q661
   have q663 := OAI.NumberTheory.HeckeWeil.Money.payScale 17 1 q662 (OAI.NumberTheory.HeckeWeil.Money.scale 2500 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 17 q84 + q661) q84 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17 _ _ _ q84
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 17 q628 _ _ q84 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17 q84)))
   let q664 := OAI.NumberTheory.HeckeWeil.Money.scale 4200 q4 + q628 + q661
   have q665 := OAI.NumberTheory.HeckeWeil.Money.payScale 17 100 q662 q664 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1700 _ _ q661 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1700 _ _ q628 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2500 1700 q4)))
   let q668 := OAI.NumberTheory.HeckeWeil.Money.scale 1700 q4 + q628 + q661
   have q669 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 100 q668 q664 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2500 _ _ q661 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2500 _ _ q628 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1700 2500 q4)))
   have q672 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q90
   have q673 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25 q67) _ q672
   have q674 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1700 q4 + q628) _ q673
   have q675 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q67
   have q676 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25 q90) _ q675
   have q677 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1700 q4 + q628) _ q676
   have q679 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 32 q668 q662 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 800 _ _ q661 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 800 _ _ q628 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1700 800 q4)))
   have q687 := fun (q656 : q95 = q94) (q657 : q90 = q94) (q658 : q90 ≤ q67) (q659 : 0 < q84) => have q666 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q656 :);
     have q667 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q663 q665 q666 :); have q670 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q669 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q661 _ _ q90
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 _ _ _ q90 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q90))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q657) :);
     have q671 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q667 q670 :); have q678 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q674 q677 q658 :); have q681 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.payZero 17 q662) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17 _ _ q661 q84 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17 q628 _ _ q84 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17 q84))) q659 :);
     have q685 := (fun (q660 : q67 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q4) => have q680 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q677 q679 q660 :);
     have q682 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q680 q681 :); have q683 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q678 q682 :); have q684 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q671 q683 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q684 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q685 :)
   have q688 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q687
   have q689 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q622 q655 q688
   have q690 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q73
   have q691 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q75
   have q692 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q73
   have q693 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ 1 _ q24 q692
   have q694 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q693 (And.left (ParamV.dim_bounds u))
   have q695 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q694
   have q699 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (Nat.cast u.Y)
   have q700 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q75) _ q699
   have q701 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q73) _ q700
   have q702 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Nat.cast u.Y)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q75)
   have q703 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q73) _ q702
   have q709 := fun (q696 : Nat.cast u.Y ≤ q75) (q697 : q73 ≤ Nat.cast u.Y) => have q704 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q701 q703 q696 :); have q707 := (fun (q698 : q75 < q73) =>
     have q705 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q75 q73 q703 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q73 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q73)) q698)
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q73 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q73 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q73)) q701 q697) :);
     have q706 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q704 q705 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q706 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q707 :)
   have q710 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y)
   have q711 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
   have q712 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
   have q713 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
   have q714 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
   have q715 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
   have q716 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q714 q715
   have q717 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
   have q718 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
   have q719 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q717 q718
   have q720 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q716 q719
   have q721 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q713 q720
   have q722 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q721
   have q723 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
   have q724 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q722 q723
   have q725 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q24 q724
   have q726 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
   have q727 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q725 q726
   have q728 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q712 q727
   have q729 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q711 q728
   have q730 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q33 q729
   have q731 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q710 q730
   have q732 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q731 (ParamV.y_small u)
   have q733 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q692 q710
   have q734 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q733 (And.right (ParamV.dim_bounds u))
   have q735 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q709 q732 q734
   have q736 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q690 _ _ _ q691 q695 q735
   have q737 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q6 1
   have q743 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
   have q744 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q743
   have q750 := fun (q738 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q739 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q741 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q738 :); have q742 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q739 :); have q748 := (fun
     (q740 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q745 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q744 q740 :);
     have q746 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q742 q745 :); have q747 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q741 q746 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q747 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q748 :)
   have q751 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q750 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q752 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q737 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q751
   have q762 := fun (q753 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q754 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q756 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q753 :); have q757 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q754 :); have q760 := (fun (q755 : 1 ≤ log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q758 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q757 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q755) :);
     have q759 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q756 q758 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q759 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q760 :)
   have q763 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q762 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q764 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q56 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q60)
   have q765 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q764
   have q766 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
   have q767 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q766 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q3 99))
   have q768 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
   have q769 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q767 q768
   have q770 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q769 (@And.left _ _ (@ParamV.P_bounds u))
   have q771 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q765 q770
   have q772 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 200000000 q771
   have q773 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ParamV.D u))
   have q774 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.B
   have q775 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999
   have q776 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q768 q775
   have q777 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199999999
   have q778 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q776 q777
   have q779 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q774 q778
   have q780 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q773 q779
   have q781 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q780 (ParamV.D_real u)
   have q782 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q772 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q781)
   have q783 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q781
   have q784 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q782 q783
   have q785 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q765 q770
   have q786 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q73
   have q787 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q786 q695
   have q788 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q787
   have q789 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q60
   have q790 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q764 q789
   have q791 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q33
   have q792 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q791
   have q793 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q794 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
   have q795 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl
   have q796 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q67
   have q797 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1000001 6
   have q798 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) ((10 ^ 6 : ℝ) :)
   have q799 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1000000
   have q800 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 6
   have q801 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 5
   have q802 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q714 q801
   have q803 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 5
   have q804 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
   have q805 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q803 q804
   have q806 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q802 q805
   have q807 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q800 q806
   have q808 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q807
   have q809 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 999999 0
   have q810 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q808 q809
   have q811 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q799 q810
   have q812 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
   have q813 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q811 q812
   have q814 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q798 q813
   have q815 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q797 q814
   have q816 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q84 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q4 _)) q815
   have q817 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) 1.000001) _ _ q796 q816
   have q818 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q817 (@And.right _ _ (@ParamV.P_bounds u))
   have q819 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow q2 2
   have q820 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (Nat.cast q2) 2
   have q821 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul 2 u.dim
   have q822 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have q823 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q822 q692
   have q824 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q821 q823
   have q825 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q824 q822
   have q826 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q79 1
   have q827 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q825 q826
   have q828 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q820 q827
   have q829 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q819 q828
   have q830 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q69
   have q831 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q829 q830
   have q832 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q80 q69
   have q833 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q831 q832
   have q834 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 102 2
   have q835 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 102) ((10 ^ 2 : ℝ) :)
   have q836 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 101
   have q837 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 2
   have q838 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q714 q822
   have q839 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 1
   have q840 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl
   have q841 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q839 q840
   have q842 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q838 q841
   have q843 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q837 q842
   have q844 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q843
   have q845 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99 0
   have q846 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q844 q845
   have q847 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q836 q846
   have q848 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 101 0 0 99 50 49 rfl
   have q849 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q847 q848
   have q850 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q835 q849
   have q851 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q834 q850
   have q852 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q84 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q4 _)) q851
   have q853 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (stepCost u) _ _ q833 q852
   have q856 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1000000 999999
   have q857 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q3 100
   have q858 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q859 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 200000000
   have q860 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q4
   have q863 := fun (q1 : (¬Nat.cast (q2 ^ 2) * log (Nat.cast (ParamV.D u)) ≤ stepCost u :)) => have q854 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q853 q1 :); have q855 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q854 :);
     have q861 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q150 q172 q183 q689 q736 q752 q62 q763 q784 q785 q788 q790 q55 q792 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q32
     (@exp_pos _) q35) q793 q794 q795 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper log_one q818 q791 q855 q856 q857 (@log_exp _) q858 q859 q860 (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q79 2)
     (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q79 1) :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q64 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q861) :)
   exact Classical.byContradiction q863)

lemma log_division (u : ParamV) :
    log (u.D ^ (2 * u.dim) : ℕ) ≤ stepCost u := by
  rw [Nat.cast_pow, log_pow]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (Param.r u.base)
   let q3 := log q2
   have q4 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q3
   have q5 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q6 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q5 2
   have q12 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
   have q13 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q12
   have q19 := fun (q7 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q8 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q10 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q7 :); have q11 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q8 :); have q17 := (fun
     (q9 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q14 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q13 q9 :); have q15 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q11 q14 :);
     have q16 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q10 q15 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q16 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q17 :)
   have q20 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q19 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q21 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q6 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q20
   have q22 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q25 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q26 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q23 q26
   have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q27 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q22 q28
   have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q29
   let q31 : ℝ := Nat.cast u.base.t
   have q32 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q31
   have q33 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q30 q32
   have q34 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q33 (Param.t_big u.base)
   have q35 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q34
   have q36 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q21 q35
   let q38 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q31)
   let q39 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q31
   have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q38) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q39)
   have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3) _ q42
   have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q39) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q38)
   have q45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3) _ q44
   have q51 := fun (q37 : q38 = q39) (q40 : q38 ≤ q3) => have q46 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q43 q45 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q37) :); have q49 := (fun (q41 : q3 < q39) =>
     have q47 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q38 q3 q45 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) q40)
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q3 q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) q43 q41) :);
     have q48 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q46 q47 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q48 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q49 :)
   have q52 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q31 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q53 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have q54 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q52 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q53)
   have q55 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q31 q53
   have q56 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
   have q57 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q56 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q31 q31 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q32))
   have q58 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q57
   have q59 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q58 (Param.r_eq u.base)
   have q60 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q55 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q59)
   have q61 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q51 q54 q60
   have q62 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q36 q61
   have q63 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q4 q62
   let q65 := log (ParamV.P u ^ 200000000)
   let q66 := log (ParamV.P u)
   let q67 := OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q66
   let q68 := log (Nat.cast (ParamV.D u))
   let q69 := OAI.NumberTheory.HeckeWeil.Money.scale 268435456 q66
   let q72 : ℝ := Nat.cast u.dim
   let q73 := log q72
   let q74 := q31 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
   let q75 := log q74
   let q76 := log q68
   let q77 := log q66
   let q78 := q68 * q72
   let q79 := log q78
   let q80 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q78
   let q81 := log q80
   let q82 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q3
   let q83 := q82 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1000000 999999
   let q84 := log q83
   let q85 := log q82
   let q86 := q82 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 49
   let q87 := log q86
   let q88 := log (q2 ^ 100)
   let q89 := OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q75
   let q90 := log q31
   let q91 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q3
   let q92 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q82
   have q119 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q68
   have q120 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q66
   have q121 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q120 28
   have q129 := fun (q122 : 0 < q78) (q123 : 0 ≤ q72) => have q127 := (fun (q124 : q68 ≤ 0) => have q125 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q124 q123 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q125 q122 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q127 :)
   have q132 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q78
   have q137 := fun (q130 : 0 < q80) => have q135 := (fun (q131 : q78 ≤ 0) => have q133 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q132 q131 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q133 q130 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q135 :)
   have q154 := fun (q64 : q65 = q67 → q68 ≤ q65 → 0 < q68 → q68 ≤ q69) (q70 : q65 = q67 → q68 ≤ q65 → 0 < q68 → q68 < q69) (q71 : q73 ≤ q75 → q76 < OAI.NumberTheory.HeckeWeil.Money.scale 28 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q77 → log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → q39 ≤ q3 → log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 1 → q79 = q76 + q73 → q81 = log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q79 → OAI.NumberTheory.HeckeWeil.Money.scale 1000000 q84 = OAI.NumberTheory.HeckeWeil.Money.scale 1000001 q85 → OAI.NumberTheory.HeckeWeil.Money.scale 50 q87 = OAI.NumberTheory.HeckeWeil.Money.scale 51 q85 → q88 ≤ q66 → q3 ≤ q38 → q38 = q39 → q89 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q90 → log
     (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q90 → OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) → log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 → log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) → OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 → log 1 = 0 → q66 ≤ q83 → 0 ≤ q31 → q86 < q80 → q88 = q91 → log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q92 = q91 → q82 ≤ 0)
     (q93 : q73 ≤ q75) (q94 : log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q95 : q39 ≤ q3) (q96 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q97 : q68 ≤ q65) (q98 : q88 ≤ q66) (q99 : q3 ≤ q38) (q100 : q38 = q39) (q101 : q89 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q90) (q102 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q90) (q103 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q104 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q105 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
     (q106 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q107 : log 1 = 0) (q108 : q66 ≤ q83) (q109 : 0 ≤ q31) (q110 : q86 < q80)
     (q111 : 0 ≤ q72) (q112 : 0 < OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1000000 999999) (q113 : q88 = q91) (q114 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q115 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q116 : q65 = q67) (q117 : q92 = q91) => have q152 := (fun (q118 : 0 ≤ q82) => have q138 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpNN _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 49) q118 :);
     have q139 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q138 q110 :); have q140 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q137 q139 :); have q141 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q129 q140 q111 :);
     have q142 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ q119 _ q69 _ q121 q141 (q64 q116 q97 q141) :); have q143 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q142 q108 :);
     have q144 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q119 _ q69 _ q121 q141 (q70 q116 q97 q141) :); have q145 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q140 :);
     have q146 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q139 :); have q147 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 1000000 999999 q118 :); have q148 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 50 49 q118 :);
     have q149 := (q71 q93 q144 q94 q95 q96 q145 q146 q147 q148 q98 q99 q100 q101 q102 q103 q104 q105 q106 q107 q108 q109 q110 q113 q114 q115 q117 :); have q150 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpZeroPos _ _ q112 q118 q149 :);
     (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q143 q150 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q152 :)
   have q159 := OAI.NumberTheory.HeckeWeil.Money.payScale 524288 200000000 (OAI.NumberTheory.HeckeWeil.Money.scale 524288 q68 + (OAI.NumberTheory.HeckeWeil.Money.scale 104857600000000 q66 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q65))
     (OAI.NumberTheory.HeckeWeil.Money.scale 524288 q68 + (OAI.NumberTheory.HeckeWeil.Money.scale 209715200000000 q66 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q65)) q66 (@OAI.NumberTheory.HeckeWeil.Money.payRight 104857600000000 _ _ _ q66
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 104857600000000 _ _ _ q66 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 104857600000000 104857600000000 q66)))
   have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 524288 q68
   have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 209715200000000 q66 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q65) _ q162
   have q164 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 524288 q65
   have q165 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 209715200000000 q66) _ q164
   have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q68) _ q165
   have q169 := OAI.NumberTheory.HeckeWeil.Money.payScale 390625 268435456 (OAI.NumberTheory.HeckeWeil.Money.scale 0 q68 + (OAI.NumberTheory.HeckeWeil.Money.scale 104857600000000 q66 + OAI.NumberTheory.HeckeWeil.Money.scale 524288 q65))
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 q68 + (OAI.NumberTheory.HeckeWeil.Money.scale 209715200000000 q66 + OAI.NumberTheory.HeckeWeil.Money.scale 524288 q65)) q66 (@OAI.NumberTheory.HeckeWeil.Money.payRight 104857600000000 _ _ _ q66
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 104857600000000 _ _ _ q66 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 104857600000000 104857600000000 q66)))
   have q175 := fun (q155 : q65 = q67) (q156 : q68 ≤ q65) (q157 : 0 < q68) => have q160 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q155 :); have q161 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 524288 _ _ _ q65 (@OAI.NumberTheory.HeckeWeil.Money.payRight 524288 _ _ _ q65 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 524288 q65))) q159 q160 :);
     have q167 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q163 q166 q156 :); have q168 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q161 q167 :); have q173 := (fun (q158 : q69 < q68) =>
     have q170 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q169 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 390625 _ _ _ q68 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 390625 q68)) q158 :);
     have q171 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q170 (@OAI.NumberTheory.HeckeWeil.Money.payLt 133662 _ _ _ _ q68 (@OAI.NumberTheory.HeckeWeil.Money.payZero 133663 _)
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 133663 _ _ _ q68 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 390625 133663 q68)) q157) :); have q172 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q168 q171 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q172 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q173 :)
   have q176 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q175
   have q186 := fun (q177 : q65 = q67) (q178 : q68 ≤ q65) (q179 : 0 < q68) => have q181 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 524288 _ _ _ q65 q67
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 524288 _ _ _ q65 (@OAI.NumberTheory.HeckeWeil.Money.payRight 524288 _ _ _ q65 q164)) q159 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q65 q67 q177))
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 524288 _ _ _ q68 q65 q163 q166 q178) :); have q184 := (fun (q180 : q69 ≤ q68) => have q182 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 390625 _ _ _ q69 q68 q169 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 390625 _ _ _ q68 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 390625 q68)) q180)
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 133662 _ _ _ _ q68 (@OAI.NumberTheory.HeckeWeil.Money.payZero 133663 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 133663 _ _ _ q68
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 390625 133663 q68)) q179) :); have q183 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q181 q182 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q183 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q184 :)
   have q187 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q186
   let q217 := OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log q3)
   let q218 := OAI.NumberTheory.HeckeWeil.Money.scale 181008384000000 q85
   let q219 := q217 + q218
   let q220 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q87
   let q221 := q220 + OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q76
   let q222 := q219 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q221)
   let q223 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q73
   let q224 := OAI.NumberTheory.HeckeWeil.Money.scale 51197414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023578885496775 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994880811092037575 (log 1) + q223)
   have q225 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q226 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q225
   have q227 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q224 _ q226
   have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q227
   let q229 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q79
   let q230 := q229 + OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q81
   let q231 := log q39
   let q232 := OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 q231
   let q233 := q232 + OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 q90
   let q234 := q230 + (OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994877262085496775 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q233)
   let q235 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q75
   let q236 := OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q77
   let q237 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q84
   let q238 := q237 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   let q239 := q234 + (q235 + q236 + q238)
   have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ q228
   let q241 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q224 + q222
   let q242 := q241 + q239
   let q243 := OAI.NumberTheory.HeckeWeil.Money.scale 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q224 + q222
   have q244 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549004766208 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q242 (q243 + q239) 1 q240
   have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549004766208 3549004766208 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q246 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q245
   have q247 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q224 _ q246
   have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q247
   have q249 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ q248
   have q250 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549004766208 1 q242 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098009532416
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q224 + q222 + q239)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q249
   have q252 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q238 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549004766208 q236 _ q235 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3549004766208 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549004766208 3549004766208 _)))
   have q253 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ q252
   have q254 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q241 _ q253
   have q257 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994880811092037575 7098013081600 (log 1)
   have q258 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q223 _ q257
   have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023578885496775 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q258
   have q260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q259
   have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q260
   let q262 := OAI.NumberTheory.HeckeWeil.Money.scale 7098009532416 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q77
   let q263 := q235 + q262
   have q264 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q234 + (q263 + q238)) _ q261
   have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q266
   have q268 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q237 _ q267
   have q269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q263 _ q268
   have q270 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ q269
   let q271 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023578885496775
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994887909105119175 (log 1) + q223))
   let q272 := q271 + q222
   have q273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q272 _ q270
   let q274 := q234 + (q263 + (q237 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q275 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549006540800 1 (q272 + q274) (q272 + (q234 + (q263 + (q237 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q273
   have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
   have q277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q276
   have q278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q237 _ q277
   have q279 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q263 _ q278
   have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ q279
   have q281 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q272 _ q280
   have q282 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q275 q281
   have q283 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549006540800 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q284 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q221 _ q283
   have q285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q219 _ q284
   have q286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q271 _ q285
   have q287 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q274 _ q286
   let q289 := OAI.NumberTheory.HeckeWeil.Money.scale 7098013081600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q221
   let q290 := q219 + q289
   have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016480872415175 7098013081600 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q292 := OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994884360098578375 (log 1) + q223
   have q293 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q292 _ q291
   have q294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q293
   have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q290 _ q294
   have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q274 _ q295
   let q297 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016480872415175
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q292)
   let q298 := q297 + q290
   have q299 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549006540800 2 (q298 + q274) (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023578885496775
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q292) + q290 + q274) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q296
   have q300 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994884360098578375 3549006540800 (log 1)
   have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q223 _ q300
   have q302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023578885496775 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q301
   have q303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q302
   have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q290 _ q303
   have q305 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q274 _ q304
   have q306 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q299 q305
   have q307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q276
   have q308 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q237 _ q307
   have q309 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q263 _ q308
   have q310 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ q309
   have q311 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q310
   let q316 := q237 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   have q317 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q316 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 _ q235 q262 q75 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q75))
   have q318 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ q317
   have q319 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q318
   let q320 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q75
   let q321 := q320 + q262
   let q322 := q321 + q316
   let q323 := q298 + (q234 + q322)
   have q324 := OAI.NumberTheory.HeckeWeil.Money.payScale 1774592 100000000 q323 (q298 + (q234 + (q263 + q316))) q75 q319
   have q325 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994877262085496775 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1774592 _ _ q232 q90 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549006540800 1774592 q90))
   have q326 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q325
   have q327 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q322 _ q326
   have q328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q327
   let q329 := OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994877262085496775 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q232 + OAI.NumberTheory.HeckeWeil.Money.scale 3549008315392 q90)
   let q330 := q230 + q329
   let q331 := q330 + q322
   let q332 := q298 + q331
   have q333 := OAI.NumberTheory.HeckeWeil.Money.payScale 1774592 1 q323 q332 q90 q328
   have q336 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q297 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 181008384000000 _ q219 q289 q85 (@OAI.NumberTheory.HeckeWeil.Money.payRight 181008384000000 _ q218 q217 q85
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 181008384000000 q85)))
   have q337 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q331 _ q336
   let q338 := q217 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q85
   let q339 := q297 + (q338 + q289) + q331
   have q340 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549184000000 51 q339 q332 q85 q337
   have q341 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 177459200000000 q87
   have q342 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q76) _ q341
   have q343 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7098013081600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q342
   have q344 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q338 _ q343
   have q345 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q297 _ q344
   have q346 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q331 _ q345
   let q347 := OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q87
   let q348 := OAI.NumberTheory.HeckeWeil.Money.scale 7098013081600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + (q347 + OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q76)
   let q349 := q297 + (q338 + q348)
   let q350 := q349 + q331
   have q351 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549184000000 50 q339 q350 q87 q346
   have q353 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q330 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ q316 q321 q84 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 _ q237 _ q84
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q84)))
   have q354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q349 _ q353
   let q355 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q84
   let q356 := q321 + (q355 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   let q357 := q330 + q356
   let q358 := q349 + q357
   have q359 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200 1000000 q358 q350 q84 q354
   have q360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q297 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459377459200 q338 _ q348 q85 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459377459200 _ _ q217 q85
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459377459200 q85)))
   have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q357 _ q360
   let q362 := q217 + OAI.NumberTheory.HeckeWeil.Money.scale 177459377459200 q85
   let q363 := q362 + q348
   let q364 := q297 + q363
   have q365 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200 1000001 q358 (q364 + q357) q85 q361
   have q369 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q356 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 _ q230 q329 q81 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ _ q229 q81
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q81)))
   have q370 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q364 _ q369
   have q371 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016480872415175 177459200000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q372 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q292 _ q371
   have q373 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q372
   have q374 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q363 _ q373
   let q375 := q229 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q81
   let q376 := q375 + q329 + q356
   have q377 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q374
   have q378 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q356 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 q375 _ q329 q79 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 q229 _ _ q79
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 177459200000000 q79)))
   let q379 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000193940072415175
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q292)
   have q380 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q379 + q363) _ q378
   have q381 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q377 q380
   have q383 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7098013081600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ _ q347 q76 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 177459200000000 q76))
   have q384 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q362 _ q383
   have q385 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q379 _ q384
   have q386 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q385
   have q387 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 177459200000000 q73
   have q388 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994884360098578375 (log 1)) _ q387
   have q389 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000193940072415175 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q388
   have q390 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q389
   let q391 := q347 + OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q76
   have q392 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q362 + (OAI.NumberTheory.HeckeWeil.Money.scale 7098013081600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q391)) _ q390
   have q393 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q392
   have q394 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q386 q393
   let q396 := OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q73
   let q397 := OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994884360098578375 (log 1) + q396
   let q398 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000193940072415175
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q397)
   have q399 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q391 _ q283
   have q400 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q3) + OAI.NumberTheory.HeckeWeil.Money.scale 177459377459200 q85) _ q399
   have q401 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q398 _ q400
   have q402 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q401
   have q403 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3549006540800 (log q3)
   have q404 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459377459200 q85) _ q403
   have q405 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7098013081600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q391) _ q404
   have q406 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q398 _ q405
   have q407 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q406
   have q408 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q402 q407
   have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459377459200 3549006540800 q85
   have q410 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q3)) _ q409
   have q411 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q391) _ q410
   have q412 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q398 _ q411
   have q413 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q412
   have q419 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994873713078955975 3549006540800 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q420 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q232 + OAI.NumberTheory.HeckeWeil.Money.scale 1774592 q90) _ q419
   have q421 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q375 _ q420
   have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q356 _ q421
   let q423 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q3) + q218
   let q424 := q423 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q391)
   let q425 := q398 + q424
   have q426 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q425 _ q422
   have q427 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994877262085496775 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549006540800 _ _ q232 q90 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1774592 3549006540800 q90))
   have q428 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q375 _ q427
   have q429 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q356 _ q428
   have q430 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q425 _ q429
   have q431 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q426 q430
   have q432 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549006540800 3549006540800 q231
   have q433 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1774592 q90) _ q432
   have q434 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994873713078955975 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q433
   have q435 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q375 _ q434
   have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q356 _ q435
   have q437 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q425 _ q436
   have q440 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 193940072415175 51197414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q441 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q397 _ q440
   have q442 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q441
   have q443 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q424 _ q442
   let q444 := OAI.NumberTheory.HeckeWeil.Money.scale 7098013081600 q231
   let q445 := q375 + (OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994873713078955975 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q444 + OAI.NumberTheory.HeckeWeil.Money.scale 1774592 q90))
   let q446 := q445 + q356
   have q447 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q446 _ q443
   let q448 := OAI.NumberTheory.HeckeWeil.Money.scale 193940072415175 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q397
   let q449 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q448 + q424 + q446
   have q450 := OAI.NumberTheory.HeckeWeil.Money.payScale 5119741440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q449 (q425 + q446) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q447
   let q451 := OAI.NumberTheory.HeckeWeil.Money.scale 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q448 + q424 + q446
   have q452 := OAI.NumberTheory.HeckeWeil.Money.payScale 5119741440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q449 q451 1
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q446 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q424 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q448 _ q226)))
   have q455 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 16480872415175 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q456 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q397 _ q455
   have q457 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q456
   have q458 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q424 _ q457
   have q459 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q446 _ q458
   let q460 := OAI.NumberTheory.HeckeWeil.Money.scale 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q397)
   let q461 := q460 + q424
   let q462 := q461 + q446
   have q463 := OAI.NumberTheory.HeckeWeil.Money.payScale 866456675 19021 q462 q451 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q459
   have q464 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q266
   have q465 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q355 _ q464
   have q466 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q321 _ q465
   have q467 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q445 _ q466
   have q468 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q461 _ q467
   let q469 := q355 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   have q470 := OAI.NumberTheory.HeckeWeil.Money.payScale 866456675 4096 q462 (q461 + (q445 + (q321 + q469))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q468
   have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q469 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549004766208 q236 q262 q320 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3549004766208 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549004766208 3549004766208 _)))
   have q473 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q445 _ q472
   have q474 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q461 _ q473
   have q475 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994873713078955975 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549004766208 _ _ q444 q90 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1774592 3549004766208 q90))
   have q476 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q375 _ q475
   let q477 := q320 + q236
   let q478 := q477 + q469
   have q479 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q478 _ q476
   have q480 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q461 _ q479
   have q482 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q76) _ q341
   have q483 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q482
   have q484 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q423 _ q483
   have q485 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q460 _ q484
   let q486 := q444 + OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 q90
   have q487 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q375 + (OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994873713078955975 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q486) + q478) _ q485
   have q488 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994873713078955975 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q486) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ _ q229 q81 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q81))
   have q489 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q478 _ q488
   let q490 := OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + (q220 + OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q76)
   let q491 := q423 + q490
   let q492 := q460 + q491
   have q493 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q492 _ q489
   have q500 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994873713078955975 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q501 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q486 _ q500
   have q502 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q501
   have q503 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q478 _ q502
   have q504 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q492 _ q503
   have q505 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994884360098578375 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994873713078955975
     (log 1)
   have q506 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q396 _ q505
   have q507 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q506
   have q508 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q507
   have q509 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q491 _ q508
   let q510 := q230 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q486)
   have q511 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q510 + q478) _ q509
   have q519 := fun (q512 : 0 < q39) (q513 : 0 ≤ q31) => have q517 := (fun (q514 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q515 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q514 q513 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q515 q512 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q517 :)
   have q523 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q469 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ q236 q320 q77 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ _ _ q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q77)))
   have q524 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q510 _ q523
   let q525 := OAI.NumberTheory.HeckeWeil.Money.scale 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 102394828799999999999999999999999999999999999999999999999999999999999999999999999999999999999999989758073177534350 (log 1) + q396))
   let q526 := q525 + q491
   have q527 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q526 _ q524
   have q528 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q84
   have q529 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q528
   have q530 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q320 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q77)) _ q529
   have q531 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q510 _ q530
   have q532 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q526 _ q531
   have q539 := fun (q533 : 0 < q82) => have q537 := (fun (q534 : q3 ≤ 0) => have q535 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q4 q534 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q535 q533 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q537 :)
   let q544 := q320 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q77) + q238
   have q545 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 q90) _ q432
   have q546 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q545
   have q547 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q546
   have q548 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q544 _ q547
   have q549 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q526 _ q548
   let q550 := q230 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q233) + q544
   have q551 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q550 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549006540800 q491 _ q525 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3549006540800 q423 q219 q490 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3549006540800 _ q217 q218 _ q403)))
   have q555 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994880811092037575 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994877262085496775
     (log 1)
   have q556 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q396 _ q555
   have q557 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q556
   have q558 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q557
   let q559 := q219 + q490
   have q560 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q559 _ q558
   have q561 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q550 _ q560
   have q562 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994877262085496775 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q563 := OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994880811092037575 (log 1) + q396
   have q564 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q563 _ q562
   have q565 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q564
   have q566 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q559 _ q565
   have q567 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q550 _ q566
   let q568 := OAI.NumberTheory.HeckeWeil.Money.scale 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999995054721285496775
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q563)
   let q569 := q568 + q559
   have q570 := OAI.NumberTheory.HeckeWeil.Money.payScale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994877262085496775 1
     (OAI.NumberTheory.HeckeWeil.Money.scale 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q563) + q559 + q550) (q569 + q550) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q567
   have q571 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994877262085496775 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q572 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _ q571
   have q573 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q572
   have q574 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q544 _ q573
   have q575 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q569 _ q574
   have q576 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q570 q575
   have q578 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549006540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ _ q220 q76 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 177459200000000 q76))
   have q579 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q219 _ q578
   have q580 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q568 _ q579
   let q581 := q234 + q544
   have q582 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q581 _ q580
   have q583 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999995054721285496775 4968857600000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q584 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q563 _ q583
   have q585 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q584
   have q586 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q585
   have q587 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q581 _ q586
   let q588 := OAI.NumberTheory.HeckeWeil.Money.scale 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 51197414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023578885496775
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q563) + q222
   have q589 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200000000 28 (q568 + q222 + q581) (q588 + q581) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q587
   have q590 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q238 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ q236 q320 q77 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ _ _ q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q77)))
   have q591 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ q590
   have q592 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q588 _ q591
   have q593 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q589 q592
   have q595 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999994880811092037575 (log 1)) _ q387
   have q596 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51197414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023578885496775 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q595
   have q597 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35490047662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3549004766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q596
   have q598 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q597
   have q599 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q234 + (q477 + q238)) _ q598
   have q600 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 q477 _ q238 q75 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 q320 q235 q236 q75
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q75)))
   have q601 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ q600
   have q610 := fun (q188 : q92 = q91 → q38 = q39 → 0 < q82 → q3 ≤ q38 → 0 < q39) (q189 : q92 = q91 → q88 = q91 → q88 ≤ q66 → 0 < q82 → OAI.NumberTheory.HeckeWeil.Money.scale 32 q3 ≤ q66) (q190 : q73 ≤ q75)
     (q191 : q76 < OAI.NumberTheory.HeckeWeil.Money.scale 28 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q77) (q192 : log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q193 : q39 ≤ q3) (q194 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q195 : q79 = q76 + q73)
     (q196 : q81 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q79) (q197 : OAI.NumberTheory.HeckeWeil.Money.scale 1000000 q84 = OAI.NumberTheory.HeckeWeil.Money.scale 1000001 q85)
     (q198 : OAI.NumberTheory.HeckeWeil.Money.scale 50 q87 = OAI.NumberTheory.HeckeWeil.Money.scale 51 q85) (q199 : q88 ≤ q66) (q200 : q3 ≤ q38) (q201 : q38 = q39) (q202 : q89 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q90) (q203 : log
     (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q90) (q204 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q205 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q206 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
     (q207 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q208 : log 1 = 0) (q209 : q66 ≤ q83) (q210 : 0 ≤ q31) (q211 : q86 < q80)
     (q212 : q88 = q91) (q213 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q214 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q215 : q92 = q91) => have q251 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q244 q250 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q214) :); have q255 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q249 q254
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q213) :); have q256 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q251 q255 :); have q265 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 7098013081600 _) q264 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q208) :); have q288 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q282 q287
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q206) :); have q312 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q306 q311 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q205) :);
     have q313 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q288 q312 :); have q314 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q265 q313 :); have q315 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q256 q314 :);
     have q334 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q202 :); have q335 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q324 q333 q334 :); have q352 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q340 q351
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q198) :); have q366 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q359 q365 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q197) :);
     have q367 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q352 q366 :); have q368 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q335 q367 :); have q382 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q370 q381
     (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q81 _ q196) :); have q395 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q380 q394 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q79 _ q195) :);
     have q453 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q450 q452 q207 :); have q471 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q463 q470 q204 :);
     have q481 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q474 q480 q203 :); have q577 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q561 q576 q192 :);
     have q594 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q582 q593 q191 :); have q602 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q599 q601 q190 :);
     have q603 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q594 q602 :); have q604 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q577 q603 :); have q608 := (fun (q216 : 0 < q82) =>
     have q414 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q408 q413 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q85 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ q3 q216)) :);
     have q415 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q395 q414 :); have q416 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q382 q415 :); have q417 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q368 q416 :);
     have q418 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q315 q417 :); have q438 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ (q188 q215 q201 q216 q200) :);
     have q439 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q431 q437 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q438) :); have q454 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q439 q453 :);
     have q494 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 49) q216 :); have q495 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q494 q211 :);
     have q496 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q487 q493 q495 :); have q497 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q481 q496 :); have q498 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q471 q497 :);
     have q499 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q454 q498 :); have q520 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q519 (q188 q215 q201 q216 q200) q210 :);
     have q521 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q5 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q520 q194 :); have q522 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q504 q511 q521 :);
     have q540 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q539 q216 :); have q541 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q3) _
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q3 _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) 5) _ _ _ q120 q540 (q189 q215 q212 q199 q216) :); have q542 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q541 q209 :);
     have q543 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q527 q532 q542 :); have q552 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q549 q551 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q39 q231
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q39) _ q3 _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) (q188 q215 q201 q216 q200) q193) :); have q553 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q543 q552 :);
     have q554 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q522 q553 :); have q605 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q554 q604 :); have q606 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q499 q605 :);
     have q607 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q418 q606 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q607 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q608 :)
   let q616 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q82
   let q617 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q39 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q38
   let q618 := q91 + q616 + q617
   have q619 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q618 (q91 + q92 + q617) q82 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q82 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q92 q91 q82
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q82)))
   have q620 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q618 (OAI.NumberTheory.HeckeWeil.Money.scale 200 q3 + q616 + q617) q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q617 q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q91 _ q616 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q3)))
   have q624 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q38
   have q625 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q39) _ q624
   have q626 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q3 + q616) _ q625
   have q627 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q39
   have q628 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q38) _ q627
   have q629 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q3 + q616) _ q628
   have q632 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (OAI.NumberTheory.HeckeWeil.Money.scale 200 q3 + q616 + (OAI.NumberTheory.HeckeWeil.Money.scale 200 q39 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q38))
   have q633 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q3) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q82)
   have q634 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q39 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q38) _ q633
   have q642 := fun (q611 : q92 = q91) (q612 : q38 = q39) (q613 : 0 < q82) (q614 : q3 ≤ q38) => have q621 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q611 :);
     have q622 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q619 q620 q621 :); have q623 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q612 :);
     have q630 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q626 q629 q623 :); have q631 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q622 q630 :);
     have q635 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q632 q634 q613 :); have q636 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q91 _ q92 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q3))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q617 _ q38 q625) q614 :); have q640 := (fun (q615 : q39 ≤ 0) =>
     have q637 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 100 _ _ _ q39 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ _ q39 q628)
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) q615) q636 :); have q638 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q635 q637 :); have q639 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q631 q638 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q639 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q640 :)
   have q643 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q642
   let q649 := OAI.NumberTheory.HeckeWeil.Money.scale 25 q66 + OAI.NumberTheory.HeckeWeil.Money.scale 25 q88
   let q650 := OAI.NumberTheory.HeckeWeil.Money.scale 2500 q3 + q616 + q649
   have q651 := OAI.NumberTheory.HeckeWeil.Money.payScale 17 1 q650 (OAI.NumberTheory.HeckeWeil.Money.scale 2500 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 17 q82 + q649) q82 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17 _ _ _ q82
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 17 q616 _ _ q82 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17 q82)))
   let q652 := OAI.NumberTheory.HeckeWeil.Money.scale 4200 q3 + q616 + q649
   have q653 := OAI.NumberTheory.HeckeWeil.Money.payScale 17 100 q650 q652 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1700 _ _ q649 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1700 _ _ q616 q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2500 1700 q3)))
   let q656 := OAI.NumberTheory.HeckeWeil.Money.scale 1700 q3 + q616 + q649
   have q657 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 100 q656 q652 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2500 _ _ q649 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2500 _ _ q616 q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1700 2500 q3)))
   have q660 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q88
   have q661 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25 q66) _ q660
   have q662 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1700 q3 + q616) _ q661
   have q663 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q66
   have q664 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25 q88) _ q663
   have q665 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1700 q3 + q616) _ q664
   have q667 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 32 q656 q650 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 800 _ _ q649 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 800 _ _ q616 q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1700 800 q3)))
   have q675 := fun (q644 : q92 = q91) (q645 : q88 = q91) (q646 : q88 ≤ q66) (q647 : 0 < q82) => have q654 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q644 :);
     have q655 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q651 q653 q654 :); have q658 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q657 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q649 _ _ q88
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 _ _ _ q88 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q88))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q645) :);
     have q659 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q655 q658 :); have q666 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q662 q665 q646 :); have q669 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.payZero 17 q650) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17 _ _ q649 q82 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17 q616 _ _ q82 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17 q82))) q647 :);
     have q673 := (fun (q648 : q66 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q3) => have q668 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q665 q667 q648 :);
     have q670 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q668 q669 :); have q671 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q666 q670 :); have q672 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q659 q671 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q672 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q673 :)
   have q676 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q675
   have q677 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q610 q643 q676
   have q678 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q72
   have q679 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q74
   have q680 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q72
   have q681 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ 1 _ q23 q680
   have q682 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q681 (And.left (ParamV.dim_bounds u))
   have q683 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q682
   have q687 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (Nat.cast u.Y)
   have q688 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q74) _ q687
   have q689 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q72) _ q688
   have q690 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Nat.cast u.Y)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q74)
   have q691 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q72) _ q690
   have q697 := fun (q684 : Nat.cast u.Y ≤ q74) (q685 : q72 ≤ Nat.cast u.Y) => have q692 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q689 q691 q684 :); have q695 := (fun (q686 : q74 < q72) =>
     have q693 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q74 q72 q691 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q72 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q72)) q686)
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q72 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q72 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q72)) q689 q685) :);
     have q694 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q692 q693 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q694 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q695 :)
   have q698 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y)
   have q699 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
   have q700 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
   have q701 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
   have q702 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
   have q703 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
   have q704 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q702 q703
   have q705 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
   have q706 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
   have q707 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q705 q706
   have q708 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q704 q707
   have q709 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q701 q708
   have q710 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q709
   have q711 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
   have q712 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q710 q711
   have q713 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q23 q712
   have q714 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
   have q715 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q713 q714
   have q716 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q700 q715
   have q717 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q699 q716
   have q718 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q32 q717
   have q719 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q698 q718
   have q720 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q719 (ParamV.y_small u)
   have q721 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q680 q698
   have q722 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q721 (And.right (ParamV.dim_bounds u))
   have q723 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q697 q720 q722
   have q724 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q678 _ _ _ q679 q683 q723
   have q725 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q5 1
   have q731 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
   have q732 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q731
   have q738 := fun (q726 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q727 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q729 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q726 :); have q730 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q727 :); have q736 := (fun
     (q728 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q733 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q732 q728 :);
     have q734 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q730 q733 :); have q735 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q729 q734 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q735 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q736 :)
   have q739 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q738 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q740 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q725 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q739
   have q750 := fun (q741 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q742 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q744 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q741 :); have q745 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q742 :); have q748 := (fun (q743 : 1 ≤ log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q746 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q745 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q743) :);
     have q747 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q744 q746 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q747 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q748 :)
   have q751 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q750 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q752 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q55 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q59)
   have q753 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q752
   have q754 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
   have q755 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q754 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q2 99))
   have q756 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
   have q757 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q755 q756
   have q758 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q757 (@And.left _ _ (@ParamV.P_bounds u))
   have q759 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q753 q758
   have q760 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 200000000 q759
   have q761 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ParamV.D u))
   have q762 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.B
   have q763 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999
   have q764 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q756 q763
   have q765 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199999999
   have q766 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q764 q765
   have q767 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q762 q766
   have q768 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q761 q767
   have q769 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q768 (ParamV.D_real u)
   have q770 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q760 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q769)
   have q771 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q769
   have q772 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q770 q771
   have q773 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q753 q758
   have q774 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q59
   have q775 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q752 q774
   have q776 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q32
   have q777 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q776
   have q778 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q779 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
   have q780 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl
   have q781 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q66
   have q782 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1000001 6
   have q783 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) ((10 ^ 6 : ℝ) :)
   have q784 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1000000
   have q785 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 6
   have q786 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 5
   have q787 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q702 q786
   have q788 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 5
   have q789 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
   have q790 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q788 q789
   have q791 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q787 q790
   have q792 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q785 q791
   have q793 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q792
   have q794 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 999999 0
   have q795 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q793 q794
   have q796 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q784 q795
   have q797 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
   have q798 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q796 q797
   have q799 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q783 q798
   have q800 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q782 q799
   have q801 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q82 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 _)) q800
   have q802 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) 1.000001) _ _ q781 q801
   have q803 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q802 (@And.right _ _ (@ParamV.P_bounds u))
   have q804 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul 2 u.dim
   have q805 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have q806 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q805 q680
   have q807 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q804 q806
   have q808 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q68
   have q809 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q807 q808
   have q810 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q809 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q80 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q72 q68)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q78 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q72 q68)))
   have q811 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 102 2
   have q812 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 102) ((10 ^ 2 : ℝ) :)
   have q813 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 101
   have q814 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 2
   have q815 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q702 q805
   have q816 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 1
   have q817 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl
   have q818 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q816 q817
   have q819 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q815 q818
   have q820 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q814 q819
   have q821 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q820
   have q822 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99 0
   have q823 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q821 q822
   have q824 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q813 q823
   have q825 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 101 0 0 99 50 49 rfl
   have q826 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q824 q825
   have q827 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q812 q826
   have q828 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q811 q827
   have q829 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q82 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 _)) q828
   have q830 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (stepCost u) _ _ q810 q829
   have q833 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q680
   have q834 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1000000 999999
   have q835 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q2 100
   have q836 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q837 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 200000000
   have q838 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q3
   have q841 := fun (q1 : ¬Nat.cast (2 * u.dim) * log (Nat.cast (ParamV.D u)) ≤ stepCost u) => have q831 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q830 q1 :); have q832 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q831 :);
     have q839 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q154 q176 q187 q677 q724 q740 q61 q751 q772 q773 q775 q54 q777 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q31
     (@exp_pos _) q34) q778 q779 q780 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper log_one q803 q776 q832 q833 q834 q835 (@log_exp _) q836 q837 q838 :);
     (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q63 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q839) :)
   exact Classical.byContradiction q841)

lemma log_size (u : ParamV) {c : ℕ} (hc : c ≤ u.Y) :
    log ((ell u * u.D + 2)^c : ℕ) < u.P := by
  rw [Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_mul]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast u.base.t
   let q3 := q2 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
   let q4 := log q3
   let q5 := OAI.NumberTheory.HeckeWeil.Money.scale 11579208923731619542357098500861985127780108689666635007895884813609146620313600000000000000 q4
   let q6 := log q2
   let q7 := OAI.NumberTheory.HeckeWeil.Money.scale 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 q6
   let q8 := q7 + OAI.NumberTheory.HeckeWeil.Money.scale 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q9 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q2)
   let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431568211156000000 q9
   let q11 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q2
   let q12 := log q11
   let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 q12
   let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q13
   let q15 := q10 + q14
   let q16 := q5 + q8 + q15
   let q17 : ℝ := Nat.cast (ParamV.D u) * Nat.cast (ell u)
   let q18 := q17 + OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0
   let q19 := log q18
   let q20 := log q19
   let q21 := q19 * Nat.cast c
   let q22 := log q21
   let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 q22
   let q24 := q23 + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (log (Nat.cast c))
   let q25 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 q20 + q24
   let q26 := log (ParamV.P u ^ 300)
   have q27 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q26
   let q28 := log (ParamV.P u ^ 200000000)
   let q29 : ℝ := Nat.cast (Param.r u.base)
   let q30 := log (q29 ^ 100)
   let q31 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074315682111560000 q30
   have q32 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q28 + q31) _ q27
   have q33 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q25 _ q32
   have q34 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q33
   let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q19
   let q36 := OAI.NumberTheory.HeckeWeil.Money.scale 802670762593075866676194068079752809057717134367455255010593140736513232442267050275818700799999999999999929035958146222421934744350060475862126486064825609891509001476926993126164726938282942852 1 + q35
   let q37 := log (ParamV.P u)
   let q38 := log q29
   let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431568211156000000 q38 + OAI.NumberTheory.HeckeWeil.Money.scale 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 q37 + q39
   let q41 := q36 + q40
   let q42 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431568211156000000 q11
   let q43 := q42 + OAI.NumberTheory.HeckeWeil.Money.scale 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 (log 1)
   let q44 := OAI.NumberTheory.HeckeWeil.Money.scale 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897628329697377988942216315724864198105144352027711903504041368907953153728688601100610000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q43
   let q45 := log q17
   let q46 := log (Nat.cast (ParamV.D u))
   let q47 := log (Nat.cast (ell u))
   let q48 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q45 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q46 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q47)
   let q49 := q44 + q48
   let q50 := q41 + q49
   have q51 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q50 _ q34
   have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q49 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3000000 q40 _ q36 q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3000000 _ _ q39 q37
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3000000 q37)))
   let q53 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q26
   let q54 := q53 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q28 + q31)
   let q55 := q25 + q54 + q16
   have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q55 _ q52
   let q57 := q36 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682117560000 q37 + q39) + q49
   have q58 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 300 (q50 + q55) (q57 + q55) q37 q56
   have q59 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 300
   have q60 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q59
   have q61 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q51 q58 q60
   have q62 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q25 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q53 q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q31 q28
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q28)))
   have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q62
   have q64 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q57 _ q63
   have q65 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q49 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2000000000000 _ _ q36 q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2000000000000 _ _ q39 q37
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682117560000 2000000000000 q37)))
   let q66 := q53 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q28 + q31)
   let q67 := q25 + q66 + q16
   have q68 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q65
   let q69 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074319682117560000 q37
   let q70 := q69 + q39
   let q71 := q36 + q70 + q49 + q67
   have q72 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 200000000 (q57 + q67) q71 q37 q68
   have q73 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 200000000
   have q74 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q73
   have q75 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q64 q72 q74
   have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431568211156000000 _ q39 q69 q38
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340282366920938463463374607431568211156000000 _ _ _ q38 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 340282366920938463463374607431568211156000000 q38)))
   have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q49 _ q76
   have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q77
   let q79 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q38
   let q80 := q69 + (q79 + OAI.NumberTheory.HeckeWeil.Money.scale 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q81 := q36 + q80 + q49
   have q82 := OAI.NumberTheory.HeckeWeil.Money.payScale 3402823669209384634633746074315682111560000 100 (q81 + q67) q71 q38 q78
   have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074315682111560000 3402823669209384634633746074315682111560000 q30
   have q84 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q28) _ q83
   have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q53 _ q84
   have q86 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q25 _ q85
   have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q86
   have q88 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ q87
   have q89 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q29 100
   have q90 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q82 q88 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q89)
   have q91 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q75 q90
   have q92 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q61 q91
   have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q49 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 115792089237316195423570985008619851277801086896632321842266754289745128742392823178854400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q36 q80 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 115792089237316195423570985008619851277801086896632321842266754289745128742392823178854400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q35 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 802554970503838550480770497094744189206439333280558622688750873982223487313524657452639846399999999999999929035958146222421934744350060475862126486064825609891509001476926993126164726938282942852 115792089237316195423570985008619851277801086896632321842266754289745128742392823178854400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let q94 := q53 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q28 + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148631364223120000 q30)
   let q95 := q25 + q94
   let q96 := q95 + q16
   have q97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q96 _ q93
   let q98 := OAI.NumberTheory.HeckeWeil.Money.scale 802554970503838550480770497094744189206439333280558622688750873982223487313524657452639846399999999999999929035958146222421934744350060475862126486064825609891509001476926993126164726938282942852 1 + q35
   let q99 := q98 + q80
   let q100 := q99 + q49
   let q101 := q100 + q96
   have q102 := OAI.NumberTheory.HeckeWeil.Money.payScale 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q101
     (q81 + q96) 1 q97
   have q103 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q104 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ q103
   have q105 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _ q104
   have q106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q98 _ q105
   have q107 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q49 _ q106
   have q108 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q96 _ q107
   have q109 := OAI.NumberTheory.HeckeWeil.Money.payScale 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 1 q101
     (q98 + (q69 + (q79 + OAI.NumberTheory.HeckeWeil.Money.scale 23158417847463239084714197001723970255560217379326464368453350857949025748478564635770880000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q49 + q96)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q108
   have q110 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q102 q109 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
     (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 q8 _ q5 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 _ _ q7 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 _)))
   have q112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q95 _ q111
   have q113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q112
   have q114 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q108 q113 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
   have q115 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 (log 1)
   have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ q115
   have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897628329697377988942216315724864198105144352027711903504041368907953153728688601100610000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q116
   have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q48 _ q117
   have q119 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q118
   let q120 := q7 + OAI.NumberTheory.HeckeWeil.Money.scale 23158417847463239084714197001723970255560217379326464368453350857949025748478564635770880000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q121 := q95 + (q5 + q120 + q15)
   have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q121 _ q119
   have q123 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
   have q124 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 _) q122 q123
   have q125 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q114 q124
   have q126 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q110 q125
   have q127 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q92 q126
   have q128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q95 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11579208923731619542357098500861985127780108689666635007895884813609146620313600000000000000 _ _ q15 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11579208923731619542357098500861985127780108689666635007895884813609146620313600000000000000 _ q5 q120 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 11579208923731619542357098500861985127780108689666635007895884813609146620313600000000000000 q4)))
   let q129 := q99 + (OAI.NumberTheory.HeckeWeil.Money.scale 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897628329697377988942216315724864198105144352027711903504041368907953153728688601100610000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q42 + OAI.NumberTheory.HeckeWeil.Money.scale 231584178474632390847141970017239702555602173793332700157917696272182932406272000000 (log 1)) + q48)
   have q130 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ q128
   let q131 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q4
   let q132 := q131 + q120
   let q133 := q129 + (q95 + (q132 + q15))
   have q134 := OAI.NumberTheory.HeckeWeil.Money.payScale 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 100000000 q133 (q129 + q121) q4 q130
   have q135 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 q120 _ q131 q6
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 q7 _ _ q6
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 q6)))
   have q136 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q95 _ q135
   have q137 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ q136
   let q138 := q131 + (OAI.NumberTheory.HeckeWeil.Money.scale 231584178474632390847141970017239702555602173793332700157917696272182932406272000000 q6 + OAI.NumberTheory.HeckeWeil.Money.scale 23158417847463239084714197001723970255560217379326464368453350857949025748478564635770880000
     (log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q139 := q95 + (q138 + q15)
   have q140 := OAI.NumberTheory.HeckeWeil.Money.payScale 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 1 q133 (q129 + q139) q6 q137
   have q141 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
   have q142 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q141
   have q143 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q142
   have q144 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q134 q140 q143
   have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 340282366920938463463374607431568211156000000 q11
   have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 231584178474632390847141970017239702555602173793332700157917696272182932406272000000 (log 1)) _ q145
   have q147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897628329697377988942216315724864198105144352027711903504041368907953153728688601100610000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q146
   have q148 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q48 _ q147
   have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q148
   have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ q149
   have q151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q95 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431568211156000000 q15 _ q138 q9
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340282366920938463463374607431568211156000000 q10 _ q14 q9
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431568211156000000 340282366920938463463374607431568211156000000 q9)))
   let q152 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q11
   let q153 := q152 + OAI.NumberTheory.HeckeWeil.Money.scale 231584178474632390847141970017239702555602173793332700157917696272182932406272000000 (log 1)
   let q154 := OAI.NumberTheory.HeckeWeil.Money.scale 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897628329697377988942216315724864198105144352027711903504041368907953153728688601100610000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q153
   let q155 := q99 + (q154 + q48)
   have q156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q151
   have q157 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q158 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have q159 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q157 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q158)
   have q160 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q150 q156 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q159)
   have q161 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114560000 q22
   have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (log (Nat.cast c))) _ q161
   have q163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 q20) _ q162
   have q164 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q94 _ q163
   let q165 := OAI.NumberTheory.HeckeWeil.Money.scale 680564733841876926926749214863136422312000000 q9
   let q166 := q165 + q14
   let q167 := q138 + q166
   have q168 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q167 _ q164
   have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q168
   have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 q20
   have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q22 + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (log (Nat.cast c))) _ q170
   have q172 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q94 _ q171
   have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q167 _ q172
   have q174 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q173
   let q175 := OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 q20
   have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 (log (Nat.cast c))
   have q177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q22) _ q176
   have q178 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q175 _ q177
   have q179 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q94 _ q178
   have q180 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q167 _ q179
   have q181 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q180
   have q182 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q174 q181
   have q183 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q2 q158
   have q184 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q29
   have q185 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
   have q186 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q185 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q2 q2 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)))
   have q187 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q184 q186
   have q188 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q187 (Param.r_eq u.base)
   have q189 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q183 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q188)
   have q190 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q189
   have q191 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
   have q192 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q29 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q191 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q29 q29 _ _ q184 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q29 99))
   have q193 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
   have q194 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q192 q193
   have q195 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q194 (@And.left _ _ (@ParamV.P_bounds u))
   have q196 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q190 q195
   have q197 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast c)
   have q198 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast (ell u)) (Nat.cast (ParamV.D u))
   have q199 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have q200 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q198 q199
   have q201 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co log _ _ q200
   have q202 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q197 q201
   have q203 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast c) q19
   have q204 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q202 q203
   have q205 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ _ _ _ q204 q193
   have q214 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q48 q154 q45 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ q45
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q45)))
   let q215 := OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (log (Nat.cast c))
   let q216 := q175 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q22 + q215)
   let q217 := q216 + q94
   let q218 := q217 + q167
   have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q218 _ q214
   have q220 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q46
   have q221 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q47) _ q220
   let q222 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q45
   have q223 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q222 _ q221
   have q224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ q223
   have q225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q224
   have q226 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q218 _ q225
   have q227 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q47
   have q228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 q46) _ q227
   have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q222 _ q228
   have q230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ q229
   have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q230
   have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q218 _ q231
   have q233 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q226 q232
   have q234 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 200000000 q196
   have q235 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ParamV.D u))
   have q236 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.B
   have q237 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999
   have q238 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q193 q237
   have q239 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199999999
   have q240 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q238 q239
   have q241 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q236 q240
   have q242 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q235 q241
   have q243 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q242 (ParamV.D_real u)
   have q244 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q234 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q243)
   have q245 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 q196
   have q246 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ell u))
   have q247 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
   have q248 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
   have q249 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q193 q248
   have q250 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
   have q251 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q249 q250
   have q252 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q247 q251
   have q253 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q246 q252
   have q254 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q253 (ell_eq u)
   have q255 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q245 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q254)
   have q256 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q244 q255
   have q257 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q256
   have q258 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q257
   have q259 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q219 q233 q258
   have q260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q132 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 _ q14 q165 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 _ _ q13 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 _)))
   have q261 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q217 _ q260
   let q262 := q222 + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 q46 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 q47)
   let q263 := q154 + q262
   let q264 := q99 + q263
   have q265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q264 _ q261
   have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q166 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 q120 _ q131 q6
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 q7 _ _ q6
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 q6)))
   have q267 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q217 _ q266
   have q268 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q264 _ q267
   have q269 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q265 q268
   have q270 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 q12
   have q271 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q270
   have q272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q271
   have q273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q132 _ q272
   have q274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q217 _ q273
   have q275 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q264 _ q274
   have q285 := fun (q276 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q277 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q279 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q276 :); have q280 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q277 :); have q283 := (fun (q278 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q281 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q280 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q278) :);
     have q282 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q279 q281 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q282 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q283 :)
   have q286 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q285 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q287 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q288 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q289 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q290 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q291 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q290 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q292 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q288 q291
   have q293 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q292 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q294 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q287 q293
   have q295 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q294
   have q296 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q295 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
   have q297 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q296 (Param.t_big u.base)
   have q298 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q297
   have q299 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q286 q298
   have q300 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q299
   have q301 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q269 q275 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q300)
   have q302 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q263 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 802554970503838550480770497094744189206439333280558622688750873982223487313524657452639846399999999999999929035842354133184618548926489490853506634787021120171173442013333511243998943053032382852 _ q98 q80 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 802554970503838550480770497094744189206439333280558622688750873982223487313524657452639846399999999999999929035842354133184618548926489490853506634787021120171173442013333511243998943053032382852 _ _ q35 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 115792089237316195423570985008619851277804489720335559463593481882165783885250560000 802554970503838550480770497094744189206439333280558622688750873982223487313524657452639846399999999999999929035842354133184618548926489490853506634787021120171173442013333511243998943053032382852 _)))
   let q303 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 231584178474632390847141970017239702555602173793332700157917696272182932406272000000 q12
   let q304 := q217 + (q132 + (q165 + q303))
   have q305 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q304 _ q302
   let q306 := OAI.NumberTheory.HeckeWeil.Money.scale 115792089237316195423570985008619851277804489720335559463593481882165783885250560000 1 + q35 + q80
   let q307 := q306 + q263 + q304
   have q308 := OAI.NumberTheory.HeckeWeil.Money.payScale 115792089237316195423570985008619851277801086896632321842266754289745128742392823178854399999999999999999989761339251786637515300667506779808614432951525194080388607994998342410041688508589292 6931 q307
     (q264 + q304) 1 q305
   have q309 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q306 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897613392517866375153006675067798086144329515251940803886079949983424100416885085892920000 q154 _ q262 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897613392517866375153006675067798086144329515251940803886079949983424100416885085892920000 _ _ q153 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897628329697377988942216315724864198105144352027711903504041368907953153728688601100610000 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897613392517866375153006675067798086144329515251940803886079949983424100416885085892920000 _)))
   have q310 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q304 _ q309
   let q311 := q306 + (OAI.NumberTheory.HeckeWeil.Money.scale 2315841784746323908471419700172397025556021737932646436845335085794902574847856463577087999999999999999999795241722215244364095222990792662284249473867279652707390121318891377254145573686993530000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q153 + q262) + q304
   have q312 := OAI.NumberTheory.HeckeWeil.Money.payScale 115792089237316195423570985008619851277801086896632321842266754289745128742392823178854399999999999999999989761339251786637515300667506779808614432951525194080388607994998342410041688508589292 10000 q307 q311
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q310
   have q313 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q308 q312 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
   have q314 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q301 q313
   have q315 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q259 q314
   have q318 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897613392517866375153006675067798086144329515251940803886079949983424100416885085892920000 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897628329697377988942216315724864198105144352027711903504041368907953153728688601100610000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q319 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q153 _ q318
   have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q262 _ q319
   have q321 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q306 _ q320
   have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q304 _ q321
   let q323 := OAI.NumberTheory.HeckeWeil.Money.scale 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897613392517866375153006675067798086144329515251940803886079949983424100416885085892920000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q153
   let q324 := q323 + q262
   let q325 := q306 + q324 + q304
   have q326 := OAI.NumberTheory.HeckeWeil.Money.payScale 115792089237316195423570985008619851277801086896632321842266754289745128742392823178854399999999999999999989762832969737798894221631572486419810514435202771190350404136890795315372868860110061 10000 q325 q311
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q322
   have q327 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 115792089237316195423570985008619851277804489720335559463593481882165783885250560000 802670762593075866676194068079752809057717134367455255010593140736513232442267050275818700799999999999999929035958146222421934744350060475862126486064825609891509001476926993126164726938282942852 1
   have q328 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q35 _ q327
   have q329 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q80 _ q328
   have q330 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q324 _ q329
   have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q304 _ q330
   let q332 := OAI.NumberTheory.HeckeWeil.Money.scale 802670762593075866676194068079752809057717134367455255010593140736513232442267050275818700799999999999999929036073938311659250939773631460870746337342630099611844560940520475008330510823533502852 1 + q35
   let q333 := q332 + q80 + q324
   have q334 := OAI.NumberTheory.HeckeWeil.Money.payScale 115792089237316195423570985008619851277801086896632321842266754289745128742392823178854399999999999999999989762832969737798894221631572486419810514435202771190350404136890795315372868860110061 6932 q325
     (q333 + q304) 1 q331
   have q335 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q326 q334 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q336 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q217 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431568211156000000 _ _ q132 q9
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340282366920938463463374607431568211156000000 q10 q165 q303 q9
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431568211156000000 340282366920938463463374607431568211156000000 q9)))
   have q337 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q333 _ q336
   have q338 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q332 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431568211156000000 _ q39 q69 q38
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340282366920938463463374607431568211156000000 q79 _ _ q38 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 340282366920938463463374607431568211156000000 q38)))
   have q339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q324 _ q338
   let q340 := q10 + q303
   let q341 := q132 + q340
   have q342 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q217 + q341) _ q339
   have q343 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q183 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q188)
   have q344 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q337 q342 q343
   have q345 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q324 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074315682111560000 q70 _ q332 q37
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074315682111560000 q69 _ q39 q37
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074319682117560000 3402823669209384634633746074315682111560000 q37)))
   let q346 := q216 + q66 + q341
   have q347 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q346 _ q345
   have q348 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q190 q195
   have q349 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074315682111560000 _ _ _ q30
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074315682111560000 _ q217 q341 q30 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074315682111560000 q66 q94 q216 q30 q85))) q347 q348
   have q350 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q344 q349
   have q351 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q335 q350
   have q352 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q324 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 q40 _ q332 q37
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 _ _ q39 q37
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 q37)))
   have q353 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q346 _ q352
   have q354 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q341 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 q216 _ q66 q22
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ _ q175 q22 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 _ q23 q215 q22 q161)))
   let q355 := q332 + q40
   have q356 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q355 + q324) _ q354
   have q359 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q355 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q262 q323 q46 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q222 q46
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ q46 q220)))
   let q360 := q175 + (q23 + q215)
   have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q360 + q66 + q341) _ q359
   have q362 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q360 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q53 q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q31 q28
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q28)))
   have q363 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q341 _ q362
   let q364 := q222 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q46 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 q47)
   let q365 := q355 + (q323 + q364)
   have q366 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q365 _ q363
   have q367 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q243
   have q368 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q244 q367
   have q369 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q361 q366 q368
   have q370 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q340 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 q8 q120 q131 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 _ _ q7 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 _)))
   let q371 := q360 + q54
   have q372 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q371 _ q370
   have q373 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q365 _ q372
   have q374 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q371 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 _ _ q340 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 q131 _ q8 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 q4)))
   have q375 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q365 _ q374
   let q377 : ℝ := Nat.cast u.Y
   have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q377
   have q381 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q380
   have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)
   have q383 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q377) _ q382
   have q391 := fun (q376 : q377 ≤ q3) (q378 : rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q377) =>
     have q384 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q381 q383 q376 :); have q386 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q381 q378 :); have q389 := (fun (q379 : q3 < rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) => have q385 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q383
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q379 :);
     have q387 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q385 q386 :); have q388 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q384 q387 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q388 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q389 :)
   have q392 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q377
   have q393 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
   have q394 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
   have q395 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
   have q396 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
   have q397 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
   have q398 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q396 q397
   have q399 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
   have q400 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
   have q401 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q399 q400
   have q402 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q398 q401
   have q403 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q395 q402
   have q404 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q403
   have q405 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
   have q406 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q404 q405
   have q407 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q288 q406
   have q408 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
   have q409 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q407 q408
   have q410 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q394 q409
   have q411 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q393 q410
   have q412 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q411
   have q413 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q392 q412
   have q414 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q413 (ParamV.y_small u)
   have q415 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q391 q414 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q377 _ q377 q295 q392) (@ParamV.y_big u))
   have q416 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) (@exp_pos _) q415
   have q417 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q373 q375 q416
   have q418 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q369 q417
   let q421 := OAI.NumberTheory.HeckeWeil.Money.scale 802670762593075866676194068079752809057717134367455255010593140736513232442267050275818700799999999999999929035958146222421934744350060475862126486064829012715178210861561626872239044620397502852 1 + q35 + q40
   let q422 := OAI.NumberTheory.HeckeWeil.Money.scale 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897628213905288751626020892153879189485293073791063577178890056715985520124559087300920000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q153 + q364
   let q423 := q421 + q422
   let q424 := OAI.NumberTheory.HeckeWeil.Money.scale 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 q4 + q8
   have q425 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q424 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 _ q303 q10 q12 q271)
   have q426 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q371 _ q425
   have q427 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q423 _ q426
   have q428 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q422 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 _ q332 q40 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 _ _ q35 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 802670762593075866676194068079752809057717134367455255010593140736513232442267050275818700799999999999999929035958146222421934744350060475862126486064829012715178210861561626872239044620397502852 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 _)))
   let q429 := q371 + (q424 + q340)
   have q430 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q429 _ q428
   have q431 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q427 q430
   have q432 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q355 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14821387422376473014217086081103340963558539122773292810106732561419707674001408000000 q323 _ q364 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14821387422376473014217086081103340963558539122773292810106732561419707674001408000000 _ _ q153 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897613392517866375153006675067798086144329515251940803886079949983424100416885085892920000 14821387422376473014217086081103340963558539122773292810106732561419707674001408000000 _)))
   have q433 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q429 _ q432
   let q434 := q365 + q429
   have q435 := OAI.NumberTheory.HeckeWeil.Money.payScale 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 128 q434 (q355 + q422 + q429) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q433
   have q436 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q435
   have q437 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q431 q436
   let q438 := q371 + (q424 + (q10 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q13)))
   let q439 := q12 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q440 := OAI.NumberTheory.HeckeWeil.Money.payScale 340282366920938463463374607431568211156000000 340282366920938463463374607431768211456 (q423 + q438) q434 q439 q437
   have q441 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q438 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431568211156000000 q422 _ q421 q11
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340282366920938463463374607431568211156000000 _ _ q364 q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431568211156000000 q153 _ _ q11 q146)))
   have q442 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q440 q441 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ q11 q12 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q11) 128 q299)
   have q443 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897628213905288751626020892153879189485293073791063577178890056715985520124559087300920000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q116
   have q444 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q443
   have q445 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q421 _ q444
   have q446 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q438 _ q445
   have q447 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897628213905288751626020892153879189485293073791063577178890056715985520124559087300920000 115792089237316195423570985008619851277801086896666350078958848136091466203136000000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q448 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q447
   have q449 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q448
   have q450 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q421 _ q449
   have q451 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q438 _ q450
   let q452 := q421 + (OAI.NumberTheory.HeckeWeil.Money.scale 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897628329697377988942216315724864198105144351592150473845240135674833656216025290436920000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q43 + q364)
   have q453 := OAI.NumberTheory.HeckeWeil.Money.payScale 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 1
     (q421 + (OAI.NumberTheory.HeckeWeil.Money.scale 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897628213905288751626020892153879189485293073791063577178890056715985520124559087300920000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q43 + q364) + q438) (q452 + q438) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q451
   have q454 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q424 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 _ q14 q10 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 _ _ q13 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 115792089237316195423570985008619851277801086896666350078958848136091466203136000000 _)))
   have q455 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q371 _ q454
   have q456 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q452 _ q455
   have q457 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q453 q456
   have q458 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q459 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q458 1
   have q465 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
   have q466 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q465
   have q472 := fun (q460 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q461 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q463 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q460 :); have q464 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q461 :); have q470 := (fun
     (q462 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q467 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q466 q462 :);
     have q468 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q464 q467 :); have q469 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q463 q468 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q469 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q470 :)
   have q473 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q472 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q474 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q459 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q473
   have q475 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q446 q457 q474
   have q476 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q424 + q15) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 _ q360 q54 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 q24 _ q175 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ q215 q23 _ q176)))
   have q477 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q452 _ q476
   let q478 := q175 + q24 + q54
   have q479 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q478 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 q424 _ q15 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 _ q5 q8 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 11579208923731619542357098500861985127780108689663232184226675428974512874239282317885440000 3402823669209384634633746074317682114560000 q4)))
   have q480 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q452 _ q479
   have q481 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Nat.cast c)
   have q489 := fun (q482 : 0 < q21) (q483 : 0 ≤ q19) => have q487 := (fun (q484 : @LE.le ℝ _ (Nat.cast c) 0) => have q485 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q483 q484 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q485 q482 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q487 :)
   have q497 := fun (q490 : 0 < q21) (q491 : @LE.le ℝ _ 0 (Nat.cast c)) => have q495 := (fun (q492 : q19 ≤ 0) => have q493 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q492 q491 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q493 q490 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q495 :)
   have q498 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q197
   have q508 := fun (q501 : q377 ≤ q3) (q502 : Nat.cast c ≤ q377) => have q506 := (fun (q503 : q3 < Nat.cast c) => have q504 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q3 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q3 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)) q503) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ q377 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q377 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q377 q380)) q502) :); have q505 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q377 q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q377 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q377 q380)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q3
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q3 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3))) q501) q504 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q505 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q506 :)
   have q509 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q197 q392
   have q510 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q509 hc
   have q511 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q508 q414 q510
   let q516 := OAI.NumberTheory.HeckeWeil.Money.scale 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897628329697377988942216315724864198105144352027711903504041368907953153728688601100600000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q43 + q364
   let q517 := q41 + q516
   have q518 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q517 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 _ q478 q16 q20
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 q25 _ q54 q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 _ q175 q24 q20 q170)))
   have q519 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q516 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 q36 _ q40 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 _ _ q35 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 802670762593075866676194068079752809057717134367455255010593140736513232442267050275818700799999999999999929035958146222421934744350060475862126486064825609891509001476926993126164726938282942852 3402823669209384634633746074317682114560000 _)))
   let q520 := q478 + q16
   have q521 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q520 _ q519
   have q522 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q518 q521
   have q523 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897628329697377988942216315724864198105144351592150473845240135674833656216025290436920000 435561429658801233233119497512663310663680000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q524 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q523
   have q525 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q524
   have q526 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q421 _ q525
   have q527 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q520 _ q526
   let q528 := q452 + q520
   have q529 := OAI.NumberTheory.HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 128 q528 (q421 + q516 + q520) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q527
   have q530 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q529
   have q531 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q522 q530
   let q532 := q517 + q55
   have q533 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 340282366920938463463374607431768211456 q532 q528 (q20 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q531
   have q534 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q516 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q36 _ q40 q19 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q35 _ _ q19
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q19)))
   have q535 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q55 _ q534
   have q537 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q44 q364 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q43 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1157920892373161954235709850086198512778010868966323218422667542897451287423928231788543999999999999999999897628329697377988942216315724864198105144352027711903504041368907953153728688601100600000 10000 _)))
   have q538 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q55 _ q537
   have q539 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 1 q532 (q41 + (q44 + q364) + q55) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q538
   have q540 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q364 _ q44 q45 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q222 _ _ q45
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q45)))
   have q541 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q55 _ q540
   have q542 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q539 q541
   have q543 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q18
   have q544 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q235
   have q545 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q246
   have q546 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q544 q545
   have q547 := OAI.NumberTheory.HeckeWeil.Money.DB.addNP _ _ q546 q158
   let q551 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q17
   let q552 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q18
   have q553 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q552) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q17)
   have q554 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
   have q555 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q552 _ q554
   let q556 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q17
   have q557 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q556 _ q555
   have q558 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q553 q557
   let q562 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q18
   have q563 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q551 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q562)) (q556 + (OAI.NumberTheory.HeckeWeil.Money.scale 2
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q562)) q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q551 q556 _ q17 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q17))
   have q564 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q18)
   have q565 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q551 _ q564
   have q571 := fun (q548 : q18 = q18) (q549 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < q18) => have q559 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q548 :);
     have q560 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q551 q18 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q18
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q18))) q558 q559 :); have q561 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ _ q557)
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q556 q18 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q552 _ _ q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q18))) q549 :); have q569 := (fun (q550 : q551 < q18) =>
     have q566 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q563 q565 q550 :); have q567 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q561 q566 :); have q568 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q560 q567 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q568 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q569 :)
   have q572 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q18
   have q579 := fun (q573 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < q19) (q574 : 0 < q18) => have q577 := (fun
     (q575 : q18 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q18 q19 q543 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) 1) q574 q575) q573 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q577 :)
   let q581 := q46 + q47
   let q604 := OAI.NumberTheory.HeckeWeil.Money.scale 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 q11
   let q605 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q604
   let q606 := OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q46
   let q607 := OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q45 + q606
   let q608 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q607
   let q609 := q605 + q608
   let q610 := OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q19
   let q611 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q610
   have q612 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000000 127605887595351923798765477786913079295999999999999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000 q37
   let q613 := OAI.NumberTheory.HeckeWeil.Money.scale 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 q38 + OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q614 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q613 _ q612
   have q615 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q611 _ q614
   have q616 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q609 _ q615
   let q617 := OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q47
   let q618 := q617 + OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q26
   let q619 := OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q28
   let q620 := OAI.NumberTheory.HeckeWeil.Money.scale 85070719336122211217767450623419839777079295999999999999999999999999999999999999999999999999999999999999992418837775642133025117435870243317558425801457664000 q30
   let q621 := OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000000 q4
   let q622 := q620 + q621
   let q623 := q619 + q622
   let q624 := q618 + q623
   let q625 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q6
   let q626 := q625 + OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q627 := OAI.NumberTheory.HeckeWeil.Money.scale 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 q9
   let q628 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q12
   let q629 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q628
   let q630 := q627 + q629
   let q631 := q626 + q630
   let q632 := q624 + q631
   have q633 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q632 _ q616
   let q634 := q611 + (OAI.NumberTheory.HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000000 q37 + q613) + q609
   let q635 := OAI.NumberTheory.HeckeWeil.Money.scale 85070719336122211217767450623419839777079295999999999999999999999999999999999999999999999999999999999999992418837775642133025117435870243317558425801457664000 q37 + q613
   let q636 := q611 + q635 + q609 + q632
   have q637 := OAI.NumberTheory.HeckeWeil.Money.payScale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 300 (q634 + q632) q636 q37 q633
   have q638 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q631 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q618 _ q623 q26
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q617 q26
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q26)))
   have q639 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q634 _ q638
   have q641 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q609 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000000 _ _ q611 q37
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000000 _ _ q613 q37
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000000 q37)))
   let q642 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q26
   let q643 := q617 + q642
   let q644 := q643 + q623 + q631
   have q645 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q644 _ q641
   let q646 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q37
   let q647 := q646 + q613
   let q648 := q611 + q647 + q609
   have q649 := OAI.NumberTheory.HeckeWeil.Money.payScale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 200000000 (q648 + q644)
     (q634 + q644) q37 q645
   have q650 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q631 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q623 _ q643 q28
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q619 _ q622 q28
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q28)))
   have q651 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q648 _ q650
   have q654 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q611 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 _ q613 q646 q38
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 q79 _ _ q38
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 q38)))
   have q655 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q609 _ q654
   let q656 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q28
   let q657 := q643 + (q656 + q622) + q631
   have q658 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q657 _ q655
   let q659 := q646 + (q79 + OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q660 := q611 + q659 + q609
   have q661 := OAI.NumberTheory.HeckeWeil.Money.payScale 85070719336122211217767450623419839777079295999999999999999999999999999999999999999999999999999999999999992418837775642133025117435870243317558425801457664000 100 (q660 + q657)
     (q648 + q657) q38 q658
   have q662 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q643 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 85070719336122211217767450623419839777079295999999999999999999999999999999999999999999999999999999999999992418837775642133025117435870243317558425801457664000 q622 _ q656 q30
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 85070719336122211217767450623419839777079295999999999999999999999999999999999999999999999999999999999999992418837775642133025117435870243317558425801457664000 q620 _ q621 q30
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 85070719336122211217767450623419839777079295999999999999999999999999999999999999999999999999999999999999992418837775642133025117435870243317558425801457664000 85070719336122211217767450623419839777079295999999999999999999999999999999999999999999999999999999999999992418837775642133025117435870243317558425801457664000 q30)))
   have q663 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q631 _ q662
   have q664 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q660 _ q663
   have q666 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q609 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q611 q659 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q610 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let q667 := OAI.NumberTheory.HeckeWeil.Money.scale 170141438672244422435534901246839679554158591999999999999999999999999999999999999999999999999999999999999984837675551284266050234871740486635116851602915328000 q30
   let q668 := q643 + (q656 + (q667 + q621))
   let q669 := q668 + q631
   have q670 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q669 _ q666
   let q671 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q610
   let q672 := q671 + q659
   let q673 := q672 + q609
   let q674 := q673 + q669
   have q675 := OAI.NumberTheory.HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q674 (q660 + q669) 1 q670
   have q676 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800000000 58970934187398635718202819467925431045324800000000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q677 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ q676
   have q678 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q646 _ q677
   have q679 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q671 _ q678
   have q680 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q609 _ q679
   have q681 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q669 _ q680
   have q682 := OAI.NumberTheory.HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800000000 1 q674 (q671 + (q646 + (q79 + OAI.NumberTheory.HeckeWeil.Money.scale 117941868374797271436405638935850862090649600000000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q609 + q669)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q681
   have q684 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q668 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800000000 q626 _ q630 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000000 _ _ q625 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800000000 58970934187398635718202819467925431045324800000000 _)))
   have q685 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q673 _ q684
   have q690 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q672 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q608 _ q605 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q607 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   let q691 := q625 + OAI.NumberTheory.HeckeWeil.Money.scale 117941868374797271436405638935850862090649600000000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q692 := q691 + q630
   let q693 := q668 + q692
   have q694 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q693 _ q690
   have q696 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q643 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000000 _ _ q656 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000000 q131 q621 q667 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 58970934187398635718202819467925431045324800000000 q4)))
   have q697 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q692 _ q696
   let q698 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q607
   let q699 := q672 + (q605 + q698)
   have q700 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q699 _ q697
   let q701 := q656 + (q667 + q131)
   let q702 := q643 + q701
   let q703 := q699 + (q702 + q692)
   have q704 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 100000000 q703 (q699 + q693) q4 q700
   have q705 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q702 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q691 _ q630 q6
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q625 _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q6)))
   have q706 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q699 _ q705
   let q707 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q6 + OAI.NumberTheory.HeckeWeil.Money.scale 117941868374797271436405638935850862090649600000000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q708 := q702 + (q707 + q630)
   have q709 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q703 (q699 + q708) q6 q706
   have q712 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q672 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 _ q605 q698 q11
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 q152 q604 _ q11
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 q11)))
   have q713 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q708 _ q712
   have q714 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q702 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 q630 _ q707 q9
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 q627 _ q629 q9
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 q9)))
   let q715 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q152
   let q716 := q672 + (q715 + q698)
   have q717 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q716 _ q714
   have q719 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q46
   have q720 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q45) _ q719
   have q721 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _ q720
   have q722 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q715 _ q721
   have q723 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q672 _ q722
   let q724 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q47 + q642
   let q725 := q724 + q701
   let q726 := q707 + (OAI.NumberTheory.HeckeWeil.Money.scale 17014143867224442243553490124683967955415859199999999999999999999999999999999999999999999999999999999999998483767555128426605023487174048663511685160291532800000 q9 + q629)
   let q727 := q725 + q726
   have q728 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q727 _ q723
   have q729 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q47
   have q730 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q642 _ q729
   have q731 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q701 _ q730
   have q732 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q726 _ q731
   have q733 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q716 _ q732
   have q734 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q728 q733
   have q735 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q45
   let q736 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q46
   have q737 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q736 _ q735
   have q738 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _ q737
   have q739 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q715 _ q738
   have q740 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q672 _ q739
   have q741 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q727 _ q740
   have q743 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q744 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q628 _ q743
   have q745 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 17014143867224442243553490124683967955415859199999999999999999999999999999999999999999999999999999999999998483767555128426605023487174048663511685160291532800000 q9) _ q744
   have q746 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q691 _ q745
   have q747 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q725 _ q746
   let q748 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q45
   let q749 := q715 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + (q748 + q736))
   let q750 := q672 + q749
   have q751 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q750 _ q747
   have q752 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q6
   have q753 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 117941868374797271436405638935850862090649600000000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q752
   have q754 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 17014143867224442243553490124683967955415859199999999999999999999999999999999999999999999999999999999999998483767555128426605023487174048663511685160291532800000 q9 + q629) _ q753
   have q755 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q725 _ q754
   have q756 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q750 _ q755
   have q757 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q751 q756
   have q758 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q12
   have q759 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q758
   have q760 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 17014143867224442243553490124683967955415859199999999999999999999999999999999999999999999999999999999999998483767555128426605023487174048663511685160291532800000 q9) _ q759
   have q761 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q691 _ q760
   have q762 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q725 _ q761
   have q763 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q750 _ q762
   have q769 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 q9
   have q770 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q12) _ q769
   have q771 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q691 _ q770
   have q772 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q725 _ q771
   have q773 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q750 _ q772
   have q774 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q671 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 _ q613 q646 q38
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 q79 _ _ q38
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766400000 q38)))
   have q775 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q749 _ q774
   let q776 := q627 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q12)
   let q777 := q691 + q776
   have q778 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q725 + q777) _ q775
   have q780 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q724 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 85070719336122211217767450623419839777079295999999999999999999999999999999999999999999999999999999999999992418837775642133025117435870243317558425801457664000 _ _ q656 q30
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 85070719336122211217767450623419839777079295999999999999999999999999999999999999999999999999999999999999992418837775642133025117435870243317558425801457664000 q620 q667 q131 q30
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 85070719336122211217767450623419839777079295999999999999999999999999999999999999999999999999999999999999992418837775642133025117435870243317558425801457664000 85070719336122211217767450623419839777079295999999999999999999999999999999999999999999999999999999999999992418837775642133025117435870243317558425801457664000 q30)))
   have q781 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q777 _ q780
   have q782 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q671 + q647 + q749) _ q781
   have q783 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q671 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 85070719336122211217767450623419839777079295999999999999999999999999999999999999999999999999999999999999992418837775642133025117435870243317558425801457664000 q646 _ q613 q37
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 85070719336122211217767450623419839777079295999999999999999999999999999999999999999999999999999999999999992418837775642133025117435870243317558425801457664000 q37))
   have q784 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q749 _ q783
   let q785 := q620 + q131
   have q786 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q724 + (q656 + q785) + q777) _ q784
   have q789 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q26
   have q790 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q47) _ q789
   have q791 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q656 + q785) _ q790
   have q792 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q777 _ q791
   let q793 := q671 + q635
   let q794 := q793 + q749
   have q795 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q794 _ q792
   have q796 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q26) _ q729
   have q797 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q656 + q785) _ q796
   have q798 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q777 _ q797
   have q799 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q794 _ q798
   have q801 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q777 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q618 q28
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q619 q656 q785 q28
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q28)))
   have q802 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q794 _ q801
   have q803 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q748 _ q719
   have q804 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _ q803
   have q805 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q715 _ q804
   have q806 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q793 _ q805
   let q807 := q618 + (q619 + q785)
   let q808 := q807 + q777
   have q809 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q808 _ q806
   let q811 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + (q748 + q606)
   have q812 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766398267 q11
   have q813 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q812
   have q814 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q811 _ q813
   have q815 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q793 _ q814
   have q816 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q808 _ q815
   have q821 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q807 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800000000 q626 q691 q776 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000000 _ _ q625 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800000000 58970934187398635718202819467925431045324800000000 _)))
   let q822 := OAI.NumberTheory.HeckeWeil.Money.scale 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766398267 q11
   let q823 := q793 + (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q822 + q811)
   have q824 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q823 _ q821
   have q825 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 58970934187398635718202819467925431045324800000000 q4
   have q826 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q620 _ q825
   have q827 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q619 _ q826
   have q828 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q618 _ q827
   let q829 := q626 + q776
   have q830 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q829 _ q828
   have q831 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q823 _ q830
   let q833 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q610 + q635
   let q834 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000076333501677172599877958045437523972266655744 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q822 + q811
   let q835 := q833 + q834
   have q836 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q835 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q829 q624 q12
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q776 q626 q12 (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q627 q12 q759)))
   have q837 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q834 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q671 q635 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q610 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 _)))
   let q838 := q624 + q829
   have q839 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q838 _ q837
   have q840 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q836 q839
   have q841 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 75482795759870253719299608918944551738015744
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q842 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q822 _ q841
   have q843 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q811 _ q842
   have q844 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q793 _ q843
   have q845 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q838 _ q844
   let q846 := q823 + q838
   have q847 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q846 (q793 + q834 + q838) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q845
   have q848 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q847
   have q849 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q840 q848
   let q850 := q624 + (q626 + (q627 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q628)))
   have q851 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q835 + q850) q846 q439 q849
   have q852 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766398267 1733 q11
   have q853 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000076333501677172599877958045437523972266655744 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q852
   have q854 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q811 _ q853
   have q855 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q833 _ q854
   have q856 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q850 _ q855
   let q858 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000076333501677172599877958045437523972266655744 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q604 + q811
   have q859 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q19
   have q860 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q859
   have q861 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q635 _ q860
   have q862 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q858 _ q861
   have q863 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q850 _ q862
   let q864 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q19
   let q865 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q864 + q635
   have q866 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000076333501677172599877958045437523972266655744 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q867 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q604 _ q866
   have q868 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q811 _ q867
   have q869 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q865 _ q868
   have q870 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q850 _ q869
   have q871 := OAI.NumberTheory.HeckeWeil.Money.payScale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 1 (q865 + q858 + q850)
     (q865 + (OAI.NumberTheory.HeckeWeil.Money.scale 1276058875953519237987654777869130792960000000000000000000000000000000000000000000000000000000000000000000038427747414014659740455431042662152351514624 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q604 + q811) + q850) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q870
   have q872 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1276058875953519237987654777869130792960000000000000000000000000000000000000000000000000000000000000000000038427747414014659740455431042662152351514624 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q873 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q604 _ q872
   have q874 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q811 _ q873
   have q875 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q865 _ q874
   have q876 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q850 _ q875
   have q877 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q871 q876
   let q881 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000000000000000000000000000000000000000000000000000000000000000000000521993150856719602952816647800332436373504 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q604
   have q882 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q748 q606 q45 q735)
   have q883 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q881 _ q882
   have q884 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q865 _ q883
   have q885 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q850 _ q884
   have q887 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
   have q888 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q607 _ q887
   have q889 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q881 _ q888
   have q890 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q833 _ q889
   have q891 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q850 _ q890
   have q892 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q833 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 q881 _ q608 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 _ _ q604 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000000000000000000000000000000000000000000000000000000000000000000000521993150856719602952816647800332436373504 1179418683747972714364056389358508620906496 _)))
   have q893 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q850 _ q892
   let q894 := q833 + (OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000000000000000000000000000000000000000000000000000000000000000000001701411834604692317316873037158841057280000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q604 + q608)
   have q895 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q833 + (q881 + q608) + q850) (q894 + q850) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q893
   have q896 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q894 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q631 q624 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q630 q626 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q629 q627 _ q744)))
   have q897 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q895 q896
   have q898 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q458 2
   have q902 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q833 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 q605 _ q608 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 _ _ q604 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 _)))
   have q903 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q632 _ q902
   let q904 := q833 + q609 + q632
   have q905 := OAI.NumberTheory.HeckeWeil.Money.payScale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q904 (q894 + q632) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q903
   have q906 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q609 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ q611 q635 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q610 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _)))
   have q907 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q632 _ q906
   have q908 := OAI.NumberTheory.HeckeWeil.Money.payScale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q904 q636 1 q907
   have q917 := fun (q580 : q26 = OAI.NumberTheory.HeckeWeil.Money.scale 300 q37 → q28 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q37 → q30 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q38 → q9 = q11 → q45 = q581 → OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → q9 ≤ q38 → q30 ≤ q37 → q26 ≤ q47 → q28 ≤ q46 → 0 < q11 → q19 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) → q45 < q19 → 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q582 : q45 < q19)
     (q583 : OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q439 ≤ q11) (q584 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q4) (q585 : q12 = log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q6) (q586 : 0 < q11) (q587 : q45 = q581) (q588 : q28 ≤ q46) (q589 : q26 ≤ q47) (q590 : q30 ≤ q37) (q591 : q9 ≤ q38) (q592 : q9 = q11)
     (q593 : OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q4 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q6) (q594 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q595 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q596 : log 1 = 0) (q597 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q598 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q599 : q30 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q38) (q600 : q28 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q37) (q601 : q26 = OAI.NumberTheory.HeckeWeil.Money.scale 300 q37) (q602 : @LT.lt ℝ _ 0 1) =>
     have q640 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q637 q639 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q601) :); have q652 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q649 q651
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q600) :); have q653 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q640 q652 :); have q665 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q661 q664
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q599) :); have q683 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q675 q682 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q598) :);
     have q686 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q681 q685 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q597) :); have q687 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q683 q686 :);
     have q688 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q665 q687 :); have q689 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q653 q688 :); have q695 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q694 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q596) :); have q710 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q704 q709
     (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q593) :); have q711 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q695 q710 :); have q718 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q713 q717
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q592) :); have q742 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q734 q741 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q587) :);
     have q764 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q757 q763 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q12 _ q585) :); have q765 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q742 q764 :);
     have q766 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q718 q765 :); have q767 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q711 q766 :); have q768 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q689 q767 :);
     have q779 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q773 q778 q591 :); have q787 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q782 q786 q590 :);
     have q788 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q779 q787 :); have q800 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q795 q799 q589 :);
     have q810 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q802 q809 q588 :); have q817 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 8507071933612221121776745062341983977707929599999999999999999999999999999999999999999999999999999999999999241883777564213302511743587024331755842580145766398267 _) q816 q586 :);
     have q818 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q810 q817 :); have q819 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q800 q818 :); have q820 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q788 q819 :);
     have q832 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q824 q831 q584 :); have q857 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q851 q856 q583 :);
     have q886 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q885
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q850 q19
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q865 q833 _ q19 q861)) q582 :);
     have q909 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q905 q908 q594 :); have q915 := (fun (q603 : q19 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q878 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q863 q877 q603 :); have q879 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q857 q878 :);
     have q880 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q832 q879 :); have q899 := (q580 q601 q600 q599 q592 q587 q595 q591 q590 q589 q588 q586 q603 q582 :); have q900 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q898 q602 q899 :);
     have q901 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q891 q897 q900 :); have q910 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q901 q909 :); have q911 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q886 q910 :);
     have q912 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q880 q911 :); have q913 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q820 q912 :); have q914 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q768 q913 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q914 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q915 :)
   let q932 := OAI.NumberTheory.HeckeWeil.Money.scale 177240265860000 q38
   let q933 := OAI.NumberTheory.HeckeWeil.Money.scale 177240265860000 q11
   let q934 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q933
   let q935 := q932 + q934
   have q936 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1772400000000 2658600 q37
   let q937 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q19
   have q938 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q937 _ q936
   have q939 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q938
   have q940 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q935 _ q939
   let q941 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q46 + OAI.NumberTheory.HeckeWeil.Money.scale 8862 q47
   let q942 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q45 + q941
   let q943 := OAI.NumberTheory.HeckeWeil.Money.scale 177240265860000 q9
   let q944 := OAI.NumberTheory.HeckeWeil.Money.scale 1772402658600 q30 + q943
   let q945 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q26 + OAI.NumberTheory.HeckeWeil.Money.scale 8862 q28 + q944
   let q946 := q942 + q945
   have q947 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q946 _ q940
   let q948 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + (q937 + OAI.NumberTheory.HeckeWeil.Money.scale 1772400000000 q37) + q935
   let q949 := q937 + OAI.NumberTheory.HeckeWeil.Money.scale 1772402658600 q37
   have q950 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 300 (q948 + q946) (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q949 + q935 + q946) q37 q947
   have q951 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q26
   have q952 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8862 q28) _ q951
   have q953 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q944 _ q952
   have q954 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q942 _ q953
   have q955 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q948 _ q954
   have q957 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1772400000000 q37
   have q958 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q937 _ q957
   have q959 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q958
   have q960 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q935 _ q959
   let q961 := q942 + (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q26 + OAI.NumberTheory.HeckeWeil.Money.scale 8862 q28 + q944)
   have q962 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q961 _ q960
   let q963 := q937 + q646
   let q964 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q963
   let q965 := q964 + q935
   have q966 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 200000000 (q965 + q961) (q948 + q961) q37 q962
   have q967 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q28
   have q968 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q26) _ q967
   have q969 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q944 _ q968
   have q970 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q942 _ q969
   have q971 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q965 _ q970
   let q973 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q26 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q28
   let q974 := q973 + q944
   let q975 := q942 + q974
   have q976 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q975 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177240265860000 _ q935 q964 q38 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177240265860000 q79 q932 q934 q38
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177240265860000 q38)))
   let q977 := q964 + (q79 + q934)
   have q978 := OAI.NumberTheory.HeckeWeil.Money.payScale 1772402658600 100 (q977 + q975) (q965 + q975) q38 q976
   have q979 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q942 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1772402658600 q944 _ q973 q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1772402658600 _ _ q943 q30
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1772402658600 1772402658600 q30)))
   have q980 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q977 _ q979
   have q984 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q964 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177240265860000 _ q934 q79 q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177240265860000 q152 q933 _ q11
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177240265860000 q11)))
   let q985 := OAI.NumberTheory.HeckeWeil.Money.scale 3544805317200 q30
   let q986 := q973 + (q985 + q943)
   have q987 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q942 + q986) _ q984
   have q988 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q942 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177240265860000 _ _ q973 q9 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177240265860000 q943 _ q985 q9
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 177240265860000 177240265860000 q9)))
   let q989 := q79 + (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q152)
   let q990 := q964 + q989
   have q991 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q990 _ q988
   let q993 := q973 + (q985 + OAI.NumberTheory.HeckeWeil.Money.scale 354480531720000 q9)
   have q994 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q46
   have q995 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q47) _ q994
   have q996 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8862 q45) _ q995
   have q997 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q993 _ q996
   have q998 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q990 _ q997
   have q999 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q47
   have q1000 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8862 q46) _ q999
   have q1001 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8862 q45) _ q1000
   have q1002 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q993 _ q1001
   have q1003 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q990 _ q1002
   have q1004 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q998 q1003
   have q1005 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q45
   have q1006 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q736 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q47) _ q1005
   have q1007 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q993 _ q1006
   have q1008 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q990 _ q1007
   let q1011 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q45
   let q1012 := q1011 + (q736 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q47)
   let q1013 := q1012 + q993
   have q1014 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1013 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q964 q989 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q963 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
   let q1015 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q963
   let q1016 := q1015 + q989 + q1013
   have q1017 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q1016 (q990 + q1013) 1 q1014
   have q1018 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1019 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q152 _ q1018
   have q1020 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ q1019
   have q1021 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1015 _ q1020
   have q1022 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1013 _ q1021
   let q1023 := OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q152
   let q1024 := q1015 + (q79 + q1023)
   have q1025 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q1016 (q1024 + q1013) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1022
   have q1027 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1012 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177240265860000 _ _ q973 q9 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177240265860000 q943 _ q985 q9
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 177240265860000 177240265860000 q9)))
   have q1028 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1024 _ q1027
   have q1029 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1012 + q986) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177240265860000 _ _ q1015 q38 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177240265860000 q79 q932 q1023 q38
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177240265860000 q38)))
   have q1034 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1012 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1772402658600 q944 _ q973 q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1772402658600 _ q985 q943 q30
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1772402658600 1772402658600 q30)))
   let q1035 := q932 + q1023
   have q1036 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1015 + q1035) _ q1034
   have q1037 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1772402658600 q37
   have q1038 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q937 _ q1037
   have q1039 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q1038
   have q1040 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1035 _ q1039
   have q1041 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1012 + q974) _ q1040
   let q1043 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q949
   let q1044 := q1043 + q1035
   have q1045 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1044 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ q974 q1012 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ q973 q944 q26
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ _ _ q26 q951)))
   have q1046 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8862 q26 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q28 + q944) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ _ q1011 q47
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ _ q736 q47 q999))
   have q1047 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1044 _ q1046
   have q1049 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8862 q26) _ q967
   have q1050 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q944 _ q1049
   have q1051 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1011 + (q736 + OAI.NumberTheory.HeckeWeil.Money.scale 8862 q47)) _ q1050
   have q1052 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1044 _ q1051
   have q1053 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1044 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ _ q945 q46 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ q941 q1011 q46
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q736 _ _ q46 q994)))
   have q1057 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1043 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177240265860000 q1023 _ q932 q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177240265860000 q152 q933 _ q11
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177240265860000 q11)))
   let q1058 := q1011 + q941 + q945
   have q1059 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1058 _ q1057
   let q1061 := q932 + (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q933)
   have q1062 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q19
   have q1063 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1772402658600 q37) _ q1062
   have q1064 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q1063
   have q1065 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1061 _ q1064
   have q1066 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1058 _ q1065
   let q1067 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (q864 + OAI.NumberTheory.HeckeWeil.Money.scale 1772402658600 q37)
   have q1068 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 37724 8862 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1069 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q933 _ q1068
   have q1070 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q932 _ q1069
   have q1071 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1067 _ q1070
   have q1072 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1058 _ q1071
   have q1073 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 1 (q1067 + q1061 + q1058) (q1067 + (q932 + (OAI.NumberTheory.HeckeWeil.Money.scale 46586 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q933)) + q1058) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1072
   have q1074 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 46586 8862 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1075 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q933 _ q1074
   have q1076 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q932 _ q1075
   have q1077 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1067 _ q1076
   have q1078 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1058 _ q1077
   have q1079 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1073 q1078
   let q1082 := q932 + (OAI.NumberTheory.HeckeWeil.Money.scale 55448 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q933)
   have q1083 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1067 + q1082) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q942 _ q945 q45 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ q1011 q941 q45 q1005))
   have q1084 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1082 _ q1064
   have q1085 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q946 _ q1084
   have q1087 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1043 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27724 q934 _ q932 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ q933 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 27724 _)))
   have q1088 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q946 _ q1087
   have q1089 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (q1043 + q935 + q946) (q1043 + q1082 + q946) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1088
   have q1090 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q946 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q1043 _ q935 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q949 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
   have q1098 := fun (q918 : q26 = OAI.NumberTheory.HeckeWeil.Money.scale 300 q37) (q919 : q28 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q37) (q920 : q30 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q38) (q921 : q9 = q11)
     (q922 : q45 = q581) (q923 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q924 : q9 ≤ q38) (q925 : q30 ≤ q37) (q926 : q26 ≤ q47)
     (q927 : q28 ≤ q46) (q928 : 0 < q11) (q929 : q19 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (q930 : q45 < q19) =>
     have q956 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q950 q955 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q918) :); have q972 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q966 q971
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q919) :); have q981 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q978 q980 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q920) :);
     have q982 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q972 q981 :); have q983 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q956 q982 :); have q992 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q987 q991
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q921) :); have q1009 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1004 q1008 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q922) :);
     have q1010 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q992 q1009 :); have q1026 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1017 q1025 q923 :);
     have q1030 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1028 q1029 q924 :); have q1031 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1026 q1030 :);
     have q1032 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1010 q1031 :); have q1033 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q983 q1032 :);
     have q1042 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1036 q1041 q925 :); have q1048 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1045 q1047 q926 :);
     have q1054 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1052 q1053 q927 :); have q1055 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1048 q1054 :);
     have q1056 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1042 q1055 :); have q1060 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 177240265860000 _) q1059 q928 :);
     have q1080 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1066 q1079 q929 :); have q1081 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1060 q1080 :);
     have q1086 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1083 q1085 q930 :); have q1096 := (fun (q931 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have q1091 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1089 q1090 q931 :); have q1092 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1086 q1091 :);
     have q1093 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1081 q1092 :); have q1094 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1056 q1093 :); have q1095 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1033 q1094 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q1095 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1096 :)
   have q1099 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1098
   have q1100 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q17
   let q1105 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q17
   let q1106 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q1105
   let q1107 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q562
   let q1108 := q1106 + q1107
   have q1109 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 q1108 (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + q1105 + q1107) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 _)))
   have q1110 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q1108 (q1106 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q562)) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1107 _ q1106 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q562 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
   have q1113 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q1106 q1107 q17 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q1105 _ q17
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q17))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1107 _ q1106 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q562 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
   have q1123 := fun (q1101 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 1) (q1102 : q18 = q18) (q1103 : @LT.lt ℝ _ 0 1) =>
     have q1111 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1101 :); have q1112 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1109 q1110 q1111 :); have q1114 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1102 :);
     have q1115 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1113 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1107 _ _ q18 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q562 _ _ q18
     (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q18))) q1114 :); have q1116 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1112 q1115 :); have q1118 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.payZero 2 q1108) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q1106 _ q1107 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q1105 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 _))) q1103 :);
     have q1121 := (fun (q1104 : q18 ≤ q17) => have q1117 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1107 _ _ q18 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q562 _ _ q18
     (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q18))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q1106 q1107 q17 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q1105 _ q17
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q17))) q1104 :); have q1119 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1117 q1118 :); have q1120 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1116 q1119 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q1120 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1121 :)
   have q1124 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1123 (OAI.NumberTheory.HeckeWeil.Money.DB.qVal 1 0) q572 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
   have q1125 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q1100 _ _ _ q543 q256 q1124
   have q1126 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q234 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q243)
   have q1127 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q245 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q254)
   have q1128 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q1129 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q917 q1099 q1125 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ q11 q12
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q11) 128 q299) q416 q300 q299 q257 q1126 q1127 q348 q343 q159 q142 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one
     (@log_exp _) q1128 q89 q73 q59 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
   have q1130 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q579 q1129 q547
   have q1131 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q571 q572 q1130
   have q1132 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q543 _ q551 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q17 q45 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q17) 1) q547 q1131
   have q1133 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q535 q542 q1132
   have q1134 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q48 _ q44 q47 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ q47
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ q47 q227)))
   have q1135 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q55 _ q1134
   have q1136 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q254
   have q1137 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q255 q1136
   have q1138 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1135 q51 q1137
   have q1139 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1133 q1138
   have q1144 := fun (q1 : ¬Nat.cast c * log (Nat.cast (ell u) * Nat.cast (ParamV.D u) + Nat.cast 2) < ParamV.P u) => have q206 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q205 q1 :);
     have q207 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q206 :); have q208 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q196 q207 :); have q209 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q208 :);
     have q210 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q209 :); have q211 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q169 q182 q210 :); have q212 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q160 q211 :);
     have q213 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q144 q212 :); have q316 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q213 q315 :); have q317 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q127 q316 :);
     have q357 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q196 q207 :); have q358 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q353 q356 q357 :); have q419 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q358 q418 :);
     have q420 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q351 q419 :); have q499 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q497 q208 q498 :); have q500 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q489 q208
     (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q499) :); have q512 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q481 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q500 q511 :);
     have q513 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q477 q480 q512 :); have q514 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q475 q513 :); have q515 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q442 q514 :);
     have q536 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q533 q535 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ q19 q20 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q19) 128 q499) :);
     have q1140 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q536 q1139 :); have q1141 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q515 q1140 :); have q1142 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q420 q1141 :);
     have q1143 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q317 q1142 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1143 :)
   exact Classical.byContradiction q1144)

lemma p_larger (hp : u.P ≤ log p.val) {c : ℕ} (hc : c ≤ u.Y) :
    (ell u + 2)^c < p.val := by
  refine lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.le_mul_of_pos_right _ u.D_pos) _) _) ?_
  by_contra! hn
  exact (log_size u hc).not_ge (hp.trans
    (log_le_log (Nat.cast_pos.mpr p.prop.pos) (Nat.cast_le.mpr hn)))

lemma Input.for_span (h : Input S u p M T) {c : ℕ} (hc : c ≤ u.Y) :
    T.Hard (((ell u : ℝ) * u.D + 2)^c) := by
  intro x s hs
  refine le_trans ?_ (h.hard x s hs)
  have lo := log_size u hc
  push_cast at lo
  rw [← log_le_iff_le_exp (by positivity)]
  exact lo.le.trans (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (ParamV.P u))
                         let q3 : ℝ := Nat.cast (Param.r u.base)
                         let q4 := log q3
                         let q5 : ℝ := Nat.cast u.base.t
                         let q6 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q5)
                         let q7 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + q6
                         let q8 := q2 + q7
                         let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
                         let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (log (q3 ^ 100)) + q9
                         let q11 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (ParamV.P u ^ 101)) + q10
                         have q12 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 101 (q8 + q11) (OAI.NumberTheory.HeckeWeil.Money.scale 101 (log (ParamV.P u)) + q7 + q11) (log (ParamV.P u))
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 101 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 101 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 101 _)))
                         have q13 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 101
                         have q14 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q12 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q11 _ q8 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q10 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q13)
                         let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (ParamV.P u ^ 101)) + q10
                         have q16 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q7 q2 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q6 q4
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q4)))
                         let q17 := q2 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q4 + q6)
                         have q18 := OAI.NumberTheory.HeckeWeil.Money.payScale 100 100 (q17 + q15) (q8 + q15) q4 q16
                         have q19 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 (log (q3 ^ 100) :)
                         have q20 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q9 _ q19
                         have q21 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (ParamV.P u ^ 101)) :) _ q20
                         have q22 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q17 _ q21
                         have q23 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q3 100
                         have q24 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q18 q22 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q23)
                         let q25 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (ParamV.P u ^ 101)) + (OAI.NumberTheory.HeckeWeil.Money.scale 200 (log (q3 ^ 100)) + q9)
                         have q26 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q5)
                         have q27 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q4) _ q26
                         have q28 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q2 _ q27
                         have q29 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q28
                         let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q5)
                         have q31 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q5) :)
                         have q32 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 (log (q3 ^ 100)) :) _ q31
                         have q33 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (ParamV.P u ^ 101)) :) _ q32
                         have q34 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q2 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q4 + q30)) _ q33
                         have q35 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ q5 _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q5 _) (@OAI.NumberTheory.HeckeWeil.Money.relax _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                         have q36 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q29 q34 q35
                         have q37 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q24 q36
                         have q38 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q14 q37
                         have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q2 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q30 q4
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q4)))
                         have q40 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                         have q41 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q5 q40
                         have q42 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                         have q43 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q42 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q5 q5 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)))
                         have q44 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q43
                         have q45 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q44 (Param.r_eq u.base)
                         have q46 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q41 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q45)
                         have q47 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q34 q39 q46
                         have q48 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q41 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q45)
                         have q49 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q48
                         have q50 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                         have q51 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q50 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q3 99))
                         have q52 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                         have q53 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q51 q52
                         have q54 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q53 (@And.left _ _ (@ParamV.P_bounds u))
                         have q55 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q49 q54
                         have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q2 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + q30)) _ q21
                         have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 (log (ParamV.P u))
                         have q58 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + q30) _ q57
                         have q59 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q58
                         have q60 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q56 q59 q55
                         have q61 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q47 q60
                         have q62 := OAI.NumberTheory.HeckeWeil.Money.DB.oddSame (ParamV.P u) 50
                         have q63 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q3 50) q54
                         have q64 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q62 q63
                         have q65 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 101
                         have q66 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 100
                         have q67 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q52 q66
                         have q68 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 100
                         have q69 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q67 q68
                         have q70 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q65 q69
                         have q71 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q52 q70
                         have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log (ParamV.P u ^ 101) :)
                         have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q10 _ q77
                         have q79 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 (log (ParamV.P u)) + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + q30)) _ q78
                         have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 1 (log (ParamV.P u))
                         have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + q30) _ q80
                         have q82 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q81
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
                         have q104 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q103 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
                         have q105 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q104 (Param.t_big u.base)
                         have q106 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q105
                         have q107 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q94 q106
                         have q108 := OAI.NumberTheory.HeckeWeil.Money.payZero 10000 (OAI.NumberTheory.HeckeWeil.Money.scale 101 (log (ParamV.P u)) + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + q30) + q11)
                         have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4) _ q26
                         have q110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 101 (log (ParamV.P u))) _ q109
                         have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q110
                         have q112 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q108 q111 q107
                         have q116 := fun (q1 : (¬ParamV.P u ≤ ParamV.P u ^ 101 :)) => have q72 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q71 q1 :); have q73 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q72 :);
                           have q74 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q64 q73 :); have q75 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q62 q74 :);
                           have q76 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q75 q73 :); have q83 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q79 q82 q76 :);
                           have q113 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q83 q112 :); have q114 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q61 q113 :);
                           have q115 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q38 q114 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q115 :)
                         exact Classical.byContradiction q116))

lemma cost_bound (hp : log p.val ≤ 2 * u.P) :
    log p.val * ((ordSw u : ℝ) / ell u) ^ (u.dim + 1) ≤ 2 := by
  grw [hp]
  rw [mul_assoc, cost_identity, mul_one]

end SAV.Approx
