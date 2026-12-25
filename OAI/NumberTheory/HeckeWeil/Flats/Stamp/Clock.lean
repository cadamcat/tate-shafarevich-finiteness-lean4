-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Fuel
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Emit

/-!
# Gate count for signs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

namespace Engine

variable (E : Engine)


lemma info_wire (i) : Gates (E.info i) (E.Y ^ 4) :=
  E.oracle _ (by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := len E i
                  have q4 := @width_pi _ _ _ (@Finite.of_fintype (Fin q2) (Fin.fintype q2)) (fun (q3 : Fin q2) => instFinitePinBool)
                  let q5 := Oom.L (width (Fin q2 → Bool))
                  have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                  have q7 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.L (Job.base E.toJob)) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q8 := @Finite.of_fintype (Fin q2) (Fin.fintype q2)
                  let q9 := Oom.L (tally fun (i : Fin q2) => width Bool)
                  have q10 := Oom.fuse_left _ _ _ _ _ _ q7 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 q5 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                  have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (Job.base E.toJob)) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q17 := @Eq.refl ℕ (@Finset.sum (Fin q2) ℕ _ (@Finset.univ (Fin q2) (Fintype.ofFinite (Fin q2))) (fun i => width Bool))
                  have q18 := Oom.eq_le (tally fun (i : Fin q2) => width Bool) _ q17
                  let q20 := Oom.L (Nat.card (Fin q2) * peak fun (i : Fin q2) => width Bool)
                  let q21 := Oom.L (peak fun (i : Fin q2) => width Bool)
                  let q22 := Oom.L (Nat.card (Fin q2))
                  have q25 := fun (q19 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.ofNat 1) q22 Oom.dotZ))))) (q23 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                    (Oom.dot (Int.negSucc 0) q20 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q20 _ _ _ (@Oom.Order.step _ _ q22 q21 _ _ rfl) rfl) q19) q23
                  have q26 := Oom.fuse_left _ _ _ _ _ _ q7 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q27 := Oom.fuse_left _ _ _ _ _ _ q26 q21 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                  have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q20 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q30 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L (Job.base E.toJob)) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q31 := Oom.fuse_left _ _ _ _ _ _ q30 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q21 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q34 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q2))
                  have q35 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L E.s) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q37 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L E.s) (Oom.dot (Int.ofNat 1) (Oom.L (Job.base E.toJob)) Oom.dotZ))) (Oom.Laws.L_leRow _ _ (bases E))
                  have q38 := Oom.fuse_pos _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q37
                  have q39 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L E.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q42 := Oom.fuse_neg _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q38
                  have q43 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.ofNat 1) (Oom.L E.s) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (short E i)) q42
                  have q44 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q46 := Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q43)
                  have q47 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 q22 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q50 := Oom.fuse_neg _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q46
                  have q51 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.ofNat 1) (Oom.L q2) Oom.dotZ)))) _ q34 q50
                  have q52 := Oom.fuse_cancel _ _ _ _ _ _ q14 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q51)
                  have q56 := peak_le (fun (q55 : Fin q2) => Nat.le_refl (width Bool))
                  have q57 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q59 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q62 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q64 := Oom.fuse_pos _ _ _ _ _ _ q63 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                  have q65 := Oom.fuse_neg _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q64
                  have q66 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                    (Oom.eq_le _ _ width_bool)) q65
                  have q67 := Oom.fuse_pos _ _ _ _ _ _ q58 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q66)
                  have q68 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q69 := Oom.fuse_cancel _ _ _ _ _ _ q68 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q71 := Oom.fuse_neg _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q67
                  have q72 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q56) q71
                  have q73 := Oom.fuse_pos _ _ _ _ _ _ q33 rfl rfl rfl true _ q54 (Oom.FM.Forward.toHolds _ _ q72)
                  have q74 := Oom.fuse_neg _ _ _ _ _ _ q29 rfl rfl rfl false false q73
                  have q77 := fun (q75 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Job.base E.toJob)) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 520)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                    (Job.base_large E.toJob) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q75)
                  have q78 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 520 :))
                  have q79 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 519) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 520)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 520)))
                  have q80 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V (shield 520)) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                  have q82 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q79
                  have q83 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.V (shield 520)) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (2 ^ shield 520) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                  have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q82
                  have q87 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 520)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 520)) Oom.dotZ))) :) _ q78 q86
                  have q88 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                  have q90 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q87)
                  have q91 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.L (Job.base E.toJob)) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                  have q94 := Oom.fuse_neg _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q90
                  have q95 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q77 q94)
                  have q96 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 521)
                  have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 (Oom.L (Job.base E.toJob)) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.negSucc 0) (Int.negSucc 519) (Int.negSucc 0) rfl
                  have q99 := Oom.fuse_pos _ _ _ _ _ _ q98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q95
                  have q100 := Oom.fuse_cancel _ _ _ _ _ _ q7 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q102 := Oom.fuse_neg _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q99
                  have q103 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q25 q74 q102)
                  have q104 := Oom.fuse_cancel _ _ _ _ _ _ q14 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q106 := Oom.fuse_pos _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q103
                  let q107 := @Oom.L (@Finset.sum (Fin q2) ℕ _ (@Finset.univ (Fin q2) (Fintype.ofFinite (Fin q2))) (fun i => width Bool))
                  have q108 := Oom.fuse_left _ _ _ _ _ _ q7 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 q107 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q111 := Oom.fuse_neg _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q106
                  have q112 := @Oom.sum_bound (Fin q2) (Fintype.ofFinite (Fin q2)) (fun i => width Bool)
                  have q113 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q107 (Oom.dot (Int.ofNat 1) q20 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q112) q111
                  have q114 := Oom.fuse_cancel _ _ _ _ _ _ q14 q107 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q116 := Oom.fuse_pos _ _ _ _ _ _ q115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q113)
                  have q117 := Oom.fuse_left _ _ _ _ _ _ q7 q107 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q9 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q120 := Oom.fuse_neg _ _ _ _ _ _ q119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q116
                  have q121 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q9 (Oom.dot (Int.ofNat 1) q107 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q18) q120
                  have q122 := Oom.fuse_pos _ _ _ _ _ _ q16 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q121)
                  have q123 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q122
                  have q124 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
                  have q125 := Oom.fuse_both _ _ _ _ _ _ q124 (Oom.L (Job.base E.toJob)) (Int.ofNat 1) (Int.negSucc 5) (Int.negSucc 0) rfl
                  have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q128 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 520)
                  have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 (Oom.L (Job.base E.toJob)) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.negSucc 0) rfl
                  have q131 := Oom.fuse_pos _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q95
                  have q135 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.L (Job.base E.toJob)) (Int.negSucc 5) (Int.ofNat 6) rfl
                  have q136 := Oom.fuse_left _ _ _ _ _ _ q135 (Oom.L (Job.base E.toJob ^ 6) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q5 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q139 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (Job.base E.toJob)) (Int.ofNat 6) (Int.negSucc 5) rfl
                  have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 (Oom.L (Job.base E.toJob ^ 6) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q142 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (Job.base E.toJob ^ 6 :)) _ (@Eq.refl ℕ 6) (@Eq.refl Bool true)
                  have q143 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Job.base E.toJob ^ 6)) (Oom.dot (Int.negSucc 5) (Oom.L (Job.base E.toJob)) Oom.dotZ)) :) q142
                  have q144 := Oom.fuse_pos _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q143
                  have q145 := Oom.fuse_neg _ _ _ _ _ _ q138 rfl rfl rfl true true q144
                  have q149 := fun (q1 : (Nat.lt (Job.base E.toJob ^ 6) (width (Fin q2 → Bool)) :)) => have q134 := (fun (q132 : (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) (Oom.L
                    (Job.base E.toJob ^ 6)) Oom.dotZ))) :)) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q5 _ _ rfl) q132) :); have q146 := (Oom.FM.Forward.toHolds _ _
                    (Oom.FM.Forward.lift1 _ _ q134 q145) :); have q147 := (Oom.fuse_pos _ _ _ _ _ _ q127 rfl rfl rfl false _ q131 q146 :);
                    (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) q9 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q4)) q123 q147 :)
                  exact Nat.le_of_not_gt q149)) (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := E.M
                                                     let q3 := E.s
                                                     let q4 := width (Key q2.A q3 q3)
                                                     let q5 := Oom.L q4
                                                     have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                     have q7 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.L (Job.base E.toJob)) (Int.ofNat 2) (Int.negSucc 1) rfl
                                                     let q8 := q3 + 1
                                                     let q9 := Oom.L (width (((q2.A → Fin q8) × Signed q3) × Fin q8 × Fin q8))
                                                     have q10 := Oom.fuse_left _ _ _ _ _ _ q7 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 q5 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) rfl
                                                     have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                     have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (Job.base E.toJob)) (Int.negSucc 1) (Int.ofNat 2) rfl
                                                     have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q18 := @instFinitePinForall _ _ _ (@Finite.of_fintype q2.A q2.finA) (fun (q17 : q2.A) => @instFinitePinFin q8)
                                                     have q19 := @instFinitePinProd _ _ _ _ q18 (@Signed.instFinitePin q3)
                                                     have q20 := @instFinitePinProd _ _ _ _ (@instFinitePinFin q8) (@instFinitePinFin q8)
                                                     have q21 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_prod _ _ _ _ q19 q20))
                                                     let q22 := width ((q2.A → Fin q8) × Signed q3)
                                                     let q23 := width (Fin q8 × Fin q8)
                                                     have q24 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q22 + q23)))
                                                     let q25 := width (q2.A → Fin q8)
                                                     let q26 := width (Signed q3)
                                                     have q27 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q25 + q26)))
                                                     let q29 := width (Fin q8)
                                                     let q30 := peak fun (i : q2.A) => q29
                                                     let q31 := Oom.L (Nat.card q2.A * q30)
                                                     let q32 := Oom.L q30
                                                     have q35 := fun (q28 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 (Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card q2.A)) Oom.dotZ)))))
                                                       (q33 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q30 _ rfl) (@Oom.Order.restore _ _ _ _
                                                       (@Oom.Order.ins _ q31 _ _ _ (@Oom.Order.step _ _ _ q32 _ _ rfl) rfl) q28) q33
                                                     have q36 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L (Nat.card q2.A)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q37 := Oom.fuse_left _ _ _ _ _ _ q36 q32 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                     have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     have q40 := Oom.fuse_both _ _ _ _ _ _ q13 (Oom.L (Job.base E.toJob)) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q41 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.L (Nat.card q2.A)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q32 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q44 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (Job.base E.toJob)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (Nat.card q2.A)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q47 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card q2.A)) (Oom.dot (Int.ofNat 1) (Oom.L (Job.base E.toJob)) Oom.dotZ)))
                                                       (Oom.Laws.L_leRow _ _ (baseA E))
                                                     have q48 := Oom.fuse_pos _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q47
                                                     have q50 := Oom.Laws.L_leRow _ _ (peak_le (fun (q49 : q2.A) => Nat.le_refl q29))
                                                     have q51 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.L (Job.base E.toJob)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     let q52 := Oom.L q29
                                                     have q53 := Oom.fuse_left _ _ _ _ _ _ q51 q52 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q32 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     let q56 := Nat.clog 2 q3
                                                     let q57 := max q56 (Nat.clog 2 1)
                                                     have q58 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q57 + 1)))
                                                     have q59 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L q3) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q61 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) (Oom.L (Job.base E.toJob)) Oom.dotZ)))
                                                       (Oom.Laws.L_leRow _ _ (bases E))
                                                     have q62 := Oom.fuse_pos _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q61
                                                     let q63 := Oom.L q56
                                                     have q64 := Oom.fuse_left _ _ _ _ _ _ q51 (Oom.L q3) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q63 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q67 := Oom.fuse_neg _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q62
                                                     have q68 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q63 (Oom.dot (Int.ofNat 1) (Oom.L q3) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                       (Oom.C.self q3)) q67
                                                     have q69 := Oom.fuse_cancel _ _ _ _ _ _ q44 q63 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q71 := Oom.fuse_pos _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q68)
                                                     let q72 := Oom.L q57
                                                     have q73 := Oom.fuse_left _ _ _ _ _ _ q51 q63 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 q72 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q76 := Oom.fuse_neg _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q71
                                                     have q79 := fun (q77 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Job.base E.toJob)) (Oom.dot (Int.negSucc 0) (Oom.L
                                                       (2 ^ shield 520)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Job.base_large E.toJob) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q77)
                                                     have q80 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 520 :))
                                                     have q81 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 519) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 520)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 520)))
                                                     have q82 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V (shield 520)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                     have q84 := Oom.fuse_pos _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q81
                                                     have q85 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.V (shield 520)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 (Oom.L (2 ^ shield 520) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                                     have q88 := Oom.fuse_neg _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q84
                                                     have q89 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 520)) (Oom.dot (Int.negSucc 0) (Oom.V
                                                       (shield 520)) Oom.dotZ))) :) _ q80 q88
                                                     have q90 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                     have q92 := Oom.fuse_pos _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q89)
                                                     have q93 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 (Oom.L (Job.base E.toJob)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                                     have q96 := Oom.fuse_neg _ _ _ _ _ _ q95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q92
                                                     have q97 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q79 q96)
                                                     have q98 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 521)
                                                     have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 (Oom.L (Job.base E.toJob)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.negSucc 0) (Int.negSucc 519) (Int.negSucc 0) rfl
                                                     have q101 := Oom.fuse_pos _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q97
                                                     have q102 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                     have q103 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q106 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                     have q108 := Oom.fuse_pos _ _ _ _ _ _ q107 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                     have q109 := Oom.fuse_neg _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q108
                                                     have q110 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _
                                                       (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q102)) q109
                                                     have q111 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L (Job.base E.toJob)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q112 := Oom.fuse_cancel _ _ _ _ _ _ q111 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     have q114 := Oom.fuse_pos _ _ _ _ _ _ q113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q101 (Oom.FM.Forward.toHolds _ _ q110)
                                                     have q115 := Oom.fuse_left _ _ _ _ _ _ q51 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 q72 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q118 := Oom.fuse_neg _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q114
                                                     let q119 := Oom.dot (Int.ofNat 1) q63 Oom.dotZ
                                                     have q120 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q72 q119))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                       (Int.negSucc 0) q72 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q57)) q76 q118
                                                     have q121 := Oom.fuse_cancel _ _ _ _ _ _ q44 q72 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q123 := Oom.fuse_pos _ _ _ _ _ _ q122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q120)
                                                     let q124 := Oom.L (q57 + 1)
                                                     have q125 := Oom.fuse_left _ _ _ _ _ _ q51 q72 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q124 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q128 := Oom.fuse_neg _ _ _ _ _ _ q127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q123
                                                     have q129 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 520)
                                                     have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.L (Job.base E.toJob)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.negSucc 0) rfl
                                                     have q132 := Oom.fuse_pos _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q97
                                                     have q133 := Oom.fuse_cancel _ _ _ _ _ _ q111 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q135 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                                     have q136 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q135
                                                     have q137 := Oom.fuse_pos _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q132 q136
                                                     have q138 := Oom.fuse_left _ _ _ _ _ _ q51 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 q124 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q141 := Oom.fuse_neg _ _ _ _ _ _ q140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q137
                                                     have q142 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q124 (Oom.dot (Int.ofNat 1) q72 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                       (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q124 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q58 q128 q141
                                                     have q143 := Oom.fuse_cancel _ _ _ _ _ _ q44 q124 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q142)
                                                     let q146 := Oom.L (Nat.clog 2 q8)
                                                     have q147 := Oom.fuse_left _ _ _ _ _ _ q51 q124 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q148 := Oom.fuse_cancel _ _ _ _ _ _ q147 q146 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     have q150 := Oom.fuse_neg _ _ _ _ _ _ q149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q145
                                                     have q151 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q146 (Oom.dot (Int.ofNat 1) q124 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                       (@Oom.C.add q3 _)) q150
                                                     have q152 := Oom.fuse_cancel _ _ _ _ _ _ q44 q146 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q154 := Oom.fuse_pos _ _ _ _ _ _ q153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q151)
                                                     have q155 := Oom.fuse_left _ _ _ _ _ _ q51 q146 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q52 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     have q158 := Oom.fuse_neg _ _ _ _ _ _ q157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q154
                                                     have q159 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q52 (Oom.dot (Int.ofNat 1) q146 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q29 _
                                                       (@Oom.eq_le q29 _ (@width_fin q8))) q158
                                                     have q160 := Oom.fuse_cancel _ _ _ _ _ _ q44 q52 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q162 := Oom.fuse_pos _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q159)
                                                     have q163 := Oom.fuse_neg _ _ _ _ _ _ q55 rfl rfl rfl false false q162
                                                     let q164 := Oom.dot (Int.ofNat 1) q52 Oom.dotZ
                                                     have q165 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 q164))) _ q50 q163
                                                     have q166 := Oom.fuse_pos _ _ _ _ _ _ q43 rfl rfl rfl true _ q48 (Oom.FM.Forward.toHolds _ _ q165)
                                                     have q167 := Oom.fuse_neg _ _ _ _ _ _ q39 rfl rfl rfl false false q166
                                                     have q168 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                     have q169 := Oom.fuse_right _ _ _ _ _ _ q168 (Oom.L (Job.base E.toJob)) (Int.ofNat 2) (Int.negSucc 0) rfl
                                                     have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
                                                     have q172 := Oom.fuse_neg _ _ _ _ _ _ q171 rfl rfl rfl false false q101
                                                     have q173 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q35 q167 q172)
                                                     have q174 := Oom.fuse_cancel _ _ _ _ _ _ q14 q31 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q176 := Oom.fuse_pos _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q173
                                                     have q177 := @Finite.of_fintype q2.A q2.finA
                                                     let q178 := @Oom.L (@Finset.sum q2.A ℕ _ (@Finset.univ q2.A (Fintype.ofFinite q2.A)) (fun i => q29))
                                                     have q179 := Oom.fuse_left _ _ _ _ _ _ q7 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q178 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     have q182 := Oom.fuse_neg _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q176
                                                     have q183 := @Oom.sum_bound q2.A (Fintype.ofFinite q2.A) (fun i => q29)
                                                     have q184 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q178 (Oom.dot (Int.ofNat 1) q31 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q183) q182
                                                     have q185 := Oom.fuse_cancel _ _ _ _ _ _ q14 q178 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q187 := Oom.fuse_pos _ _ _ _ _ _ q186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q184)
                                                     let q188 := Oom.L (tally fun (i : q2.A) => q29)
                                                     have q189 := Oom.fuse_left _ _ _ _ _ _ q7 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 q188 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     have q192 := Oom.fuse_neg _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q187
                                                     have q193 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q188 (Oom.dot (Int.ofNat 1) q178 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                       (@Oom.eq_le _ _ rfl)) q192
                                                     have q194 := Oom.fuse_cancel _ _ _ _ _ _ q14 q188 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q196 := Oom.fuse_pos _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q193)
                                                     let q197 := Oom.L q25
                                                     have q198 := Oom.fuse_left _ _ _ _ _ _ q7 q188 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q199 := Oom.fuse_cancel _ _ _ _ _ _ q198 q197 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q200 := Oom.fuse_both _ _ _ _ _ _ q199 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     have q201 := Oom.fuse_neg _ _ _ _ _ _ q200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q196
                                                     have q202 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q197 (Oom.dot (Int.ofNat 1) q188 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q25 _
                                                       (@Oom.eq_le q25 _ (@width_pi _ _ _ (@Finite.of_fintype q2.A q2.finA) (fun (q17 : q2.A) => @instFinitePinFin q8)))) q201
                                                     have q203 := Oom.fuse_cancel _ _ _ _ _ _ q14 q197 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q205 := Oom.fuse_pos _ _ _ _ _ _ q204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q202)
                                                     let q206 := Oom.L (q25 + q26)
                                                     have q207 := Oom.fuse_left _ _ _ _ _ _ q7 q197 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q208 := Oom.fuse_cancel _ _ _ _ _ _ q207 q206 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q209 := Oom.fuse_both _ _ _ _ _ _ q208 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     have q210 := Oom.fuse_neg _ _ _ _ _ _ q209 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q205
                                                     have q211 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 519)
                                                     have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 (Oom.L (Job.base E.toJob)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.ofNat 1) (Int.negSucc 519) (Int.negSucc 0) rfl
                                                     have q214 := Oom.fuse_pos _ _ _ _ _ _ q213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q97
                                                     let q215 := Nat.clog 2 (2 * q3)
                                                     let q216 := max q215 (Nat.clog 2 1)
                                                     have q217 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q216 + 1)))
                                                     have q218 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 2 + q56))
                                                     have q219 := Oom.C.num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                     have q220 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                     have q223 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                     have q225 := Oom.fuse_pos _ _ _ _ _ _ q224 rfl rfl rfl true _ Oom.miss_zero q136
                                                     have q226 := Oom.fuse_neg _ _ _ _ _ _ q222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q225
                                                     have q227 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _
                                                       (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q219)) q226
                                                     have q228 := Oom.fuse_cancel _ _ _ _ _ _ q111 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q230 := Oom.fuse_pos _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q132 (Oom.FM.Forward.toHolds _ _ q227)
                                                     let q231 := Oom.L (Nat.clog 2 2 + q56)
                                                     have q232 := Oom.fuse_left _ _ _ _ _ _ q51 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 q231 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q235 := Oom.fuse_neg _ _ _ _ _ _ q234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q230
                                                     have q236 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q231 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) Oom.dotZ)))) (Oom.Miss false
                                                       (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q231 q119))) _ (And.left q218) q235 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                                       (@Oom.fuse_cancel _ _ _ q119 _ _ q73 q231 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q71)
                                                     have q237 := Oom.fuse_cancel _ _ _ _ _ _ q44 q231 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q239 := Oom.fuse_pos _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q236)
                                                     let q240 := Oom.L q215
                                                     have q241 := Oom.fuse_left _ _ _ _ _ _ q51 q231 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q242 := Oom.fuse_cancel _ _ _ _ _ _ q241 q240 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     have q244 := Oom.fuse_neg _ _ _ _ _ _ q243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q239
                                                     have q245 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q240 (Oom.dot (Int.ofNat 1) q231 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q215 _
                                                       (@Oom.C.mul _ q3)) q244
                                                     have q246 := Oom.fuse_cancel _ _ _ _ _ _ q44 q240 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q248 := Oom.fuse_pos _ _ _ _ _ _ q247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q245)
                                                     let q249 := Oom.L q216
                                                     have q250 := Oom.fuse_left _ _ _ _ _ _ q51 q240 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 q249 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     have q253 := Oom.fuse_neg _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q248
                                                     have q254 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 522)
                                                     have q255 := Oom.fuse_cancel _ _ _ _ _ _ q254 (Oom.L (Job.base E.toJob)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.negSucc 1) (Int.negSucc 519) (Int.negSucc 0) rfl
                                                     have q257 := Oom.fuse_pos _ _ _ _ _ _ q256 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q97
                                                     have q258 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
                                                     have q259 := Oom.fuse_pos _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q257 (Oom.FM.Forward.toHolds _ _ q110)
                                                     have q260 := Oom.fuse_cancel _ _ _ _ _ _ q115 q249 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     have q262 := Oom.fuse_neg _ _ _ _ _ _ q261 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q259
                                                     have q263 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q249 (Oom.dot (Int.ofNat 1) q240 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                       (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q249 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q216)) q253 q262
                                                     have q264 := Oom.fuse_cancel _ _ _ _ _ _ q44 q249 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q266 := Oom.fuse_pos _ _ _ _ _ _ q265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q263)
                                                     let q267 := Oom.L (q216 + 1)
                                                     have q268 := Oom.fuse_left _ _ _ _ _ _ q51 q249 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 q267 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     have q271 := Oom.fuse_neg _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q266
                                                     have q272 := Oom.fuse_cancel _ _ _ _ _ _ q138 q267 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q273 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     have q274 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                     have q275 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q101 q136
                                                     have q276 := Oom.fuse_neg _ _ _ _ _ _ q273 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q275
                                                     have q277 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q267 (Oom.dot (Int.ofNat 1) q249 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                       (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q267 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q217 q271 q276
                                                     have q278 := Oom.fuse_cancel _ _ _ _ _ _ q44 q267 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q280 := Oom.fuse_pos _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q277)
                                                     let q281 := Oom.L (Nat.clog 2 (2 * q3 + 1))
                                                     have q282 := Oom.fuse_left _ _ _ _ _ _ q51 q267 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 q281 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                     have q285 := Oom.fuse_neg _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q280
                                                     have q286 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q281 (Oom.dot (Int.ofNat 1) q267 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                       (@Oom.C.add _ _)) q285
                                                     have q287 := Oom.fuse_cancel _ _ _ _ _ _ q44 q281 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q289 := Oom.fuse_pos _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q286)
                                                     have q290 := Oom.fuse_left _ _ _ _ _ _ q51 q281 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 (Oom.L q26) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                     have q293 := Oom.fuse_neg _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q289
                                                     have q294 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q26) (Oom.dot (Int.ofNat 1) q281 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q26 _
                                                       (@Oom.eq_le q26 _ (@Signed.width_eq q3))) q293
                                                     have q295 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L q26) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                     have q297 := Oom.fuse_pos _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q214 (Oom.FM.Forward.toHolds _ _ q294)
                                                     have q298 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L q26) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q206 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     have q301 := Oom.fuse_neg _ _ _ _ _ _ q300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q297
                                                     have q302 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q206 (Oom.dot (Int.ofNat 1) q197 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                       (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q206 (Oom.dot (Int.ofNat 1) (Oom.L q26) Oom.dotZ)))) _ q27 q210 q301
                                                     have q303 := Oom.fuse_cancel _ _ _ _ _ _ q14 q206 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q305 := Oom.fuse_pos _ _ _ _ _ _ q304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q302)
                                                     let q306 := Oom.L q22
                                                     have q307 := Oom.fuse_left _ _ _ _ _ _ q7 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q308 := Oom.fuse_cancel _ _ _ _ _ _ q307 q306 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                     have q310 := Oom.fuse_neg _ _ _ _ _ _ q309 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q305
                                                     have q311 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q306 (Oom.dot (Int.ofNat 1) q206 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q22 _
                                                       (@Oom.eq_le q22 _ (@width_prod _ _ _ _ q18 (@Signed.instFinitePin q3)))) q310
                                                     have q312 := Oom.fuse_cancel _ _ _ _ _ _ q14 q306 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q314 := Oom.fuse_pos _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q311)
                                                     let q315 := Oom.L (q22 + q23)
                                                     have q316 := Oom.fuse_left _ _ _ _ _ _ q7 q306 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q315 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                     have q319 := Oom.fuse_neg _ _ _ _ _ _ q318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q314
                                                     let q320 := Oom.L (q29 + q29)
                                                     let q321 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q320 q164)
                                                     have q322 := Oom.fuse_cancel _ _ _ _ _ _ q53 q320 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                     have q324 := Oom.fuse_neg _ _ _ _ _ _ q323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q162
                                                     have q325 := Oom.FM.Forward.lift2 (Oom.Miss false q321) (Oom.Miss false q321) _ (And.left (@Oom.Laws.L_add_up q29 q29 _ rfl)) q324 q324
                                                     have q326 := Oom.fuse_cancel _ _ _ _ _ _ q44 q320 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q328 := Oom.fuse_pos _ _ _ _ _ _ q327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q325)
                                                     let q329 := Oom.L q23
                                                     have q330 := Oom.fuse_left _ _ _ _ _ _ q51 q320 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q329 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                     have q333 := Oom.fuse_neg _ _ _ _ _ _ q332 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q328
                                                     have q334 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q329 (Oom.dot (Int.ofNat 1) q320 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q23 _
                                                       (@Oom.eq_le q23 _ (@width_prod _ _ _ _ (@instFinitePinFin q8) (@instFinitePinFin q8)))) q333
                                                     have q335 := Oom.fuse_cancel _ _ _ _ _ _ q40 q329 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q337 := Oom.fuse_pos _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q132 (Oom.FM.Forward.toHolds _ _ q334)
                                                     have q338 := Oom.fuse_left _ _ _ _ _ _ q7 q329 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q339 := Oom.fuse_cancel _ _ _ _ _ _ q338 q315 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q340 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                     have q341 := Oom.fuse_neg _ _ _ _ _ _ q340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q337
                                                     have q342 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q315 (Oom.dot (Int.ofNat 1) q306 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                       (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q315 (Oom.dot (Int.ofNat 1) q329 Oom.dotZ)))) _ q24 q319 q341
                                                     have q343 := Oom.fuse_cancel _ _ _ _ _ _ q14 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q345 := Oom.fuse_pos _ _ _ _ _ _ q344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q342)
                                                     have q346 := Oom.fuse_left _ _ _ _ _ _ q7 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q347 := Oom.fuse_cancel _ _ _ _ _ _ q346 q9 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                     have q349 := Oom.fuse_neg _ _ _ _ _ _ q348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q345
                                                     have q350 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q9 (Oom.dot (Int.ofNat 1) q315 Oom.dotZ)))) _ q21 q349
                                                     have q351 := Oom.fuse_pos _ _ _ _ _ _ q16 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q350)
                                                     have q352 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q351
                                                     have q353 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 2077)
                                                     have q354 := Oom.fuse_cancel _ _ _ _ _ _ q353 (Oom.L (Job.base E.toJob)) (Int.negSucc 3) (Int.ofNat 1) rfl
                                                     have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.ofNat 3) (Int.negSucc 519) (Int.negSucc 0) rfl
                                                     have q356 := Oom.fuse_pos _ _ _ _ _ _ q355 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q97
                                                     have q360 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.L (Job.base E.toJob)) (Int.negSucc 5) (Int.ofNat 6) rfl
                                                     have q361 := Oom.fuse_left _ _ _ _ _ _ q360 (Oom.L (Job.base E.toJob ^ 6) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q362 := Oom.fuse_cancel _ _ _ _ _ _ q361 q5 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q363 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q364 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (Job.base E.toJob)) (Int.ofNat 6) (Int.negSucc 5) rfl
                                                     have q365 := Oom.fuse_cancel _ _ _ _ _ _ q364 (Oom.L (Job.base E.toJob ^ 6) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q367 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (Job.base E.toJob ^ 6 :)) _ (@Eq.refl ℕ 6) (@Eq.refl Bool true)
                                                     have q368 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Job.base E.toJob ^ 6)) (Oom.dot (Int.negSucc 5) (Oom.L
                                                       (Job.base E.toJob)) Oom.dotZ)) :) q367
                                                     have q369 := Oom.fuse_pos _ _ _ _ _ _ q366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q368
                                                     have q370 := Oom.fuse_neg _ _ _ _ _ _ q363 rfl rfl rfl true true q369
                                                     have q372 := Oom.fuse_both _ _ _ _ _ _ q13 (Oom.L (Job.base E.toJob)) (Int.ofNat 2) (Int.negSucc 5) (Int.negSucc 3) rfl
                                                     have q373 := Oom.fuse_cancel _ _ _ _ _ _ q372 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                     have q377 := fun (q1 : (Nat.lt (Job.base E.toJob ^ 6) q4 :)) => have q359 := (fun (q357 : (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0)
                                                       (Oom.L (Job.base E.toJob ^ 6)) Oom.dotZ))) :)) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q5 _ _ rfl) q357) :);
                                                       have q371 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q359 q370) :); have q375 := (Oom.fuse_pos _ _ _ _ _ _ q374 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                       (@Eq.refl Bool true) false _ q356 q371 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) q9 Oom.dotZ)))) _
                                                                                                     (@Oom.Laws.L_leRow q4 _ (@Oom.eq_le q4 _ (@Key.bus_width _ q3 q3))) q352 q375 :)
                                                     exact Nat.le_of_not_gt q377))

lemma cell_wire (s i) :
    Gates (fun p : _ × _ × _ => E.cellSign s i p.1 p.2.1 p.2.2) (E.Y ^ 4) :=
  E.oracle _ (by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := E.toJob
                  let q3 := len E i
                  let q4 := q2.M
                  let q5 := q2.s
                  let q6 := width ((Fin q3 → Bool) × ((i_1 : q2.D) → Bool → Fin ((E.T.req i).width i_1) → Bool) × (q4.A → Fin q5 → Bool))
                  have q8 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin q3) (Fin.fintype q3)) (fun (q7 : Fin q3) => instFinitePinBool)
                  have q15 : (∀ (q9 : q2.D), Finite (Pin (Bool → Fin ((E.T.req i).width q9) → Bool))) := fun (q9 : q2.D) => let q11 := ((E.T.req i).width q9 :); have q13 := (@instFinitePinForall _ _ _ (@Finite.of_fintype (Fin q11)
                    (Fin.fintype q11)) (fun (q12 : Fin q11) => instFinitePinBool) :); (@instFinitePinForall _ _ _ Bool.instFinite (fun (q10 : Bool) => q13) :)
                  have q16 := @instFinitePinForall _ _ _ (@Finite.of_fintype q2.D q2.finite) q15
                  have q19 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin q5) (Fin.fintype q5)) (fun (q18 : Fin q5) => instFinitePinBool)
                  have q20 := @instFinitePinForall _ _ _ (@Finite.of_fintype q4.A q4.finA) (fun (q17 : q4.A) => q19)
                  have q21 := @width_prod _ _ _ _ q8 (@instFinitePinProd _ _ _ _ q16 q20)
                  let q22 := Oom.L q6
                  have q23 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                  have q24 := Oom.fuse_right _ _ _ _ _ _ q23 (Oom.L (Job.base q2)) (Int.ofNat 2) (Int.negSucc 1) rfl
                  let q25 := width (((i_1 : q2.D) → Bool → Fin ((E.T.req i).width i_1) → Bool) × (q4.A → Fin q5 → Bool))
                  let q26 := Oom.L (width (Fin q3 → Bool) + q25)
                  have q27 := Oom.fuse_left _ _ _ _ _ _ q24 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q22 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) rfl
                  have q30 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                  have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L (Job.base q2)) (Int.negSucc 1) (Int.ofNat 2) rfl
                  have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q34 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width (Fin q3 → Bool) + q25))
                  have q37 := fun (q35 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Job.base q2)) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 520)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                    (Job.base_large q2) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q35)
                  have q38 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 520 :))
                  have q39 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 519) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 520)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 520)))
                  have q40 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.V (shield 520)) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                  have q42 := Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q39
                  have q43 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.V (shield 520)) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L (2 ^ shield 520) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                  have q46 := Oom.fuse_neg _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q42
                  have q47 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 520)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 520)) Oom.dotZ))) :) _ q38 q46
                  have q48 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                  have q50 := Oom.fuse_pos _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q47)
                  have q51 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L (Job.base q2)) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                  have q54 := Oom.fuse_neg _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q50
                  have q55 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q37 q54)
                  have q56 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 522)
                  have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.L (Job.base q2)) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.negSucc 1) (Int.negSucc 519) (Int.negSucc 0) rfl
                  have q59 := Oom.fuse_pos _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
                  have q60 := @width_pi _ _ _ (@Finite.of_fintype (Fin q3) (Fin.fintype q3)) (fun (q7 : Fin q3) => instFinitePinBool)
                  let q61 := Oom.L (width (Fin q3 → Bool))
                  have q62 := Oom.fuse_right _ _ _ _ _ _ q23 (Oom.L (Job.base q2)) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q63 := @Finite.of_fintype (Fin q3) (Fin.fintype q3)
                  let q64 := Oom.L (tally fun (i : Fin q3) => width Bool)
                  have q65 := Oom.fuse_left _ _ _ _ _ _ q62 q64 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q61 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q68 := @Eq.refl ℕ (@Finset.sum (Fin q3) ℕ _ (@Finset.univ (Fin q3) (Fintype.ofFinite (Fin q3))) (fun i => width Bool))
                  have q69 := Oom.eq_le (tally fun (i : Fin q3) => width Bool) _ q68
                  let q71 := Oom.L (Nat.card (Fin q3) * peak fun (i : Fin q3) => width Bool)
                  let q72 := Oom.L (peak fun (i : Fin q3) => width Bool)
                  let q73 := Oom.L (Nat.card (Fin q3))
                  have q76 := fun (q70 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q71 (Oom.dot (Int.ofNat 1) q72 (Oom.dot (Int.ofNat 1) q73 Oom.dotZ))))) (q74 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                    (Oom.dot (Int.negSucc 0) q71 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q71 _ _ _ (@Oom.Order.step _ _ q73 q72 _ _ rfl) rfl) q70) q74
                  have q77 := Oom.fuse_left _ _ _ _ _ _ q62 q73 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q78 := Oom.fuse_left _ _ _ _ _ _ q77 q72 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                  have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q71 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q81 := Oom.fuse_left _ _ _ _ _ _ q30 (Oom.L (Job.base q2)) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q82 := Oom.fuse_left _ _ _ _ _ _ q81 q73 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q72 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q85 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q3))
                  have q86 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L (Job.base q2)) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 (Oom.L q5) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q89 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q5) (Oom.dot (Int.ofNat 1) (Oom.L (Job.base q2)) Oom.dotZ))) (Oom.Laws.L_leRow _ _ (bases E))
                  have q90 := Oom.fuse_pos _ _ _ _ _ _ q88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q89
                  have q91 := Oom.fuse_left _ _ _ _ _ _ q62 (Oom.L q5) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q94 := Oom.fuse_neg _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q90
                  let q95 := Oom.dot (Int.ofNat 1) (Oom.L q5) Oom.dotZ
                  have q96 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) q95))) _ (Oom.Laws.L_leRow _ _ (short E i)) q94
                  have q97 := Oom.fuse_cancel _ _ _ _ _ _ q86 (Oom.L q3) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q99 := Oom.fuse_pos _ _ _ _ _ _ q98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q96)
                  have q100 := Oom.fuse_left _ _ _ _ _ _ q62 (Oom.L q3) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 q73 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q103 := Oom.fuse_neg _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q99
                  have q104 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q73 (Oom.dot (Int.ofNat 1) (Oom.L q3) Oom.dotZ)))) _ q85 q103
                  have q105 := Oom.fuse_cancel _ _ _ _ _ _ q86 q73 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q107 := Oom.fuse_pos _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q104)
                  have q109 := peak_le (fun (q108 : Fin q3) => Nat.le_refl (width Bool))
                  have q110 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q112 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q115 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q117 := Oom.fuse_pos _ _ _ _ _ _ q116 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                  have q118 := Oom.fuse_neg _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q117
                  have q119 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                    (Oom.eq_le _ _ width_bool)) q118
                  have q120 := Oom.fuse_pos _ _ _ _ _ _ q111 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q119)
                  have q121 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 q72 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q124 := Oom.fuse_neg _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q120
                  have q125 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q72 (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q109) q124
                  have q126 := Oom.fuse_pos _ _ _ _ _ _ q84 rfl rfl rfl true _ q107 (Oom.FM.Forward.toHolds _ _ q125)
                  have q127 := Oom.fuse_neg _ _ _ _ _ _ q80 rfl rfl rfl false false q126
                  have q128 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 521)
                  have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 (Oom.L (Job.base q2)) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.negSucc 0) (Int.negSucc 519) (Int.negSucc 0) rfl
                  have q131 := Oom.fuse_pos _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
                  have q132 := Oom.fuse_cancel _ _ _ _ _ _ q62 q71 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q134 := Oom.fuse_neg _ _ _ _ _ _ q133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q131
                  have q135 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q76 q127 q134)
                  have q136 := Oom.fuse_cancel _ _ _ _ _ _ q86 q71 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q138 := Oom.fuse_pos _ _ _ _ _ _ q137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q135
                  let q139 := @Oom.L (@Finset.sum (Fin q3) ℕ _ (@Finset.univ (Fin q3) (Fintype.ofFinite (Fin q3))) (fun i => width Bool))
                  have q140 := Oom.fuse_left _ _ _ _ _ _ q62 q71 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 q139 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q143 := Oom.fuse_neg _ _ _ _ _ _ q142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q138
                  have q144 := @Oom.sum_bound (Fin q3) (Fintype.ofFinite (Fin q3)) (fun i => width Bool)
                  have q145 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q139 (Oom.dot (Int.ofNat 1) q71 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q144) q143
                  have q146 := Oom.fuse_cancel _ _ _ _ _ _ q86 q139 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q148 := Oom.fuse_pos _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q145)
                  have q149 := Oom.fuse_left _ _ _ _ _ _ q62 q139 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 q64 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q152 := Oom.fuse_neg _ _ _ _ _ _ q151 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q148
                  have q153 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q64 (Oom.dot (Int.ofNat 1) q139 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q69) q152
                  have q154 := Oom.fuse_cancel _ _ _ _ _ _ q86 q64 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q156 := Oom.fuse_pos _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q153)
                  have q157 := Oom.fuse_neg _ _ _ _ _ _ q67 rfl rfl rfl false false q156
                  have q158 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q61 (Oom.dot (Int.ofNat 1) q64 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q60)) q157
                  have q159 := Oom.fuse_both _ _ _ _ _ _ q30 (Oom.L (Job.base q2)) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 q61 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                  have q162 := Oom.fuse_pos _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q59 (Oom.FM.Forward.toHolds _ _ q158)
                  have q163 := Oom.fuse_left _ _ _ _ _ _ q24 q61 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 q26 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                  have q166 := Oom.fuse_neg _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q162
                  let q167 := width ((i_1 : q2.D) → Bool → Fin ((E.T.req i).width i_1) → Bool)
                  let q168 := width (q4.A → Fin q5 → Bool)
                  have q169 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q167 + q168))
                  let q171 := peak fun i_1 => width (Bool → Fin ((E.T.req i).width i_1) → Bool)
                  let q172 := Oom.L (Nat.card q2.D * q171)
                  let q173 := Oom.L q171
                  have q176 := fun (q170 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q172 (Oom.dot (Int.ofNat 1) q173 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card q2.D)) Oom.dotZ))))) (q174 : Oom.Miss false (Oom.dot
                    (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q172 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q171 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q172 _ _ _
                    (@Oom.Order.step _ _ _ q173 _ _ rfl) rfl) q170) q174
                  have q177 := Oom.fuse_left _ _ _ _ _ _ q24 (Oom.L (Nat.card q2.D)) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q178 := Oom.fuse_left _ _ _ _ _ _ q177 q173 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                  have q179 := Oom.fuse_cancel _ _ _ _ _ _ q178 q172 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q181 := Oom.fuse_cancel _ _ _ _ _ _ q86 (Oom.L (Nat.card q2.D)) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q183 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card q2.D)) (Oom.dot (Int.ofNat 1) (Oom.L (Job.base q2)) Oom.dotZ))) (Oom.Laws.L_leRow _ _ (baseD E))
                  have q184 := Oom.fuse_pos _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q183
                  have q195 : (∀ (q185 : q2.D), width (Bool → Fin ((E.T.req i).width q185) → Bool) ≤ Nat.card Bool * (q5 * width Bool)) := fun (q185 : q2.D) => let q186 := ((E.T.req i).width q185 :); have q188 := (@instFinitePinForall _ _ _
                    (@Finite.of_fintype (Fin q186) (Fin.fintype q186)) (fun (q187 : Fin q186) => instFinitePinBool) :); have q189 := (Oom.eq_le _ _ (@width_fun _ _ _ Bool.instFinite q188) :); have q190 := (Nat.le_trans (cellWidth E i q185)
                    (Nat.le_refl q5) :); have q191 := (Nat.le_trans (Oom.eq_le _ _ (Nat.card_fin q186)) q190 :); have q192 := (Oom.Push.mul _ _ _ _ q191 (Nat.le_refl (width Bool)) :); have q193 := (Nat.le_trans (@Oom.eq_le _ _
                    (@width_fun Bool _ _ (@Finite.of_fintype (Fin q186) (Fin.fintype q186)) instFinitePinBool)) q192 :); have q194 := (Oom.Push.mul _ _ _ _ (Nat.le_refl (Nat.card Bool)) q193 :); (Nat.le_trans q189 q194 :)
                  let q197 := Oom.L (Nat.card Bool * (q5 * width Bool))
                  let q198 := Oom.L (q5 * width Bool)
                  have q201 := fun (q196 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q197 (Oom.dot (Int.ofNat 1) q198 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))))) (q199 : Oom.Miss false (Oom.dot
                    (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q197 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q197 _ _ _
                    (@Oom.Order.step _ _ _ q198 _ _ rfl) rfl) q196) q199
                  have q202 := Oom.fuse_left _ _ _ _ _ _ q62 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q203 := Oom.fuse_left _ _ _ _ _ _ q202 q198 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                  have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q197 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q206 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                  have q208 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
                  have q209 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q210 := Oom.fuse_cancel _ _ _ _ _ _ q209 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q212 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                  have q214 := Oom.fuse_pos _ _ _ _ _ _ q213 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
                  have q215 := Oom.fuse_neg _ _ _ _ _ _ q211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q214
                  have q216 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ q208 q215
                  have q217 := Oom.fuse_pos _ _ _ _ _ _ q207 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q216)
                  have q220 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q5 * width Bool))
                  have q222 := fun (q218 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q198 (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) q95)))) (q219 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                    (Int.negSucc 0) q198 Oom.dotZ))) => And.left q220 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q198 _ _ _ (@Oom.Order.step _ _ _ _ _ q95 rfl) rfl) q218) q219
                  have q223 := Oom.fuse_left _ _ _ _ _ _ q81 (Oom.L q5) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q226 := Oom.fuse_pos _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q90 (Oom.FM.Forward.toHolds _ _ q119)
                  have q227 := Oom.fuse_left _ _ _ _ _ _ q91 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q198 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q230 := Oom.fuse_neg _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q226
                  have q231 := Oom.FM.Forward.lift2 _ _ _ q222 q230 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q62 q198 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
                    (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q131)
                  have q232 := Oom.fuse_left _ _ _ _ _ _ q86 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 q198 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q235 := Oom.fuse_pos _ _ _ _ _ _ q234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q217 (Oom.FM.Forward.toHolds _ _ q231)
                  have q236 := Oom.fuse_neg _ _ _ _ _ _ q205 rfl rfl rfl false false q235
                  have q237 := Oom.FM.Forward.lift2 _ _ _ q201 q236 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q62 q197 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1)))
                    (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q59)
                  have q238 := Oom.fuse_cancel _ _ _ _ _ _ q86 q197 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q240 := Oom.fuse_pos _ _ _ _ _ _ q239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q237)
                  have q241 := Oom.fuse_left _ _ _ _ _ _ q62 q197 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q242 := Oom.fuse_cancel _ _ _ _ _ _ q241 q173 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q244 := Oom.fuse_neg _ _ _ _ _ _ q243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q240
                  have q245 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q173 (Oom.dot (Int.ofNat 1) q197 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q195)) q244
                  have q246 := Oom.fuse_left _ _ _ _ _ _ q159 (Oom.L (Nat.card q2.D)) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 q173 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q249 := Oom.fuse_pos _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q184 (Oom.FM.Forward.toHolds _ _ q245)
                  have q250 := Oom.fuse_neg _ _ _ _ _ _ q180 rfl rfl rfl false false q249
                  have q251 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                  have q252 := Oom.fuse_right _ _ _ _ _ _ q251 (Oom.L (Job.base q2)) (Int.ofNat 2) (Int.negSucc 0) rfl
                  have q253 := Oom.fuse_cancel _ _ _ _ _ _ q252 q172 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
                  have q255 := Oom.fuse_neg _ _ _ _ _ _ q254 rfl rfl rfl false false q131
                  have q256 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q176 q250 q255)
                  have q257 := Oom.fuse_cancel _ _ _ _ _ _ q31 q172 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q259 := Oom.fuse_pos _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q256
                  have q260 := @Finite.of_fintype q2.D q2.finite
                  let q261 := @Oom.L (@Finset.sum q2.D ℕ _ (@Finset.univ q2.D (Fintype.ofFinite q2.D)) (fun i_1 => width (Bool → Fin ((E.T.req i).width i_1) → Bool)))
                  have q262 := Oom.fuse_left _ _ _ _ _ _ q24 q172 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q263 := Oom.fuse_cancel _ _ _ _ _ _ q262 q261 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q265 := Oom.fuse_neg _ _ _ _ _ _ q264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q259
                  have q266 := @Oom.sum_bound q2.D (Fintype.ofFinite q2.D) (fun i_1 => width (Bool → Fin ((E.T.req i).width i_1) → Bool))
                  have q267 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q261 (Oom.dot (Int.ofNat 1) q172 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q266) q265
                  have q268 := Oom.fuse_cancel _ _ _ _ _ _ q31 q261 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q270 := Oom.fuse_pos _ _ _ _ _ _ q269 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q267)
                  let q271 := Oom.L (tally fun i_1 => width (Bool → Fin ((E.T.req i).width i_1) → Bool))
                  have q272 := Oom.fuse_left _ _ _ _ _ _ q24 q261 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q273 := Oom.fuse_cancel _ _ _ _ _ _ q272 q271 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q275 := Oom.fuse_neg _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q270
                  have q276 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q271 (Oom.dot (Int.ofNat 1) q261 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q275
                  have q277 := Oom.fuse_cancel _ _ _ _ _ _ q31 q271 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q279 := Oom.fuse_pos _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q276)
                  let q280 := Oom.L q167
                  have q281 := Oom.fuse_left _ _ _ _ _ _ q24 q271 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 q280 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q284 := Oom.fuse_neg _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q279
                  have q285 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q280 (Oom.dot (Int.ofNat 1) q271 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q167 _ (@Oom.eq_le q167 _ (@width_pi _ _ _
                    (@Finite.of_fintype q2.D q2.finite) q15))) q284
                  have q286 := Oom.fuse_cancel _ _ _ _ _ _ q31 q280 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q288 := Oom.fuse_pos _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q285)
                  let q289 := Oom.L (q167 + q168)
                  have q290 := Oom.fuse_left _ _ _ _ _ _ q24 q280 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 q289 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q293 := Oom.fuse_neg _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q288
                  let q295 := width (Fin q5 → Bool)
                  let q296 := Oom.L (Nat.card q4.A * peak fun (i : q4.A) => q295)
                  let q297 := Oom.L (peak fun (i : q4.A) => q295)
                  have q300 := fun (q294 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q296 (Oom.dot (Int.ofNat 1) q297 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card q4.A)) Oom.dotZ))))) (q298 : Oom.Miss false (Oom.dot
                    (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q296 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q296 _ _ _
                    (@Oom.Order.step _ _ _ q297 _ _ rfl) rfl) q294) q298
                  have q301 := Oom.fuse_left _ _ _ _ _ _ q24 (Oom.L (Nat.card q4.A)) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q302 := Oom.fuse_left _ _ _ _ _ _ q301 q297 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                  have q303 := Oom.fuse_cancel _ _ _ _ _ _ q302 q296 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q305 := Oom.fuse_cancel _ _ _ _ _ _ q86 (Oom.L (Nat.card q4.A)) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q306 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q307 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card q4.A)) (Oom.dot (Int.ofNat 1) (Oom.L (Job.base q2)) Oom.dotZ))) (Oom.Laws.L_leRow _ _ (baseA E))
                  have q308 := Oom.fuse_pos _ _ _ _ _ _ q306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q307
                  have q310 := Oom.Laws.L_leRow _ _ (peak_le (fun (q309 : q4.A) => Nat.le_refl q295))
                  have q311 := @width_pi _ _ _ (@Finite.of_fintype (Fin q5) (Fin.fintype q5)) (fun (q18 : Fin q5) => instFinitePinBool)
                  have q312 := @Finite.of_fintype (Fin q5) (Fin.fintype q5)
                  have q313 := @Eq.refl ℕ (@Finset.sum (Fin q5) ℕ _ (@Finset.univ (Fin q5) (Fintype.ofFinite (Fin q5))) (fun i => width Bool))
                  have q314 := Oom.eq_le (tally fun (i : Fin q5) => width Bool) _ q313
                  let q316 := Oom.L (Nat.card (Fin q5) * peak fun (i : Fin q5) => width Bool)
                  have q319 := fun (q315 : Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q316 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (peak fun (i : Fin q5) => width Bool)) (Oom.dot (Int.ofNat
                    (nat_lit 1)) (Oom.L (Nat.card (Fin q5))) Oom.dotZ))))) (q317 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q316 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl)
                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q316 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q315) q317
                  have q320 := Oom.fuse_left _ _ _ _ _ _ q62 (Oom.L (Nat.card (Fin q5))) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q321 := Oom.fuse_left _ _ _ _ _ _ q320 (Oom.L (peak fun (i : Fin q5) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                  have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q316 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q324 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q5))
                  have q325 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.L (Nat.card (Fin q5))) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q326 := Oom.fuse_both _ _ _ _ _ _ q325 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q327 := Oom.fuse_neg _ _ _ _ _ _ q326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q90
                  have q328 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin q5))) q95))) _ q324 q327
                  have q329 := Oom.fuse_cancel _ _ _ _ _ _ q86 (Oom.L (Nat.card (Fin q5))) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q331 := Oom.fuse_pos _ _ _ _ _ _ q330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q328)
                  have q333 := peak_le (fun (q332 : Fin q5) => Nat.le_refl (width Bool))
                  have q334 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.L (peak fun (i : Fin q5) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q336 := Oom.fuse_neg _ _ _ _ _ _ q335 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q120
                  have q337 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin q5) => width Bool)) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
                    (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q333) q336
                  have q338 := Oom.fuse_left _ _ _ _ _ _ q81 (Oom.L (Nat.card (Fin q5))) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q339 := Oom.fuse_cancel _ _ _ _ _ _ q338 (Oom.L (peak fun (i : Fin q5) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q340 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q341 := Oom.fuse_pos _ _ _ _ _ _ q340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q331 (Oom.FM.Forward.toHolds _ _ q337)
                  have q342 := Oom.fuse_neg _ _ _ _ _ _ q323 rfl rfl rfl false false q341
                  have q343 := Oom.FM.Forward.lift2 _ _ _ q319 q342 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q62 q316 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
                    (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q131)
                  have q344 := Oom.fuse_cancel _ _ _ _ _ _ q86 q316 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q345 := Oom.fuse_both _ _ _ _ _ _ q344 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q346 := Oom.fuse_pos _ _ _ _ _ _ q345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q343)
                  have q347 := Oom.fuse_left _ _ _ _ _ _ q62 q316 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 (@Oom.L (@Finset.sum (Fin q5) ℕ _ (@Finset.univ (Fin q5) (Fintype.ofFinite (Fin q5))) (fun i => width Bool))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q350 := Oom.fuse_neg _ _ _ _ _ _ q349 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q346
                  have q351 := @Oom.sum_bound (Fin q5) (Fintype.ofFinite (Fin q5)) (fun i => width Bool)
                  have q352 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin q5) ℕ _ (@Finset.univ (Fin q5) (Fintype.ofFinite (Fin q5))) (fun i => width Bool)))
                    (Oom.dot (Int.ofNat 1) q316 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q351) q350
                  have q353 := Oom.fuse_cancel _ _ _ _ _ _ q86 (@Oom.L (@Finset.sum (Fin q5) ℕ _ (@Finset.univ (Fin q5) (Fintype.ofFinite (Fin q5))) (fun i => width Bool))) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q355 := Oom.fuse_pos _ _ _ _ _ _ q354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q352)
                  have q356 := Oom.fuse_left _ _ _ _ _ _ q62 (@Oom.L (@Finset.sum (Fin q5) ℕ _ (@Finset.univ (Fin q5) (Fintype.ofFinite (Fin q5))) (fun i => width Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 (Oom.L (tally fun (i : Fin q5) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q359 := Oom.fuse_neg _ _ _ _ _ _ q358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q355
                  have q360 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Fin q5) => width Bool)) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin q5) ℕ _
                    (@Finset.univ (Fin q5) (Fintype.ofFinite (Fin q5))) (fun i => width Bool))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q314) q359
                  have q361 := Oom.fuse_cancel _ _ _ _ _ _ q86 (Oom.L (tally fun (i : Fin q5) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q363 := Oom.fuse_pos _ _ _ _ _ _ q362 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q360)
                  have q364 := Oom.fuse_left _ _ _ _ _ _ q62 (Oom.L (tally fun (i : Fin q5) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q365 := Oom.fuse_cancel _ _ _ _ _ _ q364 (Oom.L q295) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q367 := Oom.fuse_neg _ _ _ _ _ _ q366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q363
                  have q368 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L q295) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (tally fun (i : Fin q5) =>
                    width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q311)) q367
                  have q369 := Oom.fuse_cancel _ _ _ _ _ _ q86 (Oom.L q295) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q371 := Oom.fuse_pos _ _ _ _ _ _ q370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q368)
                  have q372 := Oom.fuse_left _ _ _ _ _ _ q62 (Oom.L q295) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q373 := Oom.fuse_cancel _ _ _ _ _ _ q372 q297 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q375 := Oom.fuse_neg _ _ _ _ _ _ q374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q371
                  have q376 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q297 (Oom.dot (Int.ofNat 1) (Oom.L q295) Oom.dotZ)))) _ q310 q375
                  have q377 := Oom.fuse_left _ _ _ _ _ _ q159 (Oom.L (Nat.card q4.A)) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q378 := Oom.fuse_cancel _ _ _ _ _ _ q377 q297 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q380 := Oom.fuse_pos _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q308 (Oom.FM.Forward.toHolds _ _ q376)
                  have q381 := Oom.fuse_neg _ _ _ _ _ _ q304 rfl rfl rfl false false q380
                  have q382 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1041)
                  have q383 := Oom.fuse_cancel _ _ _ _ _ _ q382 (Oom.L (Job.base q2)) (Int.negSucc 1) (Int.ofNat 1) rfl
                  have q384 := Oom.fuse_both _ _ _ _ _ _ q383 Oom.dotU (Int.negSucc 0) (Int.negSucc 519) (Int.negSucc 0) rfl
                  have q385 := Oom.fuse_pos _ _ _ _ _ _ q384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
                  have q386 := Oom.fuse_cancel _ _ _ _ _ _ q24 q296 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q388 := Oom.fuse_neg _ _ _ _ _ _ q387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q385
                  have q389 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q300 q381 q388)
                  have q390 := Oom.fuse_cancel _ _ _ _ _ _ q31 q296 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q391 := Oom.fuse_both _ _ _ _ _ _ q390 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q392 := Oom.fuse_pos _ _ _ _ _ _ q391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q389
                  have q393 := @Finite.of_fintype q4.A q4.finA
                  let q394 := @Oom.L (@Finset.sum q4.A ℕ _ (@Finset.univ q4.A (Fintype.ofFinite q4.A)) (fun i => q295))
                  have q395 := Oom.fuse_left _ _ _ _ _ _ q24 q296 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q396 := Oom.fuse_cancel _ _ _ _ _ _ q395 q394 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q398 := Oom.fuse_neg _ _ _ _ _ _ q397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q392
                  have q399 := @Oom.sum_bound q4.A (Fintype.ofFinite q4.A) (fun i => q295)
                  have q400 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q394 (Oom.dot (Int.ofNat 1) q296 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q399) q398
                  have q401 := Oom.fuse_cancel _ _ _ _ _ _ q31 q394 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q402 := Oom.fuse_both _ _ _ _ _ _ q401 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q403 := Oom.fuse_pos _ _ _ _ _ _ q402 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q400)
                  let q404 := Oom.L (tally fun (i : q4.A) => q295)
                  have q405 := Oom.fuse_left _ _ _ _ _ _ q24 q394 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q406 := Oom.fuse_cancel _ _ _ _ _ _ q405 q404 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q408 := Oom.fuse_neg _ _ _ _ _ _ q407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q403
                  have q409 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q404 (Oom.dot (Int.ofNat 1) q394 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q408
                  have q410 := Oom.fuse_cancel _ _ _ _ _ _ q31 q404 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q412 := Oom.fuse_pos _ _ _ _ _ _ q411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q409)
                  let q413 := Oom.L q168
                  have q414 := Oom.fuse_left _ _ _ _ _ _ q24 q404 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 q413 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q417 := Oom.fuse_neg _ _ _ _ _ _ q416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q412
                  have q418 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q413 (Oom.dot (Int.ofNat 1) q404 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q168 _ (@Oom.eq_le q168 _ (@width_pi _ _ _
                    (@Finite.of_fintype q4.A q4.finA) (fun (q17 : q4.A) => q19)))) q417
                  have q419 := Oom.fuse_cancel _ _ _ _ _ _ q31 q413 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q421 := Oom.fuse_pos _ _ _ _ _ _ q420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q418)
                  have q422 := Oom.fuse_left _ _ _ _ _ _ q24 q413 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q289 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q425 := Oom.fuse_neg _ _ _ _ _ _ q424 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q421
                  have q426 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q289 (Oom.dot (Int.ofNat 1) q280 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                    (Int.negSucc 0) q289 (Oom.dot (Int.ofNat 1) q413 Oom.dotZ)))) _ (And.left q169) q293 q425
                  have q427 := Oom.fuse_cancel _ _ _ _ _ _ q31 q289 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q428 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q429 := Oom.fuse_pos _ _ _ _ _ _ q428 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q426)
                  let q430 := Oom.L q25
                  have q431 := Oom.fuse_left _ _ _ _ _ _ q24 q289 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q432 := Oom.fuse_cancel _ _ _ _ _ _ q431 q430 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                  have q434 := Oom.fuse_neg _ _ _ _ _ _ q433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q429
                  have q435 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q430 (Oom.dot (Int.ofNat 1) q289 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q25 _ (@Oom.eq_le q25 _
                    (@width_prod _ _ _ _ q16 q20))) q434
                  have q436 := Oom.fuse_cancel _ _ _ _ _ _ q31 q430 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q438 := Oom.fuse_pos _ _ _ _ _ _ q437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q435)
                  have q439 := Oom.fuse_left _ _ _ _ _ _ q24 q430 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q440 := Oom.fuse_cancel _ _ _ _ _ _ q439 q26 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q441 := Oom.fuse_both _ _ _ _ _ _ q440 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                  have q442 := Oom.fuse_neg _ _ _ _ _ _ q441 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q438
                  have q443 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q26 (Oom.dot (Int.ofNat 1) q61 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                    (Int.negSucc 0) q26 (Oom.dot (Int.ofNat 1) q430 Oom.dotZ)))) _ (And.left q34) q166 q442
                  have q444 := Oom.fuse_pos _ _ _ _ _ _ q33 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q443)
                  have q445 := Oom.fuse_neg _ _ _ _ _ _ q29 rfl rfl rfl false false q444
                  have q446 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 2077)
                  have q447 := Oom.fuse_cancel _ _ _ _ _ _ q446 (Oom.L (Job.base q2)) (Int.negSucc 3) (Int.ofNat 1) rfl
                  have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.ofNat 3) (Int.negSucc 519) (Int.negSucc 0) rfl
                  have q449 := Oom.fuse_pos _ _ _ _ _ _ q448 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
                  have q453 := Oom.fuse_right _ _ _ _ _ _ q23 (Oom.L (Job.base q2)) (Int.negSucc 5) (Int.ofNat 6) rfl
                  have q454 := Oom.fuse_left _ _ _ _ _ _ q453 (Oom.L (Job.base q2 ^ 6) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q455 := Oom.fuse_cancel _ _ _ _ _ _ q454 q22 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q456 := Oom.fuse_both _ _ _ _ _ _ q455 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q457 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L (Job.base q2)) (Int.ofNat 6) (Int.negSucc 5) rfl
                  have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 (Oom.L (Job.base q2 ^ 6) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q460 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (Job.base q2 ^ 6 :)) _ (@Eq.refl ℕ 6) (@Eq.refl Bool true)
                  have q461 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Job.base q2 ^ 6)) (Oom.dot (Int.negSucc 5) (Oom.L (Job.base q2)) Oom.dotZ)) :) q460
                  have q462 := Oom.fuse_pos _ _ _ _ _ _ q459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q461
                  have q463 := Oom.fuse_neg _ _ _ _ _ _ q456 rfl rfl rfl true true q462
                  have q465 := Oom.fuse_both _ _ _ _ _ _ q30 (Oom.L (Job.base q2)) (Int.ofNat 2) (Int.negSucc 5) (Int.negSucc 3) rfl
                  have q466 := Oom.fuse_cancel _ _ _ _ _ _ q465 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q467 := Oom.fuse_both _ _ _ _ _ _ q466 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                  have q470 := fun (q1 : (Nat.lt (Job.base q2 ^ 6) q6 :)) => have q452 := (fun (q450 : (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q22 (Oom.dot (Int.negSucc 0) (Oom.L
                    (Job.base q2 ^ 6)) Oom.dotZ))) :)) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q22 _ _ rfl) q450) :); have q464 := (Oom.FM.Forward.toHolds _ _
                    (Oom.FM.Forward.lift1 _ _ q452 q463) :); have q468 := (Oom.fuse_pos _ _ _ _ _ _ q467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q449 q464 :);
                    (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.ofNat 1) q26 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q21)) q445 q468 :)
                  exact Nat.le_of_not_gt q470)) (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := Job.base E.toJob ^ 6
                                                     have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                     have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L (width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                     have q8 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                     have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                     have q10 := Oom.fuse_pos _ _ _ _ _ _ q9 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 rfl))
                                                     have q11 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl false false q10
                                                     have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3119)
                                                     have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (width SignType)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 1) (Int.negSucc 3119) (Int.negSucc 0) rfl
                                                     have q18 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 6) (@Eq.refl Bool true)
                                                     have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 6)
                                                     have q20 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L (Job.base E.toJob)) (Int.negSucc 5) (Int.negSucc 0) rfl
                                                     have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0) (Int.negSucc 3119) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 3120))
                                                     have q25 := fun (q23 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Job.base E.toJob)) (Oom.dot (Int.negSucc 0) (Oom.L
                                                       (2 ^ shield 520)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Job.base_large E.toJob) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q23)
                                                     have q26 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 520 :))
                                                     have q27 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 519) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 520)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 520)))
                                                     have q28 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V (shield 520)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                     have q30 := Oom.fuse_pos _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q27
                                                     have q31 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (shield 520)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 (Oom.L (2 ^ shield 520) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                                     have q34 := Oom.fuse_neg _ _ _ _ _ _ q33 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q30
                                                     have q35 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 520)) (Oom.dot (Int.negSucc 0) (Oom.V
                                                       (shield 520)) Oom.dotZ))) :) _ q26 q34
                                                     have q36 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                     have q38 := Oom.fuse_pos _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q35)
                                                     have q39 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (Job.base E.toJob)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                                     have q42 := Oom.fuse_neg _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q38
                                                     have q43 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q25 q42)
                                                     have q44 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L (Job.base E.toJob)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                     have q46 := Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q43
                                                     have q47 := Oom.fuse_neg _ _ _ _ _ _ q22 rfl rfl rfl false false q46
                                                     have q48 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 5) (Oom.L
                                                       (Job.base E.toJob)) Oom.dotZ)))) _ q18 q47
                                                     have q49 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 3120) (Int.negSucc 3119) (Int.ofNat 0) rfl
                                                     have q51 := Oom.fuse_pos _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q48)
                                                     have q52 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L (width SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.negSucc 3119) (Int.ofNat 3120) (@Eq.refl ℤ (Int.ofNat 3120))
                                                     have q55 := Oom.fuse_neg _ _ _ _ _ _ q54 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q51
                                                     have q59 := fun (q1 : Nat.lt q2 (width SignType)) => have q17 := (fun (q15 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (width SignType)) (Oom.dot
                                                       (Int.negSucc 0) (Oom.L q2) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q15) :);
                                                       have q56 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q17 q55) :); have q57 := (Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl false _ (Oom.miss_neg true
                                                       (Int.negSucc 0) rfl) q56 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width SignType)) (Oom.dot (Int.ofNat 1)
                                                                                       (Oom.L 2) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_sign)) q11 q57 :)
                                                     exact Nat.le_of_not_gt q59))


lemma code_wire : Gates E.code (E.X * E.Y ^ 10) := by
  have payload_wire (a : E.M.A) :
      Gates (fun t : E.Tag => E.head a + E.payload t a) (E.X * E.Y ^ 7) := by
    unfold payload
    (suffices q0 : OfNat.ofNat (nat_lit 0) + (∑ i : E.T.I, (OfNat.ofNat (nat_lit 0) + Y E ^ OfNat.ofNat (nat_lit 4) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + Finset.card (α := E.T.I) Finset.univ * (OfNat.ofNat
       (nat_lit 16) * span fun (s : Tag E) => ∑ i : E.T.I, ((info E i (s i)).width a).val)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : Tag E) => head E a) (span fun (s : Tag E) => ∑ i : E.T.I, ((info E i
       (s i)).width a).val) ≤ X E * Y E ^ OfNat.ofNat (nat_lit 7) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q5 := fun (q1 : E.T.I) => have q2 := (@Finite.of_fintype (Fin (len E q1)) (Fin.fintype (len E q1)) :); (@Pi.finite _ _ q2 (fun (q3 : Fin (len E q1)) => Bool.instFinite) :)
        have q6 := @Pi.finite _ _ (@Finite.of_fintype E.T.I E.T.finite) q5
        have q7 := @Cost.const (Tag E) ℕ instBusNat (Deck.own (Tag E)) (head E a)
        have q12 := fun (q8 : E.T.I) => have q9 := (@Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (Tag E) instBusForall) q8 :); have q10 := (Cost.map (Cost.map q9 (info_wire E q8)) (Key.bus_proj_width E.M.A E.s E.s) :);
          (Cost.map (Cost.eval q10 a) (@Gates.fin_val (E.s + 1)) :)
        have q13 := @Cost.addNat _ _ _ _ _ _ q6 q7 (@Cost.sumNat _ _ _ q6 _ _ Finset.univ q12)
        exact Cost.le q13 q0)); (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := Y E ^ 7
                                 let q3 := 0 + Y E ^ 4 + 0
                                 let q4 := q3 + 0
                                 let q5 := ∑ i : E.T.I, q4
                                 let q6 := E.s
                                 let q7 := q6 + 1
                                 let q8 := span fun (s : (i : E.T.I) → Fin (len E i) → Bool) => ∑ i : E.T.I, ((info E i (s i)).width a).val
                                 let q9 := 16 * q8
                                 let q10 := Finset.card (α := E.T.I) Finset.univ * q9
                                 let q11 := q5 + q10
                                 let q12 := 0 + q11
                                 let q13 := span fun (s : (i : E.T.I) → Fin (len E i) → Bool) => head E a
                                 let q14 := max q13 q8
                                 let q15 := 16 * q14
                                 let q16 := q12 + q15
                                 have q17 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q16))
                                 have q18 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                 let q19 := Oom.L (Y E)
                                 have q20 := Oom.fuse_right _ _ _ _ _ _ q18 q19 (Int.ofNat 4) (Int.negSucc 3) rfl
                                 let q21 := Oom.L (X E)
                                 have q22 := Oom.fuse_right _ _ _ _ _ _ q20 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 let q23 := Oom.L q12
                                 have q24 := Oom.fuse_left _ _ _ _ _ _ q22 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q25 := Oom.L q16
                                 have q26 := Oom.fuse_cancel _ _ _ _ _ _ q24 q25 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
                                 have q28 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                 have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q19 (Int.negSucc 3) (Int.ofNat 4) rfl
                                 have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q23 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q33 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q12))
                                 have q34 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
                                 let q36 := Nat.card E.T.I
                                 let q37 := peak fun (i : E.T.I) => q4
                                 let q38 := Oom.L (q36 * q37)
                                 let q39 := Oom.L q37
                                 have q42 := fun (q35 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.ofNat 1) q39 (Oom.dot (Int.ofNat 1) (Oom.L q36) Oom.dotZ))))) (q40 : Oom.Miss false (Oom.dot
                                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q36 q37 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q38 _ _ _
                                   (@Oom.Order.step _ _ _ q39 _ _ rfl) rfl) q35) q40
                                 have q43 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L q36) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q44 := Oom.fuse_left _ _ _ _ _ _ q43 q39 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q38 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q47 := Oom.fuse_left _ _ _ _ _ _ q29 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q48 := Oom.fuse_left _ _ _ _ _ _ q47 (Oom.L q36) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q39 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q51 := Oom.fuse_right _ _ _ _ _ _ q18 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q52 := Oom.fuse_left _ _ _ _ _ _ q51 (Oom.L E.w) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L q36) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q55 := Oom.fuse_cancel _ _ _ _ _ _ q28 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 (Oom.L E.w) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q58 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L E.w) (Oom.dot (Int.ofNat 1) q21 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (hw E))
                                 have q59 := Oom.fuse_pos _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q58
                                 have q60 := Oom.fuse_neg _ _ _ _ _ _ q54 rfl rfl rfl false false q59
                                 have q61 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q36) (Oom.dot (Int.ofNat 1) (Oom.L E.w) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (size E)) q60
                                 have q62 := Oom.fuse_cancel _ _ _ _ _ _ q55 (Oom.L q36) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q64 := Oom.fuse_pos _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q61)
                                 have q66 := Oom.Laws.L_leRow _ _ (peak_le (fun (q65 : E.T.I) => Nat.le_refl q4))
                                 have q67 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                                 have q68 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                                 have q69 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + Y E ^ 4 :))
                                 have q70 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (Y E ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                 have q71 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 2001)
                                 have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 q19 (Int.negSucc 3) (Int.ofNat 1) rfl
                                 have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q76 := fun (q74 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 500)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (power E)
                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q19 _ _ rfl) q74)
                                 have q77 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 500 :))
                                 have q78 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 499) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 500)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 500)))
                                 have q79 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.V (shield 500)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
                                 have q81 := Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q78
                                 have q82 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.V (shield 500)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 (Oom.L (2 ^ shield 500) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                                 have q85 := Oom.fuse_neg _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q81
                                 have q86 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 500)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 500)) Oom.dotZ))) :) _ q77 q85
                                 have q87 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
                                 have q89 := Oom.fuse_pos _ _ _ _ _ _ q88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q86)
                                 have q90 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                                 have q93 := Oom.fuse_neg _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q89
                                 have q94 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q76 q93)
                                 have q95 := Oom.fuse_pos _ _ _ _ _ _ q73 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q94
                                 let q96 := Oom.L (Y E ^ 4)
                                 have q97 := Oom.fuse_cancel _ _ _ _ _ _ q20 q96 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q99 := Oom.fuse_neg _ _ _ _ _ _ q98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q95
                                 let q100 := Oom.dot (Int.ofNat 4) q19 Oom.dotZ
                                 have q101 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q96 q100))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q96 Oom.dotZ))) _ q70 (@Oom.FM.Forward.trivialImp _) q99
                                 have q102 := Oom.fuse_cancel _ _ _ _ _ _ q29 q96 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q104 := Oom.fuse_pos _ _ _ _ _ _ q103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q101)
                                 have q105 := Oom.fuse_left _ _ _ _ _ _ q20 q96 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q106 := Oom.L (0 + Y E ^ 4)
                                 have q107 := Oom.fuse_cancel _ _ _ _ _ _ q105 q106 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q109 := Oom.fuse_neg _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q104
                                 have q110 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q112 := Oom.fuse_pos _ _ _ _ _ _ q111 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                 have q113 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q106 q100))) _ q112
                                 have q114 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q106 (Oom.dot (Int.ofNat 1) q96 Oom.dotZ)))) _ _ (And.right (And.right q69)) q109 q113
                                 have q115 := Oom.fuse_cancel _ _ _ _ _ _ q29 q106 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q117 := Oom.fuse_pos _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q114)
                                 have q118 := Oom.fuse_left _ _ _ _ _ _ q20 q106 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q119 := Oom.L q3
                                 have q120 := Oom.fuse_cancel _ _ _ _ _ _ q118 q119 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q122 := Oom.fuse_neg _ _ _ _ _ _ q121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q117
                                 have q123 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q119 (Oom.dot (Int.ofNat 1) q106 Oom.dotZ)))) _ _ (And.left q68) q122
                                   (@Oom.FM.Forward.constImp _ _ q112)
                                 have q124 := Oom.fuse_cancel _ _ _ _ _ _ q29 q119 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q126 := Oom.fuse_pos _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q123)
                                 have q127 := Oom.fuse_left _ _ _ _ _ _ q20 q119 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q128 := Oom.L q4
                                 have q129 := Oom.fuse_cancel _ _ _ _ _ _ q127 q128 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q131 := Oom.fuse_neg _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q126
                                 have q132 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q128 (Oom.dot (Int.ofNat 1) q119 Oom.dotZ)))) _ _ (And.left q67) q131
                                   (@Oom.FM.Forward.constImp _ _ q112)
                                 have q133 := Oom.fuse_cancel _ _ _ _ _ _ q29 q128 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q135 := Oom.fuse_pos _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q132)
                                 have q136 := Oom.fuse_left _ _ _ _ _ _ q20 q128 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q39 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q139 := Oom.fuse_neg _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q135
                                 have q140 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q39 (Oom.dot (Int.ofNat 1) q128 Oom.dotZ)))) _ q66 q139
                                 have q141 := Oom.fuse_pos _ _ _ _ _ _ q50 rfl rfl rfl true _ q64 (Oom.FM.Forward.toHolds _ _ q140)
                                 have q142 := Oom.fuse_neg _ _ _ _ _ _ q46 rfl rfl rfl false false q141
                                 have q143 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 2501)
                                 have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q19 (Int.negSucc 4) (Int.ofNat 1) rfl
                                 have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q146 := Oom.fuse_pos _ _ _ _ _ _ q145 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q94
                                 have q149 := fun (q147 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.negSucc 0) q19 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (higher E) (@Oom.Order.restore _ _ _ _
                                   (@Oom.Order.step _ _ q19 q21 _ _ rfl) q147)
                                 have q150 := Oom.fuse_both _ _ _ _ _ _ q28 q19 (Int.negSucc 3) (Int.negSucc 0) (Int.negSucc 4) rfl
                                 have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q153 := Oom.fuse_pos _ _ _ _ _ _ q152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q146 (Oom.FM.Forward.toHolds _ _ q149)
                                 have q154 := Oom.fuse_cancel _ _ _ _ _ _ q22 q38 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q156 := Oom.fuse_neg _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q153
                                 have q157 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q42 q142 q156)
                                 have q158 := Oom.fuse_cancel _ _ _ _ _ _ q30 q38 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q160 := Oom.fuse_pos _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q157
                                 let q161 := Oom.L q5
                                 have q162 := Oom.fuse_left _ _ _ _ _ _ q22 q38 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 q161 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q165 := Oom.fuse_neg _ _ _ _ _ _ q164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q160
                                 have q166 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q161 (Oom.dot (Int.ofNat 1) q38 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q5 _ (@Oom.sum_bound _ _ _)) q165
                                 have q167 := Oom.fuse_cancel _ _ _ _ _ _ q30 q161 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q169 := Oom.fuse_pos _ _ _ _ _ _ q168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q166)
                                 let q170 := Oom.L q11
                                 have q171 := Oom.fuse_left _ _ _ _ _ _ q22 q161 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 q170 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q174 := Oom.fuse_neg _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q169
                                 have q175 := Oom.fuse_both _ _ _ _ _ _ q28 q19 (Int.negSucc 3) (Int.ofNat 1) (Int.negSucc 2) rfl
                                 have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 let q177 := Oom.L q10
                                 have q178 := Oom.fuse_cancel _ _ _ _ _ _ q176 q177 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                 have q180 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1493)
                                 have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 q19 (Int.negSucc 2) (Int.ofNat 1) rfl
                                 have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 7) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q183 := Oom.fuse_pos _ _ _ _ _ _ q182 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q94
                                 let q185 := Oom.L q9
                                 have q188 := fun (q184 : Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q177 (Oom.dot (Int.ofNat (nat_lit 1)) q185 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
                                   (Finset.card (α := E.T.I) Finset.univ)) Oom.dotZ))))) (q186 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q177 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _
                                   (@Eq.refl ℕ q10)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q177 _ _ _ (@Oom.Order.step _ _ _ q185 _ _ rfl) rfl) q184) q186
                                 have q189 := Oom.fuse_right _ _ _ _ _ _ q18 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q190 := Oom.fuse_right _ _ _ _ _ _ q189 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q191 := Oom.fuse_left _ _ _ _ _ _ q190 (Oom.L (Finset.card (α := E.T.I) Finset.univ)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q192 := Oom.fuse_left _ _ _ _ _ _ q191 q185 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q193 := Oom.fuse_cancel _ _ _ _ _ _ q192 q177 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) rfl
                                 have q195 := Oom.fuse_cancel _ _ _ _ _ _ q28 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q196 := Oom.fuse_left _ _ _ _ _ _ q195 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q197 := Oom.fuse_left _ _ _ _ _ _ q196 (Oom.L (Finset.card (α := E.T.I) Finset.univ)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q185 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                 have q200 := Oom.eq_le _ _ (@Finset.card_univ E.T.I E.T.finite)
                                 have q201 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Oom.fcard E.T.I E.T.finite))
                                 have q202 := Oom.fuse_left _ _ _ _ _ _ q51 (Oom.L q36) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 (Oom.L (Fintype.card E.T.I)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q205 := Oom.fuse_neg _ _ _ _ _ _ q204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q64
                                 have q206 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Fintype.card E.T.I)) (Oom.dot (Int.ofNat 1) (Oom.L q36) Oom.dotZ)))) _ q201 q205
                                 have q207 := Oom.fuse_cancel _ _ _ _ _ _ q55 (Oom.L (Fintype.card E.T.I)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q209 := Oom.fuse_pos _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q206)
                                 have q210 := Oom.fuse_left _ _ _ _ _ _ q51 (Oom.L (Fintype.card E.T.I)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.L (Finset.card (α := E.T.I) Finset.univ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q213 := Oom.fuse_neg _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q209
                                 have q214 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (Finset.card (α := E.T.I) Finset.univ)) (Oom.dot (Int.ofNat (nat_lit 1))
                                   (Oom.L (Fintype.card E.T.I)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q200) q213
                                 have q215 := Oom.fuse_cancel _ _ _ _ _ _ q55 (Oom.L (Finset.card (α := E.T.I) Finset.univ)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q217 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q214)
                                 let q219 := Oom.L q8
                                 have q222 := fun (q218 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q185 (Oom.dot (Int.ofNat 1) q219 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ))))) (q220 : Oom.Miss false
                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q185 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q9)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q185 _ _ _
                                   (@Oom.Order.step _ _ _ q219 _ _ rfl) rfl) q218) q220
                                 have q223 := Oom.fuse_left _ _ _ _ _ _ q189 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q224 := Oom.fuse_left _ _ _ _ _ _ q223 q219 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q225 := Oom.fuse_cancel _ _ _ _ _ _ q224 q185 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                 let q227 := peak fun (s : (i : E.T.I) → Fin (len E i) → Bool) => ∑ i : E.T.I, ((info E i (s i)).width a).val
                                 let q228 := Nat.clog 2 q227
                                 let q229 := max q228 (Nat.clog 2 1)
                                 have q230 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q229 + 1)))
                                 have q238 := fun (q231 : (i : E.T.I) → Fin (len E i) → Bool) => have q232 := (@Oom.sum_bound E.T.I E.T.finite (fun i => ((info E i (q231 i)).width a).val) :); have q236 := (fun (q233 : E.T.I) =>
                                   have q234 := (@Oom.fin_lt q7 ((info E q233 (q231 q233)).width a) :); (Nat.le_trans (Nat.le_of_lt q234) (Nat.le_refl q7) :) :); have q237 := (Oom.Push.mul _ _ _ _ (Nat.le_refl q36) (peak_le q236) :);
                                   (Nat.le_trans q232 q237 :)
                                 have q239 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q238))
                                 let q240 := Nat.clog 2 q36
                                 let q241 := Nat.clog 2 q7
                                 have q242 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q240 + q241))
                                 have q243 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (size E))
                                 have q244 := Oom.fuse_cancel _ _ _ _ _ _ q195 (Oom.L (Nat.clog 2 (X E))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q246 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (X E))) (Oom.dot (Int.ofNat 1) q19 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (logX E))
                                 have q247 := Oom.fuse_pos _ _ _ _ _ _ q245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q246
                                 have q248 := Oom.fuse_left _ _ _ _ _ _ q189 (Oom.L (Nat.clog 2 (X E))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q249 := Oom.fuse_cancel _ _ _ _ _ _ q248 (Oom.L (Nat.clog 2 E.w)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q251 := Oom.fuse_neg _ _ _ _ _ _ q250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q247
                                 have q252 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 E.w)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (X E))) Oom.dotZ)))) _
                                   (Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (hw E))) q251
                                 have q253 := Oom.fuse_cancel _ _ _ _ _ _ q195 (Oom.L (Nat.clog 2 E.w)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q255 := Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q252)
                                 have q256 := Oom.fuse_left _ _ _ _ _ _ q189 (Oom.L (Nat.clog 2 E.w)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 (Oom.L q240) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q259 := Oom.fuse_neg _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q255
                                 let q260 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 E.w)) Oom.dotZ
                                 have q261 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q240) q260))) _ q243 q259
                                 have q262 := Oom.fuse_cancel _ _ _ _ _ _ q195 (Oom.L q240) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q264 := Oom.fuse_pos _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q261)
                                 have q265 := Oom.fuse_left _ _ _ _ _ _ q189 (Oom.L q240) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q266 := Oom.L (q240 + q241)
                                 have q267 := Oom.fuse_cancel _ _ _ _ _ _ q265 q266 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q269 := Oom.fuse_neg _ _ _ _ _ _ q268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q264
                                 let q270 := Nat.clog 2 q6
                                 let q271 := max q270 (Nat.clog 2 1)
                                 have q272 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q271 + 1)))
                                 have q273 := Oom.fuse_cancel _ _ _ _ _ _ q195 (Oom.L (Job.base E.toJob)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q275 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Job.base E.toJob)) (Oom.dot (Int.ofNat 1) q19 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (cover E))
                                 have q276 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q275
                                 have q277 := Oom.fuse_left _ _ _ _ _ _ q189 (Oom.L (Job.base E.toJob)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 (Oom.L q6) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q280 := Oom.fuse_neg _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q276
                                 have q281 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q6) (Oom.dot (Int.ofNat 1) (Oom.L (Job.base E.toJob)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                   (bases E)) q280
                                 have q282 := Oom.fuse_cancel _ _ _ _ _ _ q195 (Oom.L q6) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q284 := Oom.fuse_pos _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q281)
                                 have q285 := Oom.fuse_left _ _ _ _ _ _ q189 (Oom.L q6) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q286 := Oom.fuse_cancel _ _ _ _ _ _ q285 (Oom.L q270) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q288 := Oom.fuse_neg _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q284
                                 have q289 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q270) (Oom.dot (Int.ofNat 1) (Oom.L q6) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                   (Oom.C.self q6)) q288
                                 have q290 := Oom.fuse_cancel _ _ _ _ _ _ q195 (Oom.L q270) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q292 := Oom.fuse_pos _ _ _ _ _ _ q291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q289)
                                 have q293 := Oom.fuse_left _ _ _ _ _ _ q189 (Oom.L q270) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q294 := Oom.L q271
                                 have q295 := Oom.fuse_cancel _ _ _ _ _ _ q293 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q297 := Oom.fuse_neg _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q292
                                 have q298 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 501)
                                 have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q301 := Oom.fuse_pos _ _ _ _ _ _ q300 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q94
                                 have q302 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 have q303 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q306 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                 have q307 := Oom.fuse_pos _ _ _ _ _ _ q306 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                 have q308 := Oom.fuse_neg _ _ _ _ _ _ q305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q307
                                 have q309 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                   (Oom.eq_le _ _ q302)) q308
                                 have q310 := Oom.fuse_left _ _ _ _ _ _ q28 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q313 := Oom.fuse_pos _ _ _ _ _ _ q312 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q301 (Oom.FM.Forward.toHolds _ _ q309)
                                 have q314 := Oom.fuse_left _ _ _ _ _ _ q189 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q317 := Oom.fuse_neg _ _ _ _ _ _ q316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q313
                                 have q318 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q294 (Oom.dot (Int.ofNat 1) (Oom.L q270) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                   (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q294 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q271)) q297 q317
                                 have q319 := Oom.fuse_cancel _ _ _ _ _ _ q195 q294 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q321 := Oom.fuse_pos _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q318)
                                 have q322 := Oom.fuse_left _ _ _ _ _ _ q189 q294 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q323 := Oom.L (q271 + 1)
                                 have q324 := Oom.fuse_cancel _ _ _ _ _ _ q322 q323 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q325 := Oom.fuse_both _ _ _ _ _ _ q324 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q326 := Oom.fuse_neg _ _ _ _ _ _ q325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q321
                                 have q327 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500)
                                 have q328 := Oom.fuse_cancel _ _ _ _ _ _ q327 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q329 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q330 := Oom.fuse_pos _ _ _ _ _ _ q329 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q94
                                 have q331 := Oom.fuse_cancel _ _ _ _ _ _ q310 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q333 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                 have q334 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q333
                                 have q335 := Oom.fuse_pos _ _ _ _ _ _ q332 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q330 q334
                                 have q336 := Oom.fuse_left _ _ _ _ _ _ q189 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 q323 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q339 := Oom.fuse_neg _ _ _ _ _ _ q338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q335
                                 have q340 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q323 (Oom.dot (Int.ofNat 1) q294 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q323 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q272 q326 q339
                                 have q341 := Oom.fuse_cancel _ _ _ _ _ _ q195 q323 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q343 := Oom.fuse_pos _ _ _ _ _ _ q342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q340)
                                 have q344 := Oom.fuse_left _ _ _ _ _ _ q189 q323 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q345 := Oom.L q241
                                 have q346 := Oom.fuse_cancel _ _ _ _ _ _ q344 q345 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q348 := Oom.fuse_neg _ _ _ _ _ _ q347 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q343
                                 have q349 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q345 (Oom.dot (Int.ofNat 1) q323 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q241 _ (@Oom.C.add q6 _)) q348
                                 have q350 := Oom.fuse_cancel _ _ _ _ _ _ q195 q345 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q352 := Oom.fuse_pos _ _ _ _ _ _ q351 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q349)
                                 have q353 := Oom.fuse_left _ _ _ _ _ _ q189 q345 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q354 := Oom.fuse_cancel _ _ _ _ _ _ q353 q266 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q356 := Oom.fuse_neg _ _ _ _ _ _ q355 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q352
                                 have q357 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q266 (Oom.dot (Int.ofNat 1) (Oom.L q240) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                   (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q266 (Oom.dot (Int.ofNat 1) q345 Oom.dotZ)))) _ (And.left q242) q269 q356
                                 have q358 := Oom.fuse_cancel _ _ _ _ _ _ q195 q266 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q360 := Oom.fuse_pos _ _ _ _ _ _ q359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q357)
                                 have q361 := Oom.fuse_left _ _ _ _ _ _ q189 q266 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q362 := Oom.L (Nat.clog 2 (q36 * q7))
                                 have q363 := Oom.fuse_cancel _ _ _ _ _ _ q361 q362 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q365 := Oom.fuse_neg _ _ _ _ _ _ q364 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q360
                                 have q366 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q362 (Oom.dot (Int.ofNat 1) q266 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul q36 q7)) q365
                                 have q367 := Oom.fuse_cancel _ _ _ _ _ _ q195 q362 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q369 := Oom.fuse_pos _ _ _ _ _ _ q368 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q366)
                                 have q370 := Oom.fuse_left _ _ _ _ _ _ q189 q362 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q371 := Oom.L q228
                                 have q372 := Oom.fuse_cancel _ _ _ _ _ _ q370 q371 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q374 := Oom.fuse_neg _ _ _ _ _ _ q373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q369
                                 have q375 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q371 (Oom.dot (Int.ofNat 1) q362 Oom.dotZ)))) _ q239 q374
                                 have q376 := Oom.fuse_cancel _ _ _ _ _ _ q195 q371 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q378 := Oom.fuse_pos _ _ _ _ _ _ q377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q375)
                                 have q379 := Oom.fuse_left _ _ _ _ _ _ q189 q371 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q380 := Oom.L q229
                                 have q381 := Oom.fuse_cancel _ _ _ _ _ _ q379 q380 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q383 := Oom.fuse_neg _ _ _ _ _ _ q382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q378
                                 have q384 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 503)
                                 have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.negSucc 2) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q387 := Oom.fuse_pos _ _ _ _ _ _ q386 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q94
                                 have q388 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 2) rfl
                                 have q389 := Oom.fuse_pos _ _ _ _ _ _ q388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q387 (Oom.FM.Forward.toHolds _ _ q309)
                                 have q390 := Oom.fuse_cancel _ _ _ _ _ _ q314 q380 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q391 := Oom.fuse_both _ _ _ _ _ _ q390 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q392 := Oom.fuse_neg _ _ _ _ _ _ q391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q389
                                 have q393 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q380 (Oom.dot (Int.ofNat 1) q371 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q380 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q229)) q383 q392
                                 have q394 := Oom.fuse_cancel _ _ _ _ _ _ q195 q380 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q395 := Oom.fuse_both _ _ _ _ _ _ q394 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q396 := Oom.fuse_pos _ _ _ _ _ _ q395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q393)
                                 have q397 := Oom.fuse_left _ _ _ _ _ _ q189 q380 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q398 := Oom.L (q229 + 1)
                                 have q399 := Oom.fuse_cancel _ _ _ _ _ _ q397 q398 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q400 := Oom.fuse_both _ _ _ _ _ _ q399 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q401 := Oom.fuse_neg _ _ _ _ _ _ q400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q396
                                 have q402 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 502)
                                 have q403 := Oom.fuse_cancel _ _ _ _ _ _ q402 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.negSucc 1) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q405 := Oom.fuse_pos _ _ _ _ _ _ q404 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q94
                                 have q406 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                 have q407 := Oom.fuse_pos _ _ _ _ _ _ q406 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q405 q334
                                 have q408 := Oom.fuse_cancel _ _ _ _ _ _ q336 q398 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q410 := Oom.fuse_neg _ _ _ _ _ _ q409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q407
                                 have q411 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q398 (Oom.dot (Int.ofNat 1) q380 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q398 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q230 q401 q410
                                 have q412 := Oom.fuse_cancel _ _ _ _ _ _ q195 q398 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q413 := Oom.fuse_both _ _ _ _ _ _ q412 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q414 := Oom.fuse_pos _ _ _ _ _ _ q413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q411)
                                 have q415 := Oom.fuse_left _ _ _ _ _ _ q189 q398 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q416 := Oom.L (Nat.clog 2 (q227 + 1))
                                 have q417 := Oom.fuse_cancel _ _ _ _ _ _ q415 q416 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q419 := Oom.fuse_neg _ _ _ _ _ _ q418 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q414
                                 have q420 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q416 (Oom.dot (Int.ofNat 1) q398 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q419
                                 have q421 := Oom.fuse_cancel _ _ _ _ _ _ q195 q416 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q422 := Oom.fuse_both _ _ _ _ _ _ q421 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q423 := Oom.fuse_pos _ _ _ _ _ _ q422 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q420)
                                 have q424 := Oom.fuse_left _ _ _ _ _ _ q189 q416 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q425 := Oom.fuse_cancel _ _ _ _ _ _ q424 q219 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q427 := Oom.fuse_neg _ _ _ _ _ _ q426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q423
                                 have q428 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q219 (Oom.dot (Int.ofNat 1) q416 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q8 _ (@Oom.eq_le q8 _ rfl)) q427
                                 have q429 := Oom.fuse_left _ _ _ _ _ _ q195 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q430 := Oom.fuse_cancel _ _ _ _ _ _ q429 q219 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.negSucc 6) (Int.ofNat 3) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                 have q432 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                 have q434 := Oom.fuse_pos _ _ _ _ _ _ q433 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 16 rfl 4 (@Eq.refl Bool true)))
                                 have q435 := Oom.fuse_pos _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q434 (Oom.FM.Forward.toHolds _ _ q428)
                                 have q436 := Oom.fuse_neg _ _ _ _ _ _ q226 rfl rfl rfl false false q435
                                 have q437 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 508)
                                 have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.negSucc 7) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q440 := Oom.fuse_pos _ _ _ _ _ _ q439 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q94
                                 have q441 := Oom.fuse_cancel _ _ _ _ _ _ q189 q185 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) rfl
                                 have q443 := Oom.fuse_neg _ _ _ _ _ _ q442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q440
                                 have q444 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q222 q436 q443)
                                 have q445 := Oom.fuse_pos _ _ _ _ _ _ q199 rfl rfl rfl true _ q217 q444
                                 have q446 := Oom.fuse_neg _ _ _ _ _ _ q194 rfl rfl rfl false false q445
                                 have q447 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                 have q448 := Oom.fuse_both _ _ _ _ _ _ q447 q19 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q449 := Oom.fuse_cancel _ _ _ _ _ _ q448 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q450 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.negSucc 7) (Int.ofNat 0) (Int.negSucc 3) rfl
                                 have q451 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 504)
                                 have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.negSucc 3) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q454 := Oom.fuse_pos _ _ _ _ _ _ q453 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q94
                                 have q455 := Oom.fuse_pos _ _ _ _ _ _ q450 rfl rfl rfl true _ q454 (Oom.FM.Forward.toHolds _ _ q149)
                                 have q456 := Oom.fuse_cancel _ _ _ _ _ _ q190 q177 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q457 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
                                 have q458 := Oom.fuse_neg _ _ _ _ _ _ q457 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q455
                                 have q459 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q188 q446 q458)
                                 have q460 := Oom.fuse_pos _ _ _ _ _ _ q179 rfl rfl rfl true _ q183 q459
                                 have q461 := Oom.fuse_left _ _ _ _ _ _ q22 q177 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q462 := Oom.fuse_cancel _ _ _ _ _ _ q461 q170 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q464 := Oom.fuse_neg _ _ _ _ _ _ q463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q460
                                 have q465 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q170 (Oom.dot (Int.ofNat 1) q161 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q170 (Oom.dot (Int.ofNat 1) q177 Oom.dotZ)))) _ q34 q174 q464
                                 have q466 := Oom.fuse_cancel _ _ _ _ _ _ q30 q170 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q467 := Oom.fuse_both _ _ _ _ _ _ q466 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q468 := Oom.fuse_pos _ _ _ _ _ _ q467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q465)
                                 have q469 := Oom.fuse_left _ _ _ _ _ _ q22 q170 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q470 := Oom.fuse_cancel _ _ _ _ _ _ q469 q23 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q472 := Oom.fuse_neg _ _ _ _ _ _ q471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q468
                                 have q473 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 (Oom.dot (Int.ofNat 1) q170 Oom.dotZ)))) _ _ (And.right q33) q472
                                   (@Oom.FM.Forward.constImp _ _ q112)
                                 have q474 := Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q473)
                                 have q475 := Oom.fuse_neg _ _ _ _ _ _ q27 rfl rfl rfl false false q474
                                 have q476 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 997)
                                 have q477 := Oom.fuse_cancel _ _ _ _ _ _ q476 q19 (Int.negSucc 1) (Int.ofNat 1) rfl
                                 have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.ofNat 3) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q479 := Oom.fuse_pos _ _ _ _ _ _ q478 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q94
                                 have q480 := Oom.fuse_both _ _ _ _ _ _ q447 q19 (Int.negSucc 2) (Int.negSucc 0) (Int.negSucc 1) rfl
                                 have q481 := Oom.fuse_cancel _ _ _ _ _ _ q480 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 3) rfl
                                 have q483 := Oom.fuse_pos _ _ _ _ _ _ q482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q479 (Oom.FM.Forward.toHolds _ _ q149)
                                 let q485 := Oom.L q15
                                 let q486 := Oom.L q14
                                 have q489 := fun (q484 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q485 (Oom.dot (Int.ofNat 1) q486 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ))))) (q487 : Oom.Miss false
                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q485 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q15)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q485 _ _ _
                                   (@Oom.Order.step _ _ _ q486 _ _ rfl) rfl) q484) q487
                                 let q490 := Nat.clog (OfNat.ofNat (nat_lit 2)) (peak fun (s : (i : E.T.I) → Fin (len E i) → Bool) => head E a)
                                 let q491 := max q490 (Nat.clog 2 1)
                                 have q492 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q491 + 1)))
                                 have q494 := fun (q493 : (i : E.T.I) → Fin (len E i) → Bool) => Nat.le_refl (head E a)
                                 have q495 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q494))
                                 have q496 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (head_le E a))
                                 have q497 := Oom.fuse_cancel _ _ _ _ _ _ q256 (Oom.L (Nat.clog 2 (head E a))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q499 := Oom.fuse_neg _ _ _ _ _ _ q498 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q255
                                 have q500 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (head E a))) q260))) _ q496 q499
                                 have q501 := Oom.fuse_cancel _ _ _ _ _ _ q195 (Oom.L (Nat.clog 2 (head E a))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q502 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q503 := Oom.fuse_pos _ _ _ _ _ _ q502 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q500)
                                 have q504 := Oom.fuse_left _ _ _ _ _ _ q189 (Oom.L (Nat.clog 2 (head E a))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q505 := Oom.fuse_cancel _ _ _ _ _ _ q504 (Oom.L q490) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q506 := Oom.fuse_both _ _ _ _ _ _ q505 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q507 := Oom.fuse_neg _ _ _ _ _ _ q506 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q503
                                 have q508 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q490) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (head E a))) Oom.dotZ)))) _ q495 q507
                                 have q509 := Oom.fuse_cancel _ _ _ _ _ _ q195 (Oom.L q490) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q510 := Oom.fuse_both _ _ _ _ _ _ q509 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q511 := Oom.fuse_pos _ _ _ _ _ _ q510 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q508)
                                 let q512 := Oom.L q491
                                 have q513 := Oom.fuse_left _ _ _ _ _ _ q189 (Oom.L q490) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q514 := Oom.fuse_cancel _ _ _ _ _ _ q513 q512 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q516 := Oom.fuse_neg _ _ _ _ _ _ q515 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q511
                                 have q517 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q512 (Oom.dot (Int.ofNat 1) (Oom.L q490) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                   (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q512 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q491)) q516 (@Oom.fuse_neg _ _ _ _ _ _
                                   (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q314 q512 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) _ _ q313)
                                 have q518 := Oom.fuse_cancel _ _ _ _ _ _ q195 q512 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q519 := Oom.fuse_both _ _ _ _ _ _ q518 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q520 := Oom.fuse_pos _ _ _ _ _ _ q519 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q517)
                                 have q521 := Oom.fuse_left _ _ _ _ _ _ q189 q512 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q522 := Oom.L (q491 + 1)
                                 have q523 := Oom.fuse_cancel _ _ _ _ _ _ q521 q522 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q525 := Oom.fuse_neg _ _ _ _ _ _ q524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q520
                                 have q526 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q522 (Oom.dot (Int.ofNat 1) q512 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q522 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q492 q525 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q336 q522 _ _ (@Eq.refl ℤ
                                   (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q335)
                                 have q527 := Oom.fuse_cancel _ _ _ _ _ _ q195 q522 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q528 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q529 := Oom.fuse_pos _ _ _ _ _ _ q528 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q526)
                                 have q530 := Oom.fuse_left _ _ _ _ _ _ q189 q522 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q531 := Oom.L (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : (i : E.T.I) → Fin (len E i) → Bool) => head E a) + OfNat.ofNat (nat_lit 1)))
                                 have q532 := Oom.fuse_cancel _ _ _ _ _ _ q530 q531 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q533 := Oom.fuse_both _ _ _ _ _ _ q532 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q534 := Oom.fuse_neg _ _ _ _ _ _ q533 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q529
                                 have q535 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q531 (Oom.dot (Int.ofNat 1) q522 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q534
                                 have q536 := Oom.fuse_cancel _ _ _ _ _ _ q195 q531 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q537 := Oom.fuse_both _ _ _ _ _ _ q536 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q538 := Oom.fuse_pos _ _ _ _ _ _ q537 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q535)
                                 have q539 := Oom.fuse_left _ _ _ _ _ _ q189 q531 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q540 := Oom.fuse_cancel _ _ _ _ _ _ q539 (Oom.L q13) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q541 := Oom.fuse_both _ _ _ _ _ _ q540 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q542 := Oom.fuse_neg _ _ _ _ _ _ q541 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q538
                                 have q543 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q13) (Oom.dot (Int.ofNat 1) q531 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q13 _
                                   (@Oom.eq_le q13 _ rfl)) q542
                                 have q544 := Oom.fuse_cancel _ _ _ _ _ _ q447 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q545 := Oom.fuse_cancel _ _ _ _ _ _ q544 (Oom.L q13) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q546 := Oom.fuse_both _ _ _ _ _ _ q545 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q547 := Oom.fuse_pos _ _ _ _ _ _ q546 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q543)
                                 have q548 := Oom.fuse_left _ _ _ _ _ _ q189 (Oom.L q13) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q549 := Oom.fuse_cancel _ _ _ _ _ _ q548 q486 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q550 := Oom.fuse_both _ _ _ _ _ _ q549 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q551 := Oom.fuse_neg _ _ _ _ _ _ q550 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q547
                                 have q552 := Oom.fuse_left _ _ _ _ _ _ q189 q219 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q553 := Oom.fuse_cancel _ _ _ _ _ _ q552 q486 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q554 := Oom.fuse_both _ _ _ _ _ _ q553 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q555 := Oom.fuse_cancel _ _ _ _ _ _ q195 q219 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q556 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q557 := Oom.fuse_pos _ _ _ _ _ _ q556 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q428)
                                 have q558 := Oom.fuse_neg _ _ _ _ _ _ q554 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q557
                                 have q559 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q486 (Oom.dot (Int.ofNat 1) (Oom.L q13) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q486 (Oom.dot (Int.ofNat 1) q219 Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q14)) q551 q558
                                 have q560 := Oom.fuse_cancel _ _ _ _ _ _ q429 q486 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q561 := Oom.fuse_both _ _ _ _ _ _ q560 Oom.dotU (Int.negSucc 6) (Int.ofNat 3) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                 have q562 := Oom.fuse_pos _ _ _ _ _ _ q561 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q434 (Oom.FM.Forward.toHolds _ _ q559)
                                 have q563 := Oom.fuse_left _ _ _ _ _ _ q223 q486 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q564 := Oom.fuse_cancel _ _ _ _ _ _ q563 q485 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                 have q566 := Oom.fuse_neg _ _ _ _ _ _ q565 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q562
                                 have q567 := Oom.FM.Forward.lift2 _ _ _ q489 q566 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q189 q485 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                   (Int.negSucc 7))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q440)
                                 have q568 := Oom.fuse_left _ _ _ _ _ _ q175 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 q485 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
                                 have q571 := Oom.fuse_pos _ _ _ _ _ _ q570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q483 (Oom.FM.Forward.toHolds _ _ q567)
                                 have q572 := Oom.fuse_left _ _ _ _ _ _ q22 q485 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q573 := Oom.fuse_cancel _ _ _ _ _ _ q572 q25 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q574 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q575 := Oom.fuse_neg _ _ _ _ _ _ q574 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q571
                                 have q576 := Oom.fuse_both _ _ _ _ _ _ q28 q19 (Int.ofNat 4) (Int.negSucc 6) (Int.negSucc 2) rfl
                                 have q577 := Oom.fuse_cancel _ _ _ _ _ _ q576 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q578 := Oom.fuse_cancel _ _ _ _ _ _ q577 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                 have q580 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1498)
                                 have q581 := Oom.fuse_cancel _ _ _ _ _ _ q580 q19 (Int.negSucc 2) (Int.ofNat 1) rfl
                                 have q582 := Oom.fuse_both _ _ _ _ _ _ q581 Oom.dotU (Int.ofNat 2) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q583 := Oom.fuse_pos _ _ _ _ _ _ q582 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q94
                                 let q585 := Oom.L (X E * q2)
                                 have q588 := Oom.fuse_right _ _ _ _ _ _ q18 q19 (Int.negSucc 6) (Int.ofNat 7) rfl
                                 have q589 := Oom.fuse_right _ _ _ _ _ _ q588 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q590 := Oom.fuse_left _ _ _ _ _ _ q589 q585 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q591 := Oom.fuse_cancel _ _ _ _ _ _ q590 q25 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q592 := Oom.fuse_both _ _ _ _ _ _ q591 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q593 := Oom.fuse_cancel _ _ _ _ _ _ q28 q19 (Int.ofNat 7) (Int.negSucc 6) rfl
                                 have q594 := Oom.fuse_cancel _ _ _ _ _ _ q593 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q595 := Oom.fuse_cancel _ _ _ _ _ _ q594 q585 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q596 := Oom.fuse_both _ _ _ _ _ _ q595 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q601 := fun (q597 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q585 (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.negSucc 0) q21 Oom.dotZ))))) (q598 : Oom.Miss false
                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 Oom.dotZ))) (q599 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))) =>
                                   Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q585 _ _ _ (@Oom.Order.step _ _ q21 _ _ _ rfl) rfl) q597) q598 q599
                                 have q602 := Oom.fuse_cancel _ _ _ _ _ _ q588 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q603 := Oom.fuse_left _ _ _ _ _ _ q602 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q604 := Oom.fuse_cancel _ _ _ _ _ _ q603 q585 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q605 := Oom.fuse_both _ _ _ _ _ _ q604 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q606 := Oom.fuse_neg _ _ _ _ _ _ q605 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q593 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                   (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo _ _ q2 rfl 7 rfl (@Eq.refl Bool true))))
                                 have q607 := Oom.fuse_right _ _ _ _ _ _ q28 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q608 := Oom.fuse_cancel _ _ _ _ _ _ q607 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q609 := Oom.fuse_both _ _ _ _ _ _ q608 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q610 := Oom.fuse_pos _ _ _ _ _ _ q300 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q94
                                 have q611 := Oom.fuse_pos _ _ _ _ _ _ q609 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q610 (Oom.FM.Forward.toHolds _ _ q149)
                                 let q612 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q585 (Oom.dot (Int.negSucc 0) q21 (Oom.dot (Int.negSucc 6) q19 Oom.dotZ)))
                                 have q613 := Oom.FM.Forward.constImp (Oom.Miss false q612) _ q611
                                 have q614 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 7) (Int.ofNat 3501)
                                 have q615 := Oom.fuse_cancel _ _ _ _ _ _ q614 q19 (Int.negSucc 6) (Int.ofNat 1) rfl
                                 have q616 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q617 := Oom.fuse_pos _ _ _ _ _ _ q616 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q94
                                 have q618 := Oom.fuse_right _ _ _ _ _ _ q28 q19 (Int.negSucc 6) (Int.negSucc 6) rfl
                                 have q619 := Oom.fuse_cancel _ _ _ _ _ _ q618 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q620 := Oom.fuse_both _ _ _ _ _ _ q619 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q621 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 7) (@Eq.refl Bool true)
                                 have q622 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 6) q19 Oom.dotZ))) q621
                                 have q623 := Oom.fuse_pos _ _ _ _ _ _ q620 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q617 q622
                                 have q624 := Oom.FM.Forward.constImp (Oom.Miss false q612) _ q623
                                 have q625 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q601 q606 q613 q624)
                                 have q626 := Oom.fuse_pos _ _ _ _ _ _ q596 rfl rfl rfl true _ Oom.miss_zero q625
                                 have q627 := Oom.fuse_neg _ _ _ _ _ _ q592 rfl rfl rfl true true q626
                                 have q631 := fun (q1 : Nat.lt (X E * q2) q16) => have q587 := (fun (q584 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q25 (Oom.dot (Int.negSucc 0) q585 Oom.dotZ)))) => And.left
                                   (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q585 q25 _ _ rfl) q584) :); have q628 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q587 q627) :);
                                   have q629 := (Oom.fuse_pos _ _ _ _ _ _ q579 rfl rfl rfl false _ q583 q628 :);
                                   (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q25 (Oom.dot (Int.ofNat 1) q23 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                      (Int.negSucc 0) q25 (Oom.dot (Int.ofNat 1) q485 Oom.dotZ)))) _ q17 q475 q575 q629 :)
                                 exact Nat.le_of_not_gt q631)
  have width_wire (a : E.M.A) :
      Gates (fun t : E.Tag => ⟨E.head a + E.payload t a, Nat.lt_succ_of_le (E.packed_le t a)⟩ :
        E.Tag → Fin (E.w + 1)) (E.X * E.Y ^ 8) := by
    exact (Cost.fin (fun t => Nat.lt_succ_of_le (E.packed_le t a)) (payload_wire a)).le (by (set_option backward.isDefEq.respectTransparency false in
                                                                                             let q2 := Y E ^ 8
                                                                                             let q4 := Oom.L (X E * Y E ^ 7)
                                                                                             let q5 := Oom.L (Y E ^ 7)
                                                                                             let q6 := Oom.L (X E)
                                                                                             have q8 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (X E * Y E ^ 7 :))
                                                                                             have q10 := fun (q3 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q4 (Oom.dot (Int.ofNat 1) q5 (Oom.dot
                                                                                               (Int.ofNat 1) q6 Oom.dotZ))))) (q7 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q4 Oom.dotZ))) => And.left q8
                                                                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q4 _ _ _ (@Oom.Order.step _ _ q6 q5 _ _ rfl) rfl) q3) q7
                                                                                             have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                             let q12 := Oom.L (Y E)
                                                                                             have q13 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.ofNat 7) (Int.negSucc 6) rfl
                                                                                             have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                             have q15 := Oom.fuse_left _ _ _ _ _ _ q14 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                             have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                             have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                             have q18 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                             have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q12 (Int.negSucc 6) (Int.ofNat 7) rfl
                                                                                             have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                             have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                             have q22 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (Y E ^ 7 :)) _ (@Eq.refl ℕ 7) (@Eq.refl Bool true)
                                                                                             have q23 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 7) (Int.ofNat 3501)
                                                                                             have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q12 (Int.negSucc 6) (Int.ofNat 1) rfl
                                                                                             have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                                                             have q28 := fun (q26 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) (Oom.L
                                                                                               (2 ^ shield 500)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (power E) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q12 _ _ rfl) q26)
                                                                                             have q29 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 500 :))
                                                                                             have q30 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 499) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 500)) Oom.dotZ)) (And.right
                                                                                               (Oom.Laws.V_num _ _ (shield_eq 500)))
                                                                                             have q31 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.V (shield 500)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                             have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
                                                                                             have q33 := Oom.fuse_pos _ _ _ _ _ _ q32 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q30
                                                                                             have q34 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V (shield 500)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                             have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (2 ^ shield 500) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                             have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                                                                                             have q37 := Oom.fuse_neg _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q33
                                                                                             have q38 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 500)) (Oom.dot
                                                                                               (Int.negSucc 0) (Oom.V (shield 500)) Oom.dotZ))) :) _ q29 q37
                                                                                             have q39 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                             have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
                                                                                             have q41 := Oom.fuse_pos _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                               (Oom.FM.Forward.toHolds _ _ q38)
                                                                                             have q42 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                             have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                             have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                                                                                             have q45 := Oom.fuse_neg _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q41
                                                                                             have q46 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q28 q45)
                                                                                             have q47 := Oom.fuse_pos _ _ _ _ _ _ q25 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q46
                                                                                             have q48 := Oom.fuse_cancel _ _ _ _ _ _ q13 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                             have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                             have q50 := Oom.fuse_neg _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q47
                                                                                             have q51 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot
                                                                                               (Int.ofNat 7) q12 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))) _ q22
                                                                                               (@Oom.FM.Forward.trivialImp _) q50
                                                                                             have q52 := Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q51)
                                                                                             have q53 := Oom.fuse_neg _ _ _ _ _ _ q17 rfl rfl rfl false false q52
                                                                                             have q54 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8) (Int.ofNat 4001)
                                                                                             have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q12 (Int.negSucc 7) (Int.ofNat 1) rfl
                                                                                             have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                                                             have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q46
                                                                                             have q60 := fun (q58 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q12 Oom.dotZ)))) =>
                                                                                               Oom.Laws.L_leRow _ _ (higher E) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q12 q6 _ _ rfl) q58)
                                                                                             have q61 := Oom.fuse_both _ _ _ _ _ _ q18 q12 (Int.negSucc 6) (Int.negSucc 0) (Int.negSucc 7) rfl
                                                                                             have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                             have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                             have q64 := Oom.fuse_pos _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q57 (Oom.FM.Forward.toHolds _ _ q60)
                                                                                             have q65 := Oom.fuse_right _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                             have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                             have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                             have q68 := Oom.fuse_neg _ _ _ _ _ _ q67 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q64
                                                                                             have q69 := Oom.fuse_both _ _ _ _ _ _ q18 q12 (Int.ofNat 7) (Int.negSucc 7) (Int.negSucc 0) rfl
                                                                                             have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                             have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                             have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                             have q73 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500)
                                                                                             have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                             have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                                                             have q76 := Oom.fuse_pos _ _ _ _ _ _ q75 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q46
                                                                                             let q78 := Oom.L (X E * q2)
                                                                                             have q81 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.negSucc 7) (Int.ofNat 8) rfl
                                                                                             have q82 := Oom.fuse_right _ _ _ _ _ _ q81 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                             have q83 := Oom.fuse_left _ _ _ _ _ _ q82 q78 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                             have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 q4 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                             have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                             have q86 := Oom.fuse_cancel _ _ _ _ _ _ q18 q12 (Int.ofNat 8) (Int.negSucc 7) rfl
                                                                                             have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                             have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q78 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                             have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                             have q94 := fun (q90 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q78 (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot
                                                                                               (Int.negSucc 0) q6 Oom.dotZ))))) (q91 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)))
                                                                                               (q92 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q78 _ _ _ (@Oom.Order.step _ _ q6 _ _ _ rfl) rfl) q90) q91 q92
                                                                                             have q95 := Oom.fuse_cancel _ _ _ _ _ _ q81 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                             have q96 := Oom.fuse_left _ _ _ _ _ _ q95 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                             have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 q78 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                             have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                             have q99 := Oom.fuse_neg _ _ _ _ _ _ q98 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                                                                               (@Oom.fuse_cancel _ _ _ _ _ _ q86 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                               (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo _ _ q2 rfl 8 rfl (@Eq.refl Bool true))))
                                                                                             have q100 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 501)
                                                                                             have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                             have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                                                             have q103 := Oom.fuse_pos _ _ _ _ _ _ q102 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q46
                                                                                             have q104 := Oom.fuse_right _ _ _ _ _ _ q18 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                             have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                             have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                             have q107 := Oom.fuse_pos _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q103
                                                                                               (Oom.FM.Forward.toHolds _ _ q60)
                                                                                             let q108 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q78 (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.negSucc 7) q12 Oom.dotZ)))
                                                                                             have q109 := Oom.FM.Forward.constImp (Oom.Miss false q108) _ q107
                                                                                             have q110 := Oom.fuse_right _ _ _ _ _ _ q18 q12 (Int.negSucc 7) (Int.negSucc 7) rfl
                                                                                             have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                             have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                             have q113 := Oom.fuse_pos _ _ _ _ _ _ q56 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q46
                                                                                             have q114 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
                                                                                             have q115 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot
                                                                                               (Int.negSucc 7) q12 Oom.dotZ))) q114
                                                                                             have q116 := Oom.fuse_pos _ _ _ _ _ _ q112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q113 q115
                                                                                             have q117 := Oom.FM.Forward.constImp (Oom.Miss false q108) _ q116
                                                                                             have q118 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q94 q99 q109 q117)
                                                                                             have q119 := Oom.fuse_pos _ _ _ _ _ _ q89 rfl rfl rfl true _ Oom.miss_zero q118
                                                                                             have q120 := Oom.fuse_neg _ _ _ _ _ _ q85 rfl rfl rfl true true q119
                                                                                             have q123 := fun (q1 : (Nat.lt (X E * q2) (X E * Y E ^ 7) :)) => have q80 := (fun (q77 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                                                               (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) q78 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                                                                                               (@Oom.Order.step _ _ q78 q4 _ _ rfl) q77) :); have q121 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q80 q120) :);
                                                                                               have q122 := (Oom.fuse_pos _ _ _ _ _ _ q72 rfl rfl rfl false _ q76 q121 :); (Oom.FM.Forward.lift2 _ _ _ q10 q53 q68 q122 :)
                                                                                             exact Nat.le_of_not_gt q123))
  unfold code
  (suffices q0 : (tally fun (i : E.M.A) => OfNat.ofNat (nat_lit 0) + X E * Y E ^ OfNat.ofNat (nat_lit 8)) + (∑ i : E.T.I, (OfNat.ofNat (nat_lit 0) + Y E ^ OfNat.ofNat (nat_lit 4) + OfNat.ofNat (nat_lit 0) + shield (OfNat.ofNat
     (nat_lit 65536)) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) E.s)) + Finset.card (α := E.T.I) Finset.univ * (OfNat.ofNat (nat_lit 1024) * (OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 2) * span fun (s : Tag E) =>
     ∑ i : E.T.I, Int.natAbs (info E i (s i)).exponent.val)) + shield (OfNat.ofNat (nat_lit 65536)) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) E.b)) + (∑ i : E.T.I, (OfNat.ofNat (nat_lit 0) + Y E ^ OfNat.ofNat
     (nat_lit 4) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + Finset.card (α := E.T.I) Finset.univ * (OfNat.ofNat (nat_lit 16) * span fun (s : Tag E) => ∑ i : E.T.I, (info E i (s i)).lo.val) + (∑ i : E.T.I, (OfNat.ofNat
     (nat_lit 0) + Y E ^ OfNat.ofNat (nat_lit 4) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + Finset.card (α := E.T.I) Finset.univ * (OfNat.ofNat (nat_lit 16) * span fun (s : Tag E) => ∑ i : E.T.I, (info E i
     (s i)).hi.val))) + OfNat.ofNat (nat_lit 0) ≤ X E * Y E ^ OfNat.ofNat (nat_lit 10) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := fun (q1 : E.M.A) => @Cost.map _ _ _ _ _ _ _ _ (fun s => s) _ (@Cost.own (Tag E) instBusForall) (width_wire q1)
      have q4 := @Cost.lam _ _ _ (@Finite.of_fintype E.M.A E.M.finA) _ _ _ _ q3
      have q9 := fun (q5 : E.T.I) => have q6 := (@Finite.of_fintype (Fin (len E q5)) (Fin.fintype (len E q5)) :); (@Pi.finite _ _ q6 (fun (q7 : Fin (len E q5)) => Bool.instFinite) :)
      have q10 := @Pi.finite _ _ (@Finite.of_fintype E.T.I E.T.finite) q9
      have q14 := fun (q11 : E.T.I) => have q12 := (@Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (Tag E) instBusForall) q11 :); have q13 := (Cost.map (Cost.map q12 (info_wire E q11)) (Key.bus_proj_exponent E.M.A E.s E.s) :);
        (Cost.map q13 (@Signed.svalue E.s) :)
      have q16 := @Signed.build _ _ _ _ _ q10 (@Cost.sumInt _ _ _ q10 Finset.univ _ _ q14) (fun (q15 : Tag E) => code._proof_2 E q15)
      have q21 := fun (q18 : E.T.I) => have q19 := (@Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (Tag E) instBusForall) q18 :); have q20 := (Cost.map (Cost.map q19 (info_wire E q18)) (Key.bus_proj_lo E.M.A E.s E.s) :);
        (Cost.map q20 (@Gates.fin_val (E.s + 1)) :)
      have q22 := Cost.fin (fun (q17 : Tag E) => code._proof_3 E q17) (@Cost.sumNat _ _ _ q10 _ _ Finset.univ q21)
      have q27 := fun (q24 : E.T.I) => have q25 := (@Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (Tag E) instBusForall) q24 :); have q26 := (Cost.map (Cost.map q25 (info_wire E q24)) (Key.bus_proj_hi E.M.A E.s E.s) :);
        (Cost.map q26 (@Gates.fin_val (E.s + 1)) :)
      have q28 := Cost.fin (fun (q23 : Tag E) => code._proof_4 E q23) (@Cost.sumNat _ _ _ q10 _ _ Finset.univ q27)
      have q29 := Cost.map (Cost.pair (Cost.pair q4 q16) (Cost.pair q22 q28)) (Key.bus_mk E.M.A E.w E.b)
      exact Cost.le q29 q0))
  have exponent_bound : span (fun s : E.Tag => ∑ i, (E.info i (s i)).exponent.val.natAbs) ≤
      Nat.clog 2 (E.b + 1) :=
    Nat.clog_mono_right 2 (Nat.succ_le_succ (peak_le fun s =>
      E.sum_le (fun i => Signed.bound (E.info i (s i)).exponent)))
  have lo_bound : span (fun s : E.Tag => ∑ i, (E.info i (s i)).lo.val) ≤
      Nat.clog 2 (E.b + 1) :=
    Nat.clog_mono_right 2 (Nat.succ_le_succ (peak_le fun s =>
      E.sum_le (fun i => Fin.is_le (E.info i (s i)).lo)))
  have hi_bound : span (fun s : E.Tag => ∑ i, (E.info i (s i)).hi.val) ≤
      Nat.clog 2 (E.b + 1) :=
    Nat.clog_mono_right 2 (Nat.succ_le_succ (peak_le fun s =>
      E.sum_le (fun i => Fin.is_le (E.info i (s i)).hi)))
  simp only [tally_eq, add_zero, zero_add, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, ← Nat.card_eq_fintype_card]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Y E ^ 10
   let q3 := E.toJob
   let q4 := Nat.card q3.M.A
   let q5 := q4 * (X E * Y E ^ 8)
   let q6 := Nat.card E.T.I
   let q7 := Nat.clog 2 q3.s
   let q8 := 1 + q7
   let q9 := shield 65536 * q8
   let q10 := Y E ^ 4 + q9
   let q11 := q6 * q10
   let q12 := span fun (s : (i : E.T.I) → Fin (len E i) → Bool) => ∑ i : E.T.I, Int.natAbs (info E i (s i)).exponent.val
   let q13 := 2 * q12
   let q14 := 1 + q13
   let q15 := 1024 * q14
   let q16 := q6 * q15
   let q17 := q11 + q16
   let q18 := Nat.clog 2 E.b
   let q19 := shield 65536 * (1 + q18)
   let q20 := q17 + q19
   let q21 := q5 + q20
   let q22 := q6 * Y E ^ 4
   let q23 := span fun (s : (i : E.T.I) → Fin (len E i) → Bool) => ∑ i : E.T.I, (info E i (s i)).lo.val
   let q24 := 16 * q23
   let q25 := q6 * q24
   let q26 := q22 + q25
   let q27 := span fun (s : (i : E.T.I) → Fin (len E i) → Bool) => ∑ i : E.T.I, (info E i (s i)).hi.val
   let q28 := 16 * q27
   let q29 := q6 * q28
   let q30 := q22 + q29
   let q31 := q26 + q30
   let q32 := q21 + q31
   have q33 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q32))
   have q34 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   let q35 := Oom.L (Y E)
   have q36 := Oom.fuse_right _ _ _ _ _ _ q34 q35 (Int.ofNat 9) (Int.negSucc 8) rfl
   let q37 := Oom.L (X E)
   have q38 := Oom.fuse_right _ _ _ _ _ _ q36 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q39 := Oom.L q21
   have q40 := Oom.fuse_left _ _ _ _ _ _ q38 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q41 := Oom.L q32
   have q42 := Oom.fuse_cancel _ _ _ _ _ _ q40 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q44 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q35 (Int.negSucc 8) (Int.ofNat 9) rfl
   have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q39 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q49 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q21))
   let q51 := Oom.L q5
   let q52 := Oom.L (X E * Y E ^ 8)
   have q55 := fun (q50 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q51 (Oom.dot (Int.ofNat 1) q52 (Oom.dot (Int.ofNat 1) (Oom.L q4) Oom.dotZ))))) (q53 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q51 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q5)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q51 _ _ _ (@Oom.Order.step _ _ _ q52 _ _ rfl) rfl) q50) q53
   have q56 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.L q4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q57 := Oom.fuse_left _ _ _ _ _ _ q56 q52 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q51 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q60 := Oom.fuse_both _ _ _ _ _ _ q44 q35 (Int.negSucc 8) (Int.ofNat 8) (Int.negSucc 0) rfl
   have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q62 := Oom.fuse_left _ _ _ _ _ _ q61 (Oom.L q4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q52 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q65 := Oom.fuse_right _ _ _ _ _ _ q34 q35 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q66 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.L (Job.base q3)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 (Oom.L q4) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q69 := Oom.fuse_cancel _ _ _ _ _ _ q44 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L (Job.base q3)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q72 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Job.base q3)) (Oom.dot (Int.ofNat 1) q35 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (cover E))
   have q73 := Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q72
   have q74 := Oom.fuse_neg _ _ _ _ _ _ q68 rfl rfl rfl false false q73
   have q75 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q4) (Oom.dot (Int.ofNat 1) (Oom.L (Job.base q3)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (baseA E)) q74
   have q76 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L q4) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q78 := Oom.fuse_pos _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q75)
   let q80 := Oom.L (Y E ^ 8)
   have q82 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (X E * Y E ^ 8 :))
   have q84 := fun (q79 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q52 (Oom.dot (Int.ofNat 1) q80 (Oom.dot (Int.ofNat 1) q37 Oom.dotZ))))) (q81 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q52 Oom.dotZ))) => And.left q82 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q52 _ _ _ (@Oom.Order.step _ _ q37 q80 _ _ rfl) rfl) q79) q81
   have q85 := Oom.fuse_right _ _ _ _ _ _ q34 q35 (Int.ofNat 8) (Int.negSucc 7) rfl
   have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q87 := Oom.fuse_left _ _ _ _ _ _ q86 q80 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q52 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q90 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (Y E ^ 8 :)) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
   have q91 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8) (Int.ofNat 4001)
   have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 q35 (Int.negSucc 7) (Int.ofNat 1) rfl
   have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q96 := fun (q94 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q35 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 500)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (power E) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q35 _ _ rfl) q94)
   have q97 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 500 :))
   have q98 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 499) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 500)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 500)))
   have q99 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V (shield 500)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
   have q101 := Oom.fuse_pos _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q98
   have q102 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.V (shield 500)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 (Oom.L (2 ^ shield 500) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
   have q105 := Oom.fuse_neg _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q101
   have q106 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 500)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 500)) Oom.dotZ))) :) _ q97 q105
   have q107 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
   have q109 := Oom.fuse_pos _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q106)
   have q110 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 q35 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
   have q113 := Oom.fuse_neg _ _ _ _ _ _ q112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q109
   have q114 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q96 q113)
   have q115 := Oom.fuse_pos _ _ _ _ _ _ q93 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q114
   have q116 := Oom.fuse_cancel _ _ _ _ _ _ q85 q80 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q118 := Oom.fuse_neg _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q115
   have q119 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.ofNat 8) q35 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q80 Oom.dotZ))) _ q90 (@Oom.FM.Forward.trivialImp _) q118
   have q120 := Oom.fuse_cancel _ _ _ _ _ _ q44 q35 (Int.negSucc 7) (Int.ofNat 8) rfl
   have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q80 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q123 := Oom.fuse_pos _ _ _ _ _ _ q122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q119)
   have q124 := Oom.fuse_neg _ _ _ _ _ _ q89 rfl rfl rfl false false q123
   have q125 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 4501)
   have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q35 (Int.negSucc 8) (Int.ofNat 1) rfl
   have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q128 := Oom.fuse_pos _ _ _ _ _ _ q127 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q114
   have q131 := fun (q129 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.negSucc 0) q35 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (higher E) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q35 q37 _ _ rfl) q129)
   have q132 := Oom.fuse_both _ _ _ _ _ _ q44 q35 (Int.negSucc 7) (Int.negSucc 0) (Int.negSucc 8) rfl
   have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q135 := Oom.fuse_pos _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q128 (Oom.FM.Forward.toHolds _ _ q131)
   have q136 := Oom.fuse_right _ _ _ _ _ _ q85 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q52 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q139 := Oom.fuse_neg _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q135
   have q140 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q84 q124 q139)
   have q141 := Oom.fuse_pos _ _ _ _ _ _ q64 rfl rfl rfl true _ q78 q140
   have q142 := Oom.fuse_neg _ _ _ _ _ _ q59 rfl rfl rfl false false q141
   have q143 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 5001)
   have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q35 (Int.negSucc 9) (Int.ofNat 1) rfl
   have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q146 := Oom.fuse_pos _ _ _ _ _ _ q145 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q114
   have q147 := Oom.fuse_both _ _ _ _ _ _ q44 q35 (Int.negSucc 8) (Int.negSucc 0) (Int.negSucc 9) rfl
   have q148 := Oom.fuse_cancel _ _ _ _ _ _ q147 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q150 := Oom.fuse_pos _ _ _ _ _ _ q149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q146 (Oom.FM.Forward.toHolds _ _ q131)
   have q151 := Oom.fuse_cancel _ _ _ _ _ _ q38 q51 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q153 := Oom.fuse_neg _ _ _ _ _ _ q152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q150
   have q154 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q55 q142 q153)
   have q155 := Oom.fuse_cancel _ _ _ _ _ _ q46 q51 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q157 := Oom.fuse_pos _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q154
   have q158 := Oom.fuse_left _ _ _ _ _ _ q38 q51 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q39 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q161 := Oom.fuse_neg _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q157
   let q162 := Oom.L q20
   have q163 := Oom.fuse_both _ _ _ _ _ _ q44 q35 (Int.negSucc 8) (Int.ofNat 4) (Int.negSucc 4) rfl
   have q164 := Oom.fuse_left _ _ _ _ _ _ q163 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q165 := Oom.fuse_right _ _ _ _ _ _ q164 (Oom.L q6) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q162 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) rfl
   have q168 := Oom.fuse_left _ _ _ _ _ _ q44 q35 (Int.negSucc 4) (Int.negSucc 4) rfl
   have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 (Oom.L q6) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q172 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 2497)
   have q173 := Oom.fuse_cancel _ _ _ _ _ _ q172 q35 (Int.negSucc 4) (Int.ofNat 1) rfl
   have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 3) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q175 := Oom.fuse_pos _ _ _ _ _ _ q174 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q114
   have q176 := Oom.fuse_right _ _ _ _ _ _ q34 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q177 := Oom.fuse_left _ _ _ _ _ _ q176 (Oom.L E.w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 (Oom.L q6) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q180 := Oom.fuse_cancel _ _ _ _ _ _ q44 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 (Oom.L E.w) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q183 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L E.w) (Oom.dot (Int.ofNat 1) q37 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (hw E))
   have q184 := Oom.fuse_pos _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q183
   have q185 := Oom.fuse_neg _ _ _ _ _ _ q179 rfl rfl rfl false false q184
   have q186 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q6) (Oom.dot (Int.ofNat 1) (Oom.L E.w) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (size E)) q185
   have q187 := Oom.fuse_pos _ _ _ _ _ _ q171 rfl rfl rfl true _ q175 (Oom.FM.Forward.toHolds _ _ q186)
   have q188 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q20))
   have q189 := Oom.fuse_right _ _ _ _ _ _ q34 q35 (Int.ofNat 4) (Int.negSucc 3) rfl
   have q190 := Oom.fuse_right _ _ _ _ _ _ q189 (Oom.L q6) (Int.ofNat 1) (Int.negSucc 0) rfl
   let q191 := Oom.L q17
   have q192 := Oom.fuse_left _ _ _ _ _ _ q190 q191 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q193 := Oom.fuse_cancel _ _ _ _ _ _ q192 q162 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) rfl
   have q195 := Oom.fuse_cancel _ _ _ _ _ _ q44 q35 (Int.negSucc 3) (Int.ofNat 4) rfl
   have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 (Oom.L q6) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 q191 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q199 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q17))
   let q201 := Oom.L q11
   let q202 := Oom.L q10
   let q203 := Oom.dot (Int.ofNat 1) (Oom.L q6) Oom.dotZ
   have q206 := fun (q200 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q201 (Oom.dot (Int.ofNat 1) q202 q203)))) (q204 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q201 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q11)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q201 _ _ _ (@Oom.Order.step _ _ _ q202 _ q203 rfl) rfl) q200) q204
   have q207 := Oom.fuse_cancel _ _ _ _ _ _ q189 (Oom.L q6) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q208 := Oom.fuse_left _ _ _ _ _ _ q207 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 q201 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q211 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q10))
   have q212 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (Y E ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
   have q213 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 2001)
   have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 q35 (Int.negSucc 3) (Int.ofNat 1) rfl
   have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q216 := Oom.fuse_pos _ _ _ _ _ _ q215 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q114
   let q217 := Oom.L (Y E ^ 4)
   have q218 := Oom.fuse_cancel _ _ _ _ _ _ q189 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q220 := Oom.fuse_neg _ _ _ _ _ _ q219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q216
   have q221 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q217 (Oom.dot (Int.ofNat 4) q35 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q217 Oom.dotZ))) _ q212 (@Oom.FM.Forward.trivialImp _) q220
   have q222 := Oom.fuse_cancel _ _ _ _ _ _ q195 q217 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q224 := Oom.fuse_pos _ _ _ _ _ _ q223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q221)
   have q225 := Oom.fuse_left _ _ _ _ _ _ q189 q217 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q228 := Oom.fuse_neg _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q224
   have q229 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1483)
   have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q35 (Int.negSucc 2) (Int.ofNat 1) rfl
   have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 17) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q232 := Oom.fuse_pos _ _ _ _ _ _ q231 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q114
   let q234 := Oom.L q9
   let q235 := Oom.L q8
   have q238 := fun (q233 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q234 (Oom.dot (Int.ofNat 1) q235 (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) Oom.dotZ))))) (q236 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q234 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q9)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q234 _ _ _ (@Oom.Order.step _ _ _ q235 _ _ rfl) rfl) q233) q236
   have q239 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q240 := Oom.fuse_left _ _ _ _ _ _ q239 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q241 := Oom.fuse_cancel _ _ _ _ _ _ q240 q234 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.ofNat 17) (Int.negSucc 16) (@Eq.refl ℤ (Int.negSucc 16))
   have q243 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.negSucc 15) (Int.ofNat 16) (Int.ofNat 0) rfl
   have q245 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 65536) 16 rfl)
   have q246 := Oom.fuse_pos _ _ _ _ _ _ q244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q245
   have q247 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
   have q248 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500)
   have q249 := Oom.fuse_cancel _ _ _ _ _ _ q248 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q251 := Oom.fuse_pos _ _ _ _ _ _ q250 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q114
   have q252 := Oom.fuse_left _ _ _ _ _ _ q44 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q253 := Oom.fuse_cancel _ _ _ _ _ _ q252 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q255 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   have q256 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q255
   have q257 := Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q251 q256
   have q258 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q261 := Oom.fuse_neg _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q257
   have q262 := Oom.fuse_cancel _ _ _ _ _ _ q66 (Oom.L q3.s) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q264 := Oom.fuse_neg _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q73
   have q265 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3.s) (Oom.dot (Int.ofNat 1) (Oom.L (Job.base q3)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (bases E)) q264
   have q266 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L q3.s) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q268 := Oom.fuse_pos _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q265)
   have q269 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.L q3.s) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q270 := Oom.fuse_cancel _ _ _ _ _ _ q269 (Oom.L q7) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q272 := Oom.fuse_neg _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q268
   have q273 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q7) (Oom.dot (Int.ofNat 1) (Oom.L q3.s) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.C.self q3.s)) q272
   have q274 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L q7) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q276 := Oom.fuse_pos _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q273)
   have q277 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.L q7) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q280 := Oom.fuse_neg _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q276
   have q281 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q235 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q235
     (Oom.dot (Int.ofNat 1) (Oom.L q7) Oom.dotZ)))) _ q247 q261 q280
   have q282 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 q235 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.negSucc 16) (Int.ofNat 1) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
   have q285 := Oom.fuse_pos _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q246 (Oom.FM.Forward.toHolds _ _ q281)
   have q286 := Oom.fuse_neg _ _ _ _ _ _ q242 rfl rfl rfl false false q285
   have q287 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 518)
   have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.negSucc 17) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q290 := Oom.fuse_pos _ _ _ _ _ _ q289 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q114
   have q291 := Oom.fuse_cancel _ _ _ _ _ _ q65 q234 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.negSucc 0) (Int.ofNat 17) (Int.negSucc 17) rfl
   have q293 := Oom.fuse_neg _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q290
   have q294 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q238 q286 q293)
   have q295 := Oom.fuse_both _ _ _ _ _ _ q44 q35 (Int.negSucc 3) (Int.ofNat 1) (Int.negSucc 2) rfl
   have q296 := Oom.fuse_cancel _ _ _ _ _ _ q295 q234 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.ofNat 0) (Int.ofNat 17) (Int.ofNat 17) rfl
   have q298 := Oom.fuse_pos _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q232 q294
   have q299 := Oom.fuse_left _ _ _ _ _ _ q189 q234 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q300 := Oom.fuse_cancel _ _ _ _ _ _ q299 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q302 := Oom.fuse_neg _ _ _ _ _ _ q301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q298
   have q303 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q202 (Oom.dot (Int.ofNat 1) q217 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q202
     (Oom.dot (Int.ofNat 1) q234 Oom.dotZ)))) _ q211 q228 q302
   have q304 := Oom.fuse_cancel _ _ _ _ _ _ q195 q202 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q306 := Oom.fuse_pos _ _ _ _ _ _ q305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q303)
   have q307 := Oom.fuse_neg _ _ _ _ _ _ q210 rfl rfl rfl false false q306
   have q308 := Oom.fuse_left _ _ _ _ _ _ q44 q35 (Int.negSucc 3) (Int.negSucc 3) rfl
   have q309 := Oom.fuse_cancel _ _ _ _ _ _ q308 (Oom.L q6) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q310 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q311 := Oom.fuse_pos _ _ _ _ _ _ q310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q216 (Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base q6))
   have q312 := Oom.fuse_cancel _ _ _ _ _ _ q190 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q314 := Oom.fuse_neg _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q311
   have q315 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q206 q307 q314)
   have q316 := Oom.fuse_cancel _ _ _ _ _ _ q196 q201 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q318 := Oom.fuse_pos _ _ _ _ _ _ q317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q315
   have q319 := Oom.fuse_left _ _ _ _ _ _ q190 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 q191 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q322 := Oom.fuse_neg _ _ _ _ _ _ q321 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q318
   have q323 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
   have q324 := Oom.fuse_both _ _ _ _ _ _ q323 q35 (Int.negSucc 3) (Int.ofNat 1) (Int.negSucc 0) rfl
   let q325 := Oom.L q12
   have q326 := Oom.fuse_cancel _ _ _ _ _ _ q324 q325 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.ofNat 11) (Int.ofNat 1) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 12))
   have q328 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 496)
   have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.ofNat 4) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q331 := Oom.fuse_pos _ _ _ _ _ _ q330 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q114
   let q332 := max q18 (Nat.clog 2 1)
   have q333 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q332 + 1)))
   have q334 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L (Nat.clog 2 (X E))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q336 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (X E))) (Oom.dot (Int.ofNat 1) q35 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (logX E))
   have q337 := Oom.fuse_pos _ _ _ _ _ _ q335 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q336
   have q338 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.L (Nat.clog 2 (X E))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q339 := Oom.fuse_cancel _ _ _ _ _ _ q338 (Oom.L q18) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q340 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q341 := Oom.fuse_neg _ _ _ _ _ _ q340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q337
   have q342 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q18) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (X E))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _
     (hb E))) q341
   have q343 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L q18) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q345 := Oom.fuse_pos _ _ _ _ _ _ q344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q342)
   have q346 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.L q18) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q347 := Oom.L q332
   have q348 := Oom.fuse_cancel _ _ _ _ _ _ q346 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q350 := Oom.fuse_neg _ _ _ _ _ _ q349 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q345
   have q351 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 501)
   have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q354 := Oom.fuse_pos _ _ _ _ _ _ q353 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q114
   have q355 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q356 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q359 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q361 := Oom.fuse_pos _ _ _ _ _ _ q360 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q362 := Oom.fuse_neg _ _ _ _ _ _ q358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q361
   have q363 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q355)) q362
   have q364 := Oom.fuse_cancel _ _ _ _ _ _ q252 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q366 := Oom.fuse_pos _ _ _ _ _ _ q365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q354 (Oom.FM.Forward.toHolds _ _ q363)
   have q367 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q368 := Oom.fuse_cancel _ _ _ _ _ _ q367 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q370 := Oom.fuse_neg _ _ _ _ _ _ q369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q366
   let q371 := Oom.dot (Int.ofNat 1) (Oom.L q18) Oom.dotZ
   have q372 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q347 q371))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q347 (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q332)) q350 q370
   have q373 := Oom.fuse_cancel _ _ _ _ _ _ q69 q347 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q375 := Oom.fuse_pos _ _ _ _ _ _ q374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q372)
   have q376 := Oom.fuse_left _ _ _ _ _ _ q65 q347 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q377 := Oom.L (q332 + 1)
   have q378 := Oom.fuse_cancel _ _ _ _ _ _ q376 q377 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q380 := Oom.fuse_neg _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q375
   have q381 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q377 (Oom.dot (Int.ofNat 1) q347 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q377
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q333 q380 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q258 q377 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q257)
   have q382 := Oom.fuse_cancel _ _ _ _ _ _ q69 q377 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q383 := Oom.fuse_both _ _ _ _ _ _ q382 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q384 := Oom.fuse_pos _ _ _ _ _ _ q383 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q381)
   have q385 := Oom.fuse_left _ _ _ _ _ _ q65 q377 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 (Oom.L (Nat.clog 2 (E.b + 1))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q388 := Oom.fuse_neg _ _ _ _ _ _ q387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q384
   have q389 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (E.b + 1))) (Oom.dot (Int.ofNat 1) q377 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q388
   have q390 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L (Nat.clog 2 (E.b + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q391 := Oom.fuse_both _ _ _ _ _ _ q390 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q392 := Oom.fuse_pos _ _ _ _ _ _ q391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q389)
   have q393 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.L (Nat.clog 2 (E.b + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q394 := Oom.fuse_cancel _ _ _ _ _ _ q393 q325 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q395 := Oom.fuse_both _ _ _ _ _ _ q394 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q396 := Oom.fuse_neg _ _ _ _ _ _ q395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q392
   let q397 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (E.b + 1))) Oom.dotZ
   have q398 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q325 q397))) _ (Oom.Laws.L_leRow _ _ exponent_bound) q396
   have q399 := Oom.fuse_pos _ _ _ _ _ _ q327 rfl rfl rfl true _ q331 (Oom.FM.Forward.toHolds _ _ q398)
   let q401 := Oom.L q16
   let q402 := Oom.L q15
   have q405 := fun (q400 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q401 (Oom.dot (Int.ofNat 1) q402 q203)))) (q403 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q401 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q16)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q401 _ _ _ (@Oom.Order.step _ _ _ q402 _ q203 rfl) rfl) q400) q403
   have q406 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L q6) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q407 := Oom.fuse_right _ _ _ _ _ _ q406 q325 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q408 := Oom.fuse_left _ _ _ _ _ _ q407 q402 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 q401 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) rfl
   let q412 := Oom.L q14
   have q415 := fun (q411 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q402 (Oom.dot (Int.ofNat 1) q412 (Oom.dot (Int.ofNat 1) (Oom.L 1024) Oom.dotZ))))) (q413 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q402 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q15)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q402 _ _ _ (@Oom.Order.step _ _ _ q412 _ _ rfl) rfl) q411) q413
   have q416 := Oom.fuse_right _ _ _ _ _ _ q34 q325 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q417 := Oom.fuse_left _ _ _ _ _ _ q416 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q418 := Oom.fuse_left _ _ _ _ _ _ q417 q412 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q402 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) rfl
   have q421 := Oom.fuse_cancel _ _ _ _ _ _ q44 q325 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q422 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q412 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.negSucc 11) (Int.ofNat 2) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q425 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q14))
   have q426 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q427 := Oom.fuse_right _ _ _ _ _ _ q426 q325 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q428 := Oom.fuse_cancel _ _ _ _ _ _ q427 q412 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q429 := Oom.fuse_both _ _ _ _ _ _ q428 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q430 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q431 := peak fun (s : (i : E.T.I) → Fin (len E i) → Bool) => ∑ i : E.T.I, Int.natAbs (info E i (s i)).exponent.val
   let q432 := Oom.L (Nat.clog 2 (q431 + 1))
   have q433 := Oom.fuse_right _ _ _ _ _ _ q430 q432 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q434 := Oom.fuse_cancel _ _ _ _ _ _ q433 q325 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q436 := Oom.fuse_cancel _ _ _ _ _ _ q430 (Oom.L (Nat.clog 2 q431)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q438 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q440 := Oom.fuse_pos _ _ _ _ _ _ q439 rfl rfl rfl true _ Oom.miss_zero q256
   have q441 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (Nat.clog 2 q431))
   have q442 := Oom.fuse_pos _ _ _ _ _ _ q437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q440 q441
   have q445 := fun (q443 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q432 (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q431)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.C.addL q431 1) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q432 _ _ rfl) q443)
   have q446 := Oom.fuse_right _ _ _ _ _ _ q430 (Oom.L (Nat.clog 2 q431)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q447 := Oom.fuse_cancel _ _ _ _ _ _ q446 q432 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q449 := Oom.fuse_pos _ _ _ _ _ _ q448 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q442 (Oom.FM.Forward.toHolds _ _ q445)
   have q452 := fun (q450 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q325 (Oom.dot (Int.negSucc 0) q432 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q12 rfl) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q432 q325 _ _ rfl) q450)
   have q453 := Oom.fuse_pos _ _ _ _ _ _ q435 rfl rfl rfl true _ q449 (Oom.FM.Forward.toHolds _ _ q452)
   have q454 := Oom.fuse_neg _ _ _ _ _ _ q429 rfl rfl rfl false false q453
   have q455 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q13))
   let q456 := Oom.L q13
   have q457 := Oom.fuse_cancel _ _ _ _ _ _ q34 q325 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q458 := Oom.fuse_left _ _ _ _ _ _ q457 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q459 := Oom.fuse_cancel _ _ _ _ _ _ q458 q456 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q460 := Oom.fuse_both _ _ _ _ _ _ q459 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q461 := Oom.fuse_neg _ _ _ _ _ _ q460 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q44 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true))))
   have q462 := Oom.fuse_right _ _ _ _ _ _ q44 (Oom.L (Nat.clog 2 q431)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q463 := Oom.fuse_cancel _ _ _ _ _ _ q462 q432 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q464 := Oom.fuse_both _ _ _ _ _ _ q463 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q465 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (Nat.clog 2 q431)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q467 := Oom.fuse_pos _ _ _ _ _ _ q466 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q441
   have q468 := Oom.fuse_pos _ _ _ _ _ _ q464 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q467 (Oom.FM.Forward.toHolds _ _ q445)
   have q469 := Oom.fuse_right _ _ _ _ _ _ q44 q432 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q470 := Oom.fuse_cancel _ _ _ _ _ _ q469 q325 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q472 := Oom.fuse_pos _ _ _ _ _ _ q471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q468 (Oom.FM.Forward.toHolds _ _ q452)
   have q473 := Oom.fuse_cancel _ _ _ _ _ _ q416 q456 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q474 := Oom.fuse_both _ _ _ _ _ _ q473 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q475 := Oom.fuse_neg _ _ _ _ _ _ q474 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q472
   have q476 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q456 (Oom.dot (Int.ofNat 1) (Oom.L 2) (Oom.dot (Int.ofNat 1) q325 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q456 Oom.dotZ))) _ q455 q461 q475
   have q477 := Oom.fuse_cancel _ _ _ _ _ _ q421 q456 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q479 := Oom.fuse_pos _ _ _ _ _ _ q478 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q476)
   have q480 := Oom.fuse_left _ _ _ _ _ _ q416 q456 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q481 := Oom.fuse_cancel _ _ _ _ _ _ q480 q412 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q483 := Oom.fuse_neg _ _ _ _ _ _ q482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q479
   have q484 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q412 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q412
     (Oom.dot (Int.ofNat 1) q456 Oom.dotZ)))) _ q425 q454 q483
   have q485 := Oom.fuse_pos _ _ _ _ _ _ q424 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q44 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1024 rfl 10 (@Eq.refl Bool true)))) (Oom.FM.Forward.toHolds _ _ q484)
   have q486 := Oom.fuse_neg _ _ _ _ _ _ q420 rfl rfl rfl false false q485
   have q487 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 12)
   have q488 := Oom.fuse_cancel _ _ _ _ _ _ q487 (Oom.L (Nat.clog 2 q431)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q489 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.negSucc 12) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 11))
   have q490 := Oom.fuse_pos _ _ _ _ _ _ q489 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q441
   have q491 := Oom.fuse_both _ _ _ _ _ _ q463 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) rfl
   have q492 := Oom.fuse_pos _ _ _ _ _ _ q491 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q490 (Oom.FM.Forward.toHolds _ _ q445)
   have q493 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) rfl
   have q494 := Oom.fuse_pos _ _ _ _ _ _ q493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q492 (Oom.FM.Forward.toHolds _ _ q452)
   have q495 := Oom.fuse_cancel _ _ _ _ _ _ q416 q402 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q496 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.negSucc 0) (Int.ofNat 12) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
   have q497 := Oom.fuse_neg _ _ _ _ _ _ q496 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q494
   have q498 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q415 q486 q497)
   have q499 := Oom.fuse_cancel _ _ _ _ _ _ q421 q402 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q500 := Oom.fuse_both _ _ _ _ _ _ q499 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q501 := Oom.fuse_pos _ _ _ _ _ _ q500 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q498
   have q502 := Oom.fuse_neg _ _ _ _ _ _ q410 rfl rfl rfl false false q501
   have q503 := Oom.fuse_right _ _ _ _ _ _ q34 (Oom.L q6) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q504 := Oom.fuse_right _ _ _ _ _ _ q503 q325 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q505 := Oom.fuse_cancel _ _ _ _ _ _ q504 q401 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q506 := Oom.fuse_both _ _ _ _ _ _ q505 Oom.dotU (Int.negSucc 0) (Int.ofNat 12) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
   have q507 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L q6) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q508 := Oom.fuse_right _ _ _ _ _ _ q507 q432 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q509 := Oom.fuse_cancel _ _ _ _ _ _ q508 q325 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q510 := Oom.fuse_both _ _ _ _ _ _ q509 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
   have q511 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 11)
   have q512 := Oom.fuse_cancel _ _ _ _ _ _ q511 (Oom.L q6) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.negSucc 11) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q514 := Oom.fuse_pos _ _ _ _ _ _ q513 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base q6))
   have q515 := Oom.fuse_cancel _ _ _ _ _ _ q507 (Oom.L (Nat.clog 2 q431)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q516 := Oom.fuse_both _ _ _ _ _ _ q515 Oom.dotU (Int.negSucc 12) (Int.ofNat 1) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
   have q517 := Oom.fuse_pos _ _ _ _ _ _ q516 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q514 q441
   have q518 := Oom.fuse_right _ _ _ _ _ _ q507 (Oom.L (Nat.clog 2 q431)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q519 := Oom.fuse_cancel _ _ _ _ _ _ q518 q432 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
   have q521 := Oom.fuse_pos _ _ _ _ _ _ q520 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q517 (Oom.FM.Forward.toHolds _ _ q445)
   have q522 := Oom.fuse_pos _ _ _ _ _ _ q510 rfl rfl rfl true _ q521 (Oom.FM.Forward.toHolds _ _ q452)
   have q523 := Oom.fuse_neg _ _ _ _ _ _ q506 rfl rfl rfl false false q522
   have q524 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q405 q502 q523)
   have q525 := Oom.fuse_right _ _ _ _ _ _ q309 q325 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q526 := Oom.fuse_cancel _ _ _ _ _ _ q525 q401 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.negSucc 0) (Int.ofNat 12) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 11))
   have q528 := Oom.fuse_pos _ _ _ _ _ _ q527 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q399 q524
   have q529 := Oom.fuse_left _ _ _ _ _ _ q190 q401 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q530 := Oom.fuse_cancel _ _ _ _ _ _ q529 q191 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q532 := Oom.fuse_neg _ _ _ _ _ _ q531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q528
   have q533 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q191 (Oom.dot (Int.ofNat 1) q201 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q191
     (Oom.dot (Int.ofNat 1) q401 Oom.dotZ)))) _ q199 q322 q532
   have q534 := Oom.fuse_pos _ _ _ _ _ _ q198 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q533)
   have q535 := Oom.fuse_neg _ _ _ _ _ _ q194 rfl rfl rfl false false q534
   have q536 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1484)
   have q537 := Oom.fuse_cancel _ _ _ _ _ _ q536 q35 (Int.negSucc 2) (Int.ofNat 1) rfl
   have q538 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.ofNat 16) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q539 := Oom.fuse_pos _ _ _ _ _ _ q538 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q114
   have q540 := Oom.fuse_left _ _ _ _ _ _ q44 q35 (Int.negSucc 2) (Int.negSucc 2) rfl
   have q541 := Oom.fuse_cancel _ _ _ _ _ _ q540 (Oom.L q6) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q542 := Oom.fuse_both _ _ _ _ _ _ q541 Oom.dotU (Int.ofNat 15) (Int.ofNat 1) (Int.ofNat 16) rfl
   have q543 := Oom.fuse_pos _ _ _ _ _ _ q542 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q539 (Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base q6))
   let q545 := Oom.L q19
   let q546 := Oom.L (1 + q18)
   have q549 := fun (q544 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q545 (Oom.dot (Int.ofNat 1) q546 (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) Oom.dotZ))))) (q547 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q545 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q19)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q545 _ _ _ (@Oom.Order.step _ _ _ q546 _ _ rfl) rfl) q544) q547
   have q550 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + q18)))
   have q551 := Oom.fuse_cancel _ _ _ _ _ _ q258 q546 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q552 := Oom.fuse_both _ _ _ _ _ _ q551 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q553 := Oom.fuse_neg _ _ _ _ _ _ q552 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q257
   have q554 := Oom.fuse_cancel _ _ _ _ _ _ q346 q546 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q556 := Oom.fuse_neg _ _ _ _ _ _ q555 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q345
   have q557 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q546 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q546 q371))) _ q550 q553 q556
   have q558 := Oom.fuse_cancel _ _ _ _ _ _ q282 q546 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q559 := Oom.fuse_both _ _ _ _ _ _ q558 Oom.dotU (Int.negSucc 16) (Int.ofNat 1) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
   have q560 := Oom.fuse_pos _ _ _ _ _ _ q559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q246 (Oom.FM.Forward.toHolds _ _ q557)
   have q561 := Oom.fuse_left _ _ _ _ _ _ q239 q546 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q562 := Oom.fuse_cancel _ _ _ _ _ _ q561 q545 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q563 := Oom.fuse_both _ _ _ _ _ _ q562 Oom.dotU (Int.ofNat 0) (Int.ofNat 17) (Int.negSucc 16) (@Eq.refl ℤ (Int.negSucc 16))
   have q564 := Oom.fuse_neg _ _ _ _ _ _ q563 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q560
   have q565 := Oom.FM.Forward.lift2 _ _ _ q549 q564 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q65 q545 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q290)
   have q566 := Oom.fuse_left _ _ _ _ _ _ q295 (Oom.L q6) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q567 := Oom.fuse_cancel _ _ _ _ _ _ q566 q545 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q568 := Oom.fuse_both _ _ _ _ _ _ q567 Oom.dotU (Int.negSucc 1) (Int.ofNat 17) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q569 := Oom.fuse_pos _ _ _ _ _ _ q568 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q543 (Oom.FM.Forward.toHolds _ _ q565)
   have q570 := Oom.fuse_left _ _ _ _ _ _ q190 q545 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q571 := Oom.fuse_cancel _ _ _ _ _ _ q570 q162 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q572 := Oom.fuse_both _ _ _ _ _ _ q571 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q573 := Oom.fuse_neg _ _ _ _ _ _ q572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q569
   have q574 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q162 (Oom.dot (Int.ofNat 1) q191 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q162
     (Oom.dot (Int.ofNat 1) q545 Oom.dotZ)))) _ q188 q535 q573
   have q575 := Oom.fuse_pos _ _ _ _ _ _ q167 rfl rfl rfl true _ q187 (Oom.FM.Forward.toHolds _ _ q574)
   have q576 := Oom.fuse_left _ _ _ _ _ _ q38 q162 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q577 := Oom.fuse_cancel _ _ _ _ _ _ q576 q39 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q578 := Oom.fuse_both _ _ _ _ _ _ q577 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q579 := Oom.fuse_neg _ _ _ _ _ _ q578 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q575
   have q580 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q39 (Oom.dot (Int.ofNat 1) q51 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q39 (Oom.dot
     (Int.ofNat 1) q162 Oom.dotZ)))) _ q49 q161 q579
   have q581 := Oom.fuse_pos _ _ _ _ _ _ q48 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q580)
   have q582 := Oom.fuse_neg _ _ _ _ _ _ q43 rfl rfl rfl false false q581
   have q583 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 2499)
   have q584 := Oom.fuse_cancel _ _ _ _ _ _ q583 q35 (Int.negSucc 4) (Int.ofNat 1) rfl
   have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.ofNat 1) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q586 := Oom.fuse_pos _ _ _ _ _ _ q585 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q114
   have q587 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q588 := Oom.fuse_pos _ _ _ _ _ _ q587 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q586 (Oom.FM.Forward.toHolds _ _ q186)
   have q589 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q31))
   have q590 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q26))
   let q592 := Oom.L q22
   have q595 := fun (q591 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q592 (Oom.dot (Int.ofNat 1) q217 q203)))) (q593 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q592 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q22)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q592 _ _ _ (@Oom.Order.step _ _ _ q217 _ q203 rfl) rfl) q591) q593
   have q596 := Oom.fuse_left _ _ _ _ _ _ q207 q217 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q597 := Oom.fuse_cancel _ _ _ _ _ _ q596 q592 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q598 := Oom.fuse_both _ _ _ _ _ _ q597 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q599 := Oom.fuse_neg _ _ _ _ _ _ q598 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q224
   have q600 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
   have q601 := Oom.fuse_left _ _ _ _ _ _ q600 q35 (Int.negSucc 3) (Int.negSucc 0) rfl
   have q602 := Oom.fuse_cancel _ _ _ _ _ _ q601 (Oom.L q6) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q603 := Oom.fuse_both _ _ _ _ _ _ q602 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q604 := Oom.fuse_pos _ _ _ _ _ _ q603 rfl rfl rfl true _ q251 (Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base q6))
   have q605 := Oom.fuse_cancel _ _ _ _ _ _ q190 q592 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q606 := Oom.fuse_both _ _ _ _ _ _ q605 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q607 := Oom.fuse_neg _ _ _ _ _ _ q606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q604
   have q608 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q595 q599 q607)
   have q609 := Oom.fuse_cancel _ _ _ _ _ _ q196 q592 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q611 := Oom.fuse_pos _ _ _ _ _ _ q610 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q608
   let q612 := Oom.L q26
   have q613 := Oom.fuse_left _ _ _ _ _ _ q190 q592 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q614 := Oom.fuse_cancel _ _ _ _ _ _ q613 q612 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q615 := Oom.fuse_both _ _ _ _ _ _ q614 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q616 := Oom.fuse_neg _ _ _ _ _ _ q615 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q611
   have q617 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1495)
   have q618 := Oom.fuse_cancel _ _ _ _ _ _ q617 q35 (Int.negSucc 2) (Int.ofNat 1) rfl
   have q619 := Oom.fuse_both _ _ _ _ _ _ q618 Oom.dotU (Int.ofNat 5) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q620 := Oom.fuse_pos _ _ _ _ _ _ q619 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q114
   let q621 := Oom.L q23
   have q622 := Oom.fuse_cancel _ _ _ _ _ _ q393 q621 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q623 := Oom.fuse_both _ _ _ _ _ _ q622 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q624 := Oom.fuse_neg _ _ _ _ _ _ q623 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q392
   have q625 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q621 q397))) _ (Oom.Laws.L_leRow _ _ lo_bound) q624
   have q626 := Oom.fuse_cancel _ _ _ _ _ _ q295 q621 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q627 := Oom.fuse_both _ _ _ _ _ _ q626 Oom.dotU (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 5) rfl
   have q628 := Oom.fuse_pos _ _ _ _ _ _ q627 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q620 (Oom.FM.Forward.toHolds _ _ q625)
   let q630 := Oom.L q25
   let q631 := Oom.L q24
   have q634 := fun (q629 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q630 (Oom.dot (Int.ofNat 1) q631 q203)))) (q632 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q630 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q25)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q630 _ _ _ (@Oom.Order.step _ _ _ q631 _ q203 rfl) rfl) q629) q632
   have q635 := Oom.fuse_right _ _ _ _ _ _ q406 q621 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q636 := Oom.fuse_left _ _ _ _ _ _ q635 q631 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q637 := Oom.fuse_cancel _ _ _ _ _ _ q636 q630 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q638 := Oom.fuse_both _ _ _ _ _ _ q637 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q639 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q24))
   have q640 := Oom.fuse_cancel _ _ _ _ _ _ q34 q621 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q641 := Oom.fuse_left _ _ _ _ _ _ q640 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q642 := Oom.fuse_cancel _ _ _ _ _ _ q641 q631 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q643 := Oom.fuse_both _ _ _ _ _ _ q642 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q644 := Oom.fuse_neg _ _ _ _ _ _ q643 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q44 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 16 rfl 4 (@Eq.refl Bool true))))
   let q646 := peak fun (s : (i : E.T.I) → Fin (len E i) → Bool) => ∑ i : E.T.I, (info E i (s i)).lo.val
   let q647 := Oom.L (Nat.clog 2 (q646 + 1))
   have q649 := fun (q645 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q647 (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q646)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.C.addL q646 1) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q647 _ _ rfl) q645)
   have q650 := Oom.fuse_right _ _ _ _ _ _ q44 (Oom.L (Nat.clog 2 q646)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q651 := Oom.fuse_cancel _ _ _ _ _ _ q650 q647 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q652 := Oom.fuse_both _ _ _ _ _ _ q651 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q653 := Oom.fuse_cancel _ _ _ _ _ _ q600 (Oom.L (Nat.clog 2 q646)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q654 := Oom.fuse_both _ _ _ _ _ _ q653 Oom.dotU (Int.negSucc 4) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 3))
   have q655 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (Nat.clog 2 q646))
   have q656 := Oom.fuse_pos _ _ _ _ _ _ q654 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q655
   have q657 := Oom.fuse_pos _ _ _ _ _ _ q652 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q656 (Oom.FM.Forward.toHolds _ _ q649)
   have q660 := fun (q658 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q621 (Oom.dot (Int.negSucc 0) q647 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q23 rfl) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q647 q621 _ _ rfl) q658)
   have q661 := Oom.fuse_right _ _ _ _ _ _ q44 q647 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q662 := Oom.fuse_cancel _ _ _ _ _ _ q661 q621 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q663 := Oom.fuse_both _ _ _ _ _ _ q662 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q664 := Oom.fuse_pos _ _ _ _ _ _ q663 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q657 (Oom.FM.Forward.toHolds _ _ q660)
   have q665 := Oom.fuse_right _ _ _ _ _ _ q34 q621 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q666 := Oom.fuse_cancel _ _ _ _ _ _ q665 q631 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q667 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q668 := Oom.fuse_neg _ _ _ _ _ _ q667 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q664
   have q669 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q631 (Oom.dot (Int.ofNat 1) (Oom.L 16) (Oom.dot (Int.ofNat 1) q621 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q631 Oom.dotZ))) _ q639 q644 q668
   have q670 := Oom.fuse_cancel _ _ _ _ _ _ q44 q621 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q671 := Oom.fuse_cancel _ _ _ _ _ _ q670 q631 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q672 := Oom.fuse_both _ _ _ _ _ _ q671 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q673 := Oom.fuse_pos _ _ _ _ _ _ q672 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q669)
   have q674 := Oom.fuse_neg _ _ _ _ _ _ q638 rfl rfl rfl false false q673
   have q675 := Oom.fuse_cancel _ _ _ _ _ _ q507 (Oom.L (Nat.clog 2 q646)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.negSucc 4) (Int.ofNat 1) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q677 := Oom.fuse_cancel _ _ _ _ _ _ q323 (Oom.L q6) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q678 := Oom.fuse_both _ _ _ _ _ _ q677 Oom.dotU (Int.negSucc 3) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q679 := Oom.fuse_pos _ _ _ _ _ _ q678 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base q6))
   have q680 := Oom.fuse_pos _ _ _ _ _ _ q676 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q679 q655
   have q681 := Oom.fuse_right _ _ _ _ _ _ q507 (Oom.L (Nat.clog 2 q646)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q682 := Oom.fuse_cancel _ _ _ _ _ _ q681 q647 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q683 := Oom.fuse_both _ _ _ _ _ _ q682 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q684 := Oom.fuse_pos _ _ _ _ _ _ q683 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q680 (Oom.FM.Forward.toHolds _ _ q649)
   have q685 := Oom.fuse_right _ _ _ _ _ _ q507 q647 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q686 := Oom.fuse_cancel _ _ _ _ _ _ q685 q621 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q687 := Oom.fuse_both _ _ _ _ _ _ q686 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q688 := Oom.fuse_pos _ _ _ _ _ _ q687 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q684 (Oom.FM.Forward.toHolds _ _ q660)
   have q689 := Oom.fuse_right _ _ _ _ _ _ q503 q621 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q690 := Oom.fuse_cancel _ _ _ _ _ _ q689 q630 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q691 := Oom.fuse_both _ _ _ _ _ _ q690 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q692 := Oom.fuse_neg _ _ _ _ _ _ q691 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q688
   have q693 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q634 q674 q692)
   have q694 := Oom.fuse_right _ _ _ _ _ _ q309 q621 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q695 := Oom.fuse_cancel _ _ _ _ _ _ q694 q630 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q696 := Oom.fuse_both _ _ _ _ _ _ q695 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q697 := Oom.fuse_pos _ _ _ _ _ _ q696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q628 q693
   have q698 := Oom.fuse_left _ _ _ _ _ _ q190 q630 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q699 := Oom.fuse_cancel _ _ _ _ _ _ q698 q612 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q700 := Oom.fuse_both _ _ _ _ _ _ q699 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q701 := Oom.fuse_neg _ _ _ _ _ _ q700 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q697
   let q702 := Oom.dot (Int.ofNat 1) q592 Oom.dotZ
   have q703 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q612 q702))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q612 (Oom.dot
     (Int.ofNat 1) q630 Oom.dotZ)))) _ q590 q616 q701
   have q704 := Oom.fuse_cancel _ _ _ _ _ _ q196 q612 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q705 := Oom.fuse_both _ _ _ _ _ _ q704 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q706 := Oom.fuse_pos _ _ _ _ _ _ q705 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q703)
   let q707 := Oom.L q31
   have q708 := Oom.fuse_left _ _ _ _ _ _ q190 q612 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q709 := Oom.fuse_cancel _ _ _ _ _ _ q708 q707 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q710 := Oom.fuse_both _ _ _ _ _ _ q709 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q711 := Oom.fuse_neg _ _ _ _ _ _ q710 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q706
   have q712 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q30))
   let q713 := Oom.L q27
   have q714 := Oom.fuse_cancel _ _ _ _ _ _ q393 q713 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q716 := Oom.fuse_neg _ _ _ _ _ _ q715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q392
   have q717 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q713 q397))) _ (Oom.Laws.L_leRow _ _ hi_bound) q716
   have q718 := Oom.fuse_cancel _ _ _ _ _ _ q295 q713 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q719 := Oom.fuse_both _ _ _ _ _ _ q718 Oom.dotU (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 5) rfl
   have q720 := Oom.fuse_pos _ _ _ _ _ _ q719 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q620 (Oom.FM.Forward.toHolds _ _ q717)
   let q722 := Oom.L q29
   let q723 := Oom.L q28
   have q726 := fun (q721 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q722 (Oom.dot (Int.ofNat 1) q723 q203)))) (q724 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q722 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q29)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q722 _ _ _ (@Oom.Order.step _ _ _ q723 _ q203 rfl) rfl) q721) q724
   have q727 := Oom.fuse_right _ _ _ _ _ _ q406 q713 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q728 := Oom.fuse_left _ _ _ _ _ _ q727 q723 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q729 := Oom.fuse_cancel _ _ _ _ _ _ q728 q722 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q730 := Oom.fuse_both _ _ _ _ _ _ q729 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q731 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q28))
   have q732 := Oom.fuse_cancel _ _ _ _ _ _ q34 q713 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q733 := Oom.fuse_left _ _ _ _ _ _ q732 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q734 := Oom.fuse_cancel _ _ _ _ _ _ q733 q723 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q735 := Oom.fuse_both _ _ _ _ _ _ q734 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q736 := Oom.fuse_neg _ _ _ _ _ _ q735 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q44 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 16 rfl 4 (@Eq.refl Bool true))))
   let q738 := peak fun (s : (i : E.T.I) → Fin (len E i) → Bool) => ∑ i : E.T.I, (info E i (s i)).hi.val
   let q739 := Oom.L (Nat.clog 2 (q738 + 1))
   have q741 := fun (q737 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q739 (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q738)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.C.addL q738 1) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q739 _ _ rfl) q737)
   have q742 := Oom.fuse_right _ _ _ _ _ _ q44 (Oom.L (Nat.clog 2 q738)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q743 := Oom.fuse_cancel _ _ _ _ _ _ q742 q739 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q744 := Oom.fuse_both _ _ _ _ _ _ q743 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q745 := Oom.fuse_cancel _ _ _ _ _ _ q600 (Oom.L (Nat.clog 2 q738)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q746 := Oom.fuse_both _ _ _ _ _ _ q745 Oom.dotU (Int.negSucc 4) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 3))
   have q747 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (Nat.clog 2 q738))
   have q748 := Oom.fuse_pos _ _ _ _ _ _ q746 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q747
   have q749 := Oom.fuse_pos _ _ _ _ _ _ q744 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q748 (Oom.FM.Forward.toHolds _ _ q741)
   have q752 := fun (q750 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q713 (Oom.dot (Int.negSucc 0) q739 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q27 rfl) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q739 q713 _ _ rfl) q750)
   have q753 := Oom.fuse_right _ _ _ _ _ _ q44 q739 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q754 := Oom.fuse_cancel _ _ _ _ _ _ q753 q713 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q756 := Oom.fuse_pos _ _ _ _ _ _ q755 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q749 (Oom.FM.Forward.toHolds _ _ q752)
   have q757 := Oom.fuse_right _ _ _ _ _ _ q34 q713 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q758 := Oom.fuse_cancel _ _ _ _ _ _ q757 q723 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q759 := Oom.fuse_both _ _ _ _ _ _ q758 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q760 := Oom.fuse_neg _ _ _ _ _ _ q759 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q756
   have q761 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q723 (Oom.dot (Int.ofNat 1) (Oom.L 16) (Oom.dot (Int.ofNat 1) q713 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q723 Oom.dotZ))) _ q731 q736 q760
   have q762 := Oom.fuse_cancel _ _ _ _ _ _ q44 q713 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q763 := Oom.fuse_cancel _ _ _ _ _ _ q762 q723 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q764 := Oom.fuse_both _ _ _ _ _ _ q763 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q765 := Oom.fuse_pos _ _ _ _ _ _ q764 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q761)
   have q766 := Oom.fuse_neg _ _ _ _ _ _ q730 rfl rfl rfl false false q765
   have q767 := Oom.fuse_right _ _ _ _ _ _ q507 (Oom.L (Nat.clog 2 q738)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q768 := Oom.fuse_cancel _ _ _ _ _ _ q767 q739 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q769 := Oom.fuse_both _ _ _ _ _ _ q768 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q770 := Oom.fuse_cancel _ _ _ _ _ _ q507 (Oom.L (Nat.clog 2 q738)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q771 := Oom.fuse_both _ _ _ _ _ _ q770 Oom.dotU (Int.negSucc 4) (Int.ofNat 1) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q772 := Oom.fuse_pos _ _ _ _ _ _ q771 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q679 q747
   have q773 := Oom.fuse_pos _ _ _ _ _ _ q769 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q772 (Oom.FM.Forward.toHolds _ _ q741)
   have q774 := Oom.fuse_right _ _ _ _ _ _ q507 q739 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q775 := Oom.fuse_cancel _ _ _ _ _ _ q774 q713 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q776 := Oom.fuse_both _ _ _ _ _ _ q775 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q777 := Oom.fuse_pos _ _ _ _ _ _ q776 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q773 (Oom.FM.Forward.toHolds _ _ q752)
   have q778 := Oom.fuse_right _ _ _ _ _ _ q503 q713 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q779 := Oom.fuse_cancel _ _ _ _ _ _ q778 q722 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q780 := Oom.fuse_both _ _ _ _ _ _ q779 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q781 := Oom.fuse_neg _ _ _ _ _ _ q780 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q777
   have q782 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q726 q766 q781)
   have q783 := Oom.fuse_right _ _ _ _ _ _ q309 q713 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q784 := Oom.fuse_cancel _ _ _ _ _ _ q783 q722 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q785 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q786 := Oom.fuse_pos _ _ _ _ _ _ q785 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q720 q782
   let q787 := Oom.L q30
   have q788 := Oom.fuse_left _ _ _ _ _ _ q190 q722 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q789 := Oom.fuse_cancel _ _ _ _ _ _ q788 q787 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q790 := Oom.fuse_both _ _ _ _ _ _ q789 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q791 := Oom.fuse_neg _ _ _ _ _ _ q790 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q786
   have q792 := Oom.fuse_cancel _ _ _ _ _ _ q613 q787 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q793 := Oom.fuse_both _ _ _ _ _ _ q792 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q794 := Oom.fuse_neg _ _ _ _ _ _ q793 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q611
   have q795 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q787 q702))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q787 (Oom.dot
     (Int.ofNat 1) q722 Oom.dotZ)))) _ q712 q794 q791
   have q796 := Oom.fuse_cancel _ _ _ _ _ _ q196 q787 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q797 := Oom.fuse_both _ _ _ _ _ _ q796 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q798 := Oom.fuse_pos _ _ _ _ _ _ q797 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q795)
   have q799 := Oom.fuse_left _ _ _ _ _ _ q190 q787 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q800 := Oom.fuse_cancel _ _ _ _ _ _ q799 q707 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q801 := Oom.fuse_both _ _ _ _ _ _ q800 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q802 := Oom.fuse_neg _ _ _ _ _ _ q801 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q798
   have q803 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q707 (Oom.dot (Int.ofNat 1) q612 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q707
     (Oom.dot (Int.ofNat 1) q787 Oom.dotZ)))) _ q589 q711 q802
   have q804 := Oom.fuse_cancel _ _ _ _ _ _ q165 q707 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q805 := Oom.fuse_both _ _ _ _ _ _ q804 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q806 := Oom.fuse_pos _ _ _ _ _ _ q805 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q588 (Oom.FM.Forward.toHolds _ _ q803)
   have q807 := Oom.fuse_left _ _ _ _ _ _ q38 q707 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q808 := Oom.fuse_cancel _ _ _ _ _ _ q807 q41 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q809 := Oom.fuse_both _ _ _ _ _ _ q808 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q810 := Oom.fuse_neg _ _ _ _ _ _ q809 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q806
   have q811 := Oom.fuse_both _ _ _ _ _ _ q44 q35 (Int.ofNat 9) (Int.negSucc 9) (Int.negSucc 0) rfl
   have q812 := Oom.fuse_cancel _ _ _ _ _ _ q811 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q813 := Oom.fuse_cancel _ _ _ _ _ _ q812 q41 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q814 := Oom.fuse_both _ _ _ _ _ _ q813 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q815 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 498)
   have q816 := Oom.fuse_cancel _ _ _ _ _ _ q815 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q817 := Oom.fuse_both _ _ _ _ _ _ q816 Oom.dotU (Int.ofNat 2) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q818 := Oom.fuse_pos _ _ _ _ _ _ q817 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q114
   let q820 := Oom.L (X E * q2)
   have q823 := Oom.fuse_right _ _ _ _ _ _ q34 q35 (Int.negSucc 9) (Int.ofNat 10) rfl
   have q824 := Oom.fuse_right _ _ _ _ _ _ q823 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q825 := Oom.fuse_left _ _ _ _ _ _ q824 q820 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q826 := Oom.fuse_cancel _ _ _ _ _ _ q825 q41 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q827 := Oom.fuse_both _ _ _ _ _ _ q826 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q828 := Oom.fuse_cancel _ _ _ _ _ _ q44 q35 (Int.ofNat 10) (Int.negSucc 9) rfl
   have q829 := Oom.fuse_cancel _ _ _ _ _ _ q828 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q830 := Oom.fuse_cancel _ _ _ _ _ _ q829 q820 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q831 := Oom.fuse_both _ _ _ _ _ _ q830 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q836 := fun (q832 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q820 (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.negSucc 0) q37 Oom.dotZ))))) (q833 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q37 Oom.dotZ))) (q834 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
     (@Oom.Order.ins _ q820 _ _ _ (@Oom.Order.step _ _ q37 _ _ _ rfl) rfl) q832) q833 q834
   have q837 := Oom.fuse_cancel _ _ _ _ _ _ q823 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q838 := Oom.fuse_left _ _ _ _ _ _ q837 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q839 := Oom.fuse_cancel _ _ _ _ _ _ q838 q820 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q840 := Oom.fuse_both _ _ _ _ _ _ q839 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q841 := Oom.fuse_neg _ _ _ _ _ _ q840 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q828 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo _ _ q2 rfl 10 rfl (@Eq.refl Bool true))))
   have q842 := Oom.fuse_right _ _ _ _ _ _ q44 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q843 := Oom.fuse_cancel _ _ _ _ _ _ q842 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q844 := Oom.fuse_both _ _ _ _ _ _ q843 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q845 := Oom.fuse_pos _ _ _ _ _ _ q353 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q114
   have q846 := Oom.fuse_pos _ _ _ _ _ _ q844 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q845 (Oom.FM.Forward.toHolds _ _ q131)
   let q847 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q820 (Oom.dot (Int.negSucc 0) q37 (Oom.dot (Int.negSucc 9) q35 Oom.dotZ)))
   have q848 := Oom.FM.Forward.constImp (Oom.Miss false q847) _ q846
   have q849 := Oom.fuse_right _ _ _ _ _ _ q44 q35 (Int.negSucc 9) (Int.negSucc 9) rfl
   have q850 := Oom.fuse_cancel _ _ _ _ _ _ q849 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q851 := Oom.fuse_both _ _ _ _ _ _ q850 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q852 := Oom.fuse_pos _ _ _ _ _ _ q145 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q114
   have q853 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 10) (@Eq.refl Bool true)
   have q854 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 9) q35 Oom.dotZ))) q853
   have q855 := Oom.fuse_pos _ _ _ _ _ _ q851 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q852 q854
   have q856 := Oom.FM.Forward.constImp (Oom.Miss false q847) _ q855
   have q857 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q836 q841 q848 q856)
   have q858 := Oom.fuse_pos _ _ _ _ _ _ q831 rfl rfl rfl true _ Oom.miss_zero q857
   have q859 := Oom.fuse_neg _ _ _ _ _ _ q827 rfl rfl rfl true true q858
   have q863 := fun (q1 : Nat.lt (X E * q2) q32) => have q822 := (fun (q819 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q41 (Oom.dot (Int.negSucc 0) q820 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q820 q41 _ _ rfl) q819) :); have q860 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q822 q859) :);
     have q861 := (Oom.fuse_pos _ _ _ _ _ _ q814 rfl rfl rfl false _ q818 q860 :); (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q41 (Oom.dot (Int.ofNat 1) q39 Oom.dotZ)))) (Oom.Miss false
                                                                                      (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q41 (Oom.dot (Int.ofNat 1) q707 Oom.dotZ)))) _ q33 q582 q810 q861 :)
   exact Nat.le_of_not_gt q863)

lemma output_wire (s) :
    Gates (fun p : _ × _ × _ => E.output s p.1 p.2.1 p.2.2) (E.X * E.Y ^ 16) := by
  unfold output slots
  have gather := Ribbon.gather_wire E.power E.hw (E.size.trans E.hw)
    (E.bases.trans E.cover) E.logX E.higher
  (suffices q0 : (tally fun (i : E.M.A) => (tally fun (i : E.T.I) => OfNat.ofNat (nat_lit 0) + Y E ^ OfNat.ofNat (nat_lit 4) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + Ribbon.gatherFee (X E) (Y E)) + ((tally fun (i : E.T.I) =>
     OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + tally fun (i : E.M.A) => OfNat.ofNat (nat_lit 0)) + Y E ^ OfNat.ofNat (nat_lit 4)) + OfNat.ofNat (nat_lit 65536) * Nat.card E.T.I) ≤ X E * Y E ^ OfNat.ofNat
     (nat_lit 16) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q1 := E.M
      have q4 : (Cost (Deck.own (Tag E × Input E × BusMap E)) id 0) := @Cost.own (Tag E × Input E × BusMap E) instBusProd
      have q8 : (Finite E.T.I) := @Finite.of_fintype E.T.I E.T.finite
      have q10 : (Cost (Deck.own (Tag E × Input E × BusMap E)) (fun s => s.2.2) 0) := Cost.snd (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q4)
      have q12 : (∀ (q2 : q1.A), Cost (Deck.own (Tag E × Input E × BusMap E)) (fun (s : ((i : E.T.I) → Bits (len E i)) × Input E × BusMap E) => Ribbon.gather (fun (i : E.T.I) => (info E i (s.1 i)).width q2, s.2.2 q2).1 (fun (i : E.T.I) =>
        (info E i (s.1 i)).width q2, s.2.2 q2).2) ((tally fun (i : E.T.I) => OfNat.ofNat (nat_lit 0) + Y E ^ OfNat.ofNat (nat_lit 4) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + Ribbon.gatherFee (X E) (Y E)) :) := fun
        (q2 : q1.A) => have q7 : (∀ (q3 : E.T.I), Cost (Deck.own (Tag E × Input E × BusMap E)) (fun s => (info E q3 (s.1 q3)).width q2) (0 + Y E ^ 4 + 0) :) := (fun (q3 : E.T.I) =>
        have q5 : (Cost (Deck.own (Tag E × Input E × BusMap E)) (fun s => s.1 q3) 0) := (Cost.eval (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q4) q3 :);
        have q6 : (Cost (Deck.own (Tag E × Input E × BusMap E)) (fun s => (info E q3 (s.1 q3)).width) (0 + Y E ^ 4 + 0) :) := (Cost.map (Cost.map q5 (info_wire E q3)) (Key.bus_proj_width q1.A E.s E.s) :); (Cost.eval q6 q2 :) :);
        have q9 : (Cost (Deck.own (Tag E × Input E × BusMap E)) (fun (s : ((i : E.T.I) → Bits (len E i)) × Input E × BusMap E) (i : E.T.I) => (info E i (s.1 i)).width q2) (tally fun (i : E.T.I) => OfNat.ofNat (nat_lit 0) + Y E ^ OfNat.ofNat
          (nat_lit 4) + OfNat.ofNat (nat_lit 0)) :) := (@Cost.lam _ _ _ (@Finite.of_fintype E.T.I E.T.finite) _ _ _ _ q7 :);
        have q11 : (Cost (Deck.own (Tag E × Input E × BusMap E)) (fun (s : ((i : E.T.I) → Bits (len E i)) × Input E × BusMap E) => Ribbon.gather (fun (i : E.T.I) => (info E i (s.1 i)).width q2, s.2.2 q2).1 (fun (i : E.T.I) => (info E i
          (s.1 i)).width q2, s.2.2 q2).2) ((tally fun (i : E.T.I) => OfNat.ofNat (nat_lit 0) + Y E ^ OfNat.ofNat (nat_lit 4) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + Ribbon.gatherFee (X E) (Y E)) :) := (Cost.map (Cost.pair q9
        (Cost.eval q10 q2)) gather :); (q11 :)
      have q13 : (Finite q1.A) := @Finite.of_fintype q1.A q1.finA
      have q14 : (Cost (Deck.own (Tag E × Input E × BusMap E)) (fun (s : ((i : E.T.I) → Bits (len E i)) × Input E × BusMap E) (i : q1.A) => Ribbon.gather (fun (i_1 : E.T.I) => (info E i_1 (s.1 i_1)).width i, s.2.2 i).1 (fun (i_1 : E.T.I) =>
        (info E i_1 (s.1 i_1)).width i, s.2.2 i).2) (tally fun (i : q1.A) => (tally fun (i : E.T.I) => OfNat.ofNat (nat_lit 0) + Y E ^ OfNat.ofNat (nat_lit 4) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + Ribbon.gatherFee (X E)
        (Y E)) :) := @Cost.lam _ _ _ (@Finite.of_fintype q1.A q1.finA) _ _ _ _ q12
      have q16 : (Cost (Deck.add (Deck.own (Tag E × Input E × BusMap E)) fun s a => Ribbon.gather (fun i => (info E i (s.1 i)).width a) (s.2.2 a)) (fun s => s) 0) := @Cost.weaken _ _ _ (q1.A → E.T.I → Bits E.s) _ instBusForall _ (fun s =>
        s) q4 (fun s a => Ribbon.gather (fun i => (info E i (s.1 i)).width a) (s.2.2 a))
      have q19 : (Cost (Deck.add (Deck.own (Tag E × Input E × BusMap E)) fun s a => Ribbon.gather (fun i => (info E i (s.1 i)).width a) (s.2.2 a)) (fun s a => Ribbon.gather (fun i => (info E i (s.1 i)).width a) (s.2.2 a)) 0) := @Cost.last
        (Tag E × Input E × BusMap E) (q1.A → E.T.I → Bits E.s) instBusForall (Deck.own (Tag E × Input E × BusMap E)) (fun s a => Ribbon.gather (fun i => (info E i (s.1 i)).width a) (s.2.2 a))
      have q23 : (∀ (q15 : E.T.I), Cost (Deck.add (Deck.own (Tag E × Input E × BusMap E)) fun (s : Tag E × Input E × BusMap E) (a : q1.A) => Ribbon.gather (fun (i : E.T.I) => (info E i (s.1 i)).width a) (s.2.2 a)) (fun
        (s_1 : Tag E × Input E × BusMap E) => cellSign E s q15 (s_1.1 q15, pins E q15 s_1.2.1, fun (i : q1.A) => Ribbon.gather (fun (i_1 : E.T.I) => (info E i_1 (s_1.1 i_1)).width i) (s_1.2.2 i) q15).1 (s_1.1 q15, pins E q15 s_1.2.1, fun
        (i : q1.A) => Ribbon.gather (fun (i_1 : E.T.I) => (info E i_1 (s_1.1 i_1)).width i) (s_1.2.2 i) q15).2.1 (s_1.1 q15, pins E q15 s_1.2.1, fun (i : q1.A) => Ribbon.gather (fun (i_1 : E.T.I) => (info E i_1 (s_1.1 i_1)).width i)
        (s_1.2.2 i) q15).2.2) (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + tally fun (i : q1.A) => OfNat.ofNat (nat_lit 0)) + Y E ^ OfNat.ofNat (nat_lit 4)) :) := fun (q15 : E.T.I) =>
        have q17 : (Cost (Deck.add (Deck.own (Tag E × Input E × BusMap E)) fun s a => Ribbon.gather (fun i => (info E i (s.1 i)).width a) (s.2.2 a)) (fun s => pins E q15 s.2.1) (0 + 0)) := (Cost.map (Cost.fst (Cost.snd q16))
        (pins_wire E q15) :); have q20 : (∀ (q18 : q1.A), Cost (Deck.add (Deck.own (Tag E × Input E × BusMap E)) fun s a => Ribbon.gather (fun i => (info E i (s.1 i)).width a) (s.2.2 a)) (fun s => Ribbon.gather (fun i => (info E i
                                (s.1 i)).width q18) (s.2.2 q18) q15) 0) := (fun (q18 : q1.A) => Cost.eval (Cost.eval q19 q18) q15 :);
        have q21 : (Cost (Deck.add (Deck.own (Tag E × Input E × BusMap E)) fun (s : Tag E × Input E × BusMap E) (a : q1.A) => Ribbon.gather (fun (i : E.T.I) => (info E i (s.1 i)).width a) (s.2.2 a)) (fun (s : Tag E × Input E × BusMap E)
          (i : q1.A) => Ribbon.gather (fun (i_1 : E.T.I) => (info E i_1 (s.1 i_1)).width i) (s.2.2 i) q15) (tally fun (i : q1.A) => OfNat.ofNat (nat_lit 0))) := (@Cost.lam _ _ _ (@Finite.of_fintype q1.A q1.finA) _ _ _ _ q20 :);
        have q22 : (Cost (Deck.add (Deck.own (Tag E × Input E × BusMap E)) fun (s : Tag E × Input E × BusMap E) (a : q1.A) => Ribbon.gather (fun (i : E.T.I) => (info E i (s.1 i)).width a) (s.2.2 a)) (fun (s : Tag E × Input E × BusMap E) =>
          (s.1 q15, pins E q15 s.2.1, fun (i : q1.A) => Ribbon.gather (fun (i_1 : E.T.I) => (info E i_1 (s.1 i_1)).width i) (s.2.2 i) q15)) (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + tally fun
          (i : q1.A) => OfNat.ofNat (nat_lit 0)))) := (Cost.pair (Cost.eval (@Cost.fst _ _ _ _ _ _ _ _ q16) q15) (Cost.pair q17 q21) :); (Cost.map q22 (cell_wire E s q15) :)
      have q24 : (Cost (Deck.add (Deck.own (Tag E × Input E × BusMap E)) fun (s : Tag E × Input E × BusMap E) (a : q1.A) => Ribbon.gather (fun (i : E.T.I) => (info E i (s.1 i)).width a) (s.2.2 a)) (fun (s_1 : Tag E × Input E × BusMap E) =>
        ∏ i : E.T.I, (fun (i : E.T.I) => cellSign E s i (s_1.1 i, pins E i s_1.2.1, fun (i_1 : q1.A) => Ribbon.gather (fun (i : E.T.I) => (info E i (s_1.1 i)).width i_1) (s_1.2.2 i_1) i).1 (s_1.1 i, pins E i s_1.2.1, fun (i_1 : q1.A) =>
        Ribbon.gather (fun (i : E.T.I) => (info E i (s_1.1 i)).width i_1) (s_1.2.2 i_1) i).2.1 (s_1.1 i, pins E i s_1.2.1, fun (i_1 : q1.A) => Ribbon.gather (fun (i : E.T.I) => (info E i (s_1.1 i)).width i_1) (s_1.2.2 i_1) i).2.2) i)
        ((tally fun (i : E.T.I) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + tally fun (i : q1.A) => OfNat.ofNat (nat_lit 0)) + Y E ^ OfNat.ofNat (nat_lit 4)) + OfNat.ofNat
        (nat_lit 65536) * Nat.card E.T.I) :) := Cost.map (@Cost.lam _ _ _ q8 _ _ _ _ q23) (@Gates.prod_sign _ q8 Finset.univ)
      exact Cost.le (Cost.bind q14 q24) q0)); (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := Y E ^ 16
                                               let q3 := E.M
                                               have q4 := @Finite.of_fintype q3.A q3.finA
                                               have q5 := @Finite.of_fintype E.T.I E.T.finite
                                               let q6 := Y E ^ 4
                                               let q7 := 0 + q6 + 0
                                               let q8 := tally fun (i : E.T.I) => q7
                                               let q9 := q8 + 0
                                               let q10 := Ribbon.gatherFee (X E) (Y E)
                                               let q11 := q9 + q10
                                               let q12 := tally fun (i : q3.A) => q11
                                               let q13 := tally fun (i : q3.A) => OfNat.ofNat (nat_lit 0)
                                               let q14 := 0 + 0 + q13
                                               let q15 := 0 + q14
                                               let q16 := q15 + q6
                                               let q17 := tally fun (i : E.T.I) => q16
                                               let q18 := Nat.card E.T.I
                                               let q19 := q17 + 65536 * q18
                                               let q20 := q12 + q19
                                               have q21 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q20))
                                               have q22 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                               let q23 := Oom.L (Y E)
                                               have q24 := Oom.fuse_right _ _ _ _ _ _ q22 q23 (Int.ofNat 11) (Int.negSucc 10) rfl
                                               let q25 := Oom.L (X E)
                                               have q26 := Oom.fuse_right _ _ _ _ _ _ q24 q25 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q27 := Oom.L q12
                                               have q28 := Oom.fuse_left _ _ _ _ _ _ q26 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q29 := Oom.L q20
                                               have q30 := Oom.fuse_cancel _ _ _ _ _ _ q28 q29 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
                                               have q32 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                               have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q23 (Int.negSucc 10) (Int.ofNat 11) rfl
                                               have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q27 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               let q38 := Nat.card q3.A
                                               let q39 := peak fun (i : q3.A) => q11
                                               let q40 := Oom.L (q38 * q39)
                                               let q41 := Oom.L q39
                                               have q44 := fun (q37 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q40 (Oom.dot (Int.ofNat 1) q41 (Oom.dot (Int.ofNat 1) (Oom.L q38) Oom.dotZ)))))
                                                 (q42 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q40 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q38 q39 _ rfl) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q40 _ _ _ (@Oom.Order.step _ _ _ q41 _ _ rfl) rfl) q37) q42
                                               have q45 := Oom.fuse_left _ _ _ _ _ _ q26 (Oom.L q38) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q46 := Oom.fuse_left _ _ _ _ _ _ q45 q41 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q40 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q49 := Oom.fuse_both _ _ _ _ _ _ q32 q23 (Int.negSucc 10) (Int.ofNat 10) (Int.negSucc 0) rfl
                                               have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q51 := Oom.fuse_left _ _ _ _ _ _ q50 (Oom.L q38) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 q41 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q54 := Oom.fuse_right _ _ _ _ _ _ q22 q23 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q55 := Oom.fuse_left _ _ _ _ _ _ q54 (Oom.L (Job.base E.toJob)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 (Oom.L q38) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q58 := Oom.fuse_cancel _ _ _ _ _ _ q32 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L (Job.base E.toJob)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q61 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Job.base E.toJob)) (Oom.dot (Int.ofNat 1) q23 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (cover E))
                                               have q62 := Oom.fuse_pos _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q61
                                               have q63 := Oom.fuse_neg _ _ _ _ _ _ q57 rfl rfl rfl false false q62
                                               have q64 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q38) (Oom.dot (Int.ofNat 1) (Oom.L (Job.base E.toJob)) Oom.dotZ)))) _
                                                 (Oom.Laws.L_leRow _ _ (baseA E)) q63
                                               have q65 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L q38) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q67 := Oom.fuse_pos _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q64)
                                               have q69 := Oom.Laws.L_leRow _ _ (peak_le (fun (q68 : q3.A) => Nat.le_refl q11))
                                               have q70 := Oom.fuse_right _ _ _ _ _ _ q22 q23 (Int.ofNat 10) (Int.negSucc 9) rfl
                                               have q71 := Oom.fuse_right _ _ _ _ _ _ q70 q25 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q72 := Oom.L q11
                                               have q73 := Oom.fuse_left _ _ _ _ _ _ q71 q72 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 q41 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q76 := Oom.fuse_cancel _ _ _ _ _ _ q32 q23 (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 q72 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q80 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
                                               have q81 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 6)
                                               have q82 := Oom.fuse_both _ _ _ _ _ _ q81 q23 (Int.negSucc 9) (Int.ofNat 4) (Int.negSucc 0) rfl
                                               have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               let q84 := Oom.L q9
                                               have q85 := Oom.fuse_cancel _ _ _ _ _ _ q83 q84 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q87 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500)
                                               have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                               have q92 := fun (q90 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 500)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                                 (power E) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q23 _ _ rfl) q90)
                                               have q93 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 500 :))
                                               have q94 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 499) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 500)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 500)))
                                               have q95 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.V (shield 500)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
                                               have q97 := Oom.fuse_pos _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q94
                                               have q98 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.V (shield 500)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 (Oom.L (2 ^ shield 500) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                                               have q101 := Oom.fuse_neg _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q97
                                               have q102 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 500)) (Oom.dot (Int.negSucc 0) (Oom.V
                                                 (shield 500)) Oom.dotZ))) :) _ q93 q101
                                               have q103 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
                                               have q105 := Oom.fuse_pos _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q102)
                                               have q106 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                                               have q109 := Oom.fuse_neg _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q105
                                               have q110 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q92 q109)
                                               have q111 := Oom.fuse_pos _ _ _ _ _ _ q89 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q110
                                               have q112 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
                                               have q113 := Oom.fuse_right _ _ _ _ _ _ q22 q23 (Int.ofNat 4) (Int.negSucc 3) rfl
                                               have q114 := Oom.fuse_right _ _ _ _ _ _ q113 q25 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q115 := Oom.L q8
                                               have q116 := Oom.fuse_left _ _ _ _ _ _ q114 q115 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 q84 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q119 := Oom.fuse_cancel _ _ _ _ _ _ q32 q23 (Int.negSucc 3) (Int.ofNat 4) rfl
                                               have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q115 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q124 := peak fun (i : E.T.I) => q7
                                               let q125 := Oom.L (q18 * q124)
                                               let q126 := Oom.L q124
                                               let q127 := Oom.dot (Int.ofNat 1) (Oom.L q18) Oom.dotZ
                                               have q130 := fun (q123 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q125 (Oom.dot (Int.ofNat 1) q126 q127)))) (q128 : Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q125 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q18 q124 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q125 _ _ _
                                                 (@Oom.Order.step _ _ _ q126 _ q127 rfl) rfl) q123) q128
                                               have q131 := Oom.fuse_left _ _ _ _ _ _ q114 (Oom.L q18) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q132 := Oom.fuse_left _ _ _ _ _ _ q131 q126 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 q125 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q135 := Oom.fuse_left _ _ _ _ _ _ q119 q25 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q136 := Oom.fuse_left _ _ _ _ _ _ q135 (Oom.L q18) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q126 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q139 := Oom.fuse_right _ _ _ _ _ _ q22 q25 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q140 := Oom.fuse_left _ _ _ _ _ _ q139 (Oom.L E.w) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 (Oom.L q18) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q143 := Oom.fuse_cancel _ _ _ _ _ _ q32 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 (Oom.L E.w) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q146 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L E.w) (Oom.dot (Int.ofNat 1) q25 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (hw E))
                                               have q147 := Oom.fuse_pos _ _ _ _ _ _ q145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q146
                                               have q148 := Oom.fuse_neg _ _ _ _ _ _ q142 rfl rfl rfl false false q147
                                               have q149 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q18) (Oom.dot (Int.ofNat 1) (Oom.L E.w) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (size E)) q148
                                               have q150 := Oom.fuse_cancel _ _ _ _ _ _ q143 (Oom.L q18) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q152 := Oom.fuse_pos _ _ _ _ _ _ q151 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q149)
                                               have q154 := Oom.Laws.L_leRow _ _ (peak_le (fun (q153 : E.T.I) => Nat.le_refl q7))
                                               have q155 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
                                               have q156 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + q6)))
                                               have q157 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q6) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                               have q158 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 2001)
                                               have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q23 (Int.negSucc 3) (Int.ofNat 1) rfl
                                               have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                               have q161 := Oom.fuse_pos _ _ _ _ _ _ q160 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q110
                                               let q162 := Oom.L q6
                                               have q163 := Oom.fuse_cancel _ _ _ _ _ _ q113 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q165 := Oom.fuse_neg _ _ _ _ _ _ q164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q161
                                               let q166 := Oom.dot (Int.ofNat 4) q23 Oom.dotZ
                                               have q167 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q162 q166))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q162 Oom.dotZ))) _ q157 (@Oom.FM.Forward.trivialImp _) q165
                                               have q168 := Oom.fuse_cancel _ _ _ _ _ _ q119 q162 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q170 := Oom.fuse_pos _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q167)
                                               have q171 := Oom.fuse_left _ _ _ _ _ _ q113 q162 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q172 := Oom.L (0 + q6)
                                               have q173 := Oom.fuse_cancel _ _ _ _ _ _ q171 q172 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q175 := Oom.fuse_neg _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q170
                                               have q176 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q178 := Oom.fuse_pos _ _ _ _ _ _ q177 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                               have q179 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q172 q166))) _ q178
                                               let q180 := Oom.dot (Int.ofNat 1) q162 Oom.dotZ
                                               have q181 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q172 q180))) _ _ (And.right q156) q175 q179
                                               have q182 := Oom.fuse_cancel _ _ _ _ _ _ q119 q172 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q184 := Oom.fuse_pos _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q181)
                                               have q185 := Oom.fuse_left _ _ _ _ _ _ q113 q172 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q186 := Oom.L q7
                                               have q187 := Oom.fuse_cancel _ _ _ _ _ _ q185 q186 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q189 := Oom.fuse_neg _ _ _ _ _ _ q188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q184
                                               have q190 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q186 (Oom.dot (Int.ofNat 1) q172 Oom.dotZ)))) _ _ (And.left q155) q189
                                                 (@Oom.FM.Forward.constImp _ _ q178)
                                               have q191 := Oom.fuse_cancel _ _ _ _ _ _ q119 q186 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q193 := Oom.fuse_pos _ _ _ _ _ _ q192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q190)
                                               have q194 := Oom.fuse_left _ _ _ _ _ _ q113 q186 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 q126 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q197 := Oom.fuse_neg _ _ _ _ _ _ q196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q193
                                               have q198 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q126 (Oom.dot (Int.ofNat 1) q186 Oom.dotZ)))) _ q154 q197
                                               have q199 := Oom.fuse_pos _ _ _ _ _ _ q138 rfl rfl rfl true _ q152 (Oom.FM.Forward.toHolds _ _ q198)
                                               have q200 := Oom.fuse_neg _ _ _ _ _ _ q134 rfl rfl rfl false false q199
                                               have q201 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 2501)
                                               have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 q23 (Int.negSucc 4) (Int.ofNat 1) rfl
                                               have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                               have q204 := Oom.fuse_pos _ _ _ _ _ _ q203 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q110
                                               have q207 := fun (q205 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q25 (Oom.dot (Int.negSucc 0) q23 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (higher E)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q23 q25 _ _ rfl) q205)
                                               have q208 := Oom.fuse_both _ _ _ _ _ _ q32 q23 (Int.negSucc 3) (Int.negSucc 0) (Int.negSucc 4) rfl
                                               have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q211 := Oom.fuse_pos _ _ _ _ _ _ q210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q204 (Oom.FM.Forward.toHolds _ _ q207)
                                               have q212 := Oom.fuse_cancel _ _ _ _ _ _ q114 q125 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q214 := Oom.fuse_neg _ _ _ _ _ _ q213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q211
                                               have q215 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q130 q200 q214)
                                               have q216 := Oom.fuse_cancel _ _ _ _ _ _ q120 q125 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q218 := Oom.fuse_pos _ _ _ _ _ _ q217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q215
                                               let q219 := @Oom.L (@Finset.sum E.T.I ℕ _ (@Finset.univ E.T.I (Fintype.ofFinite E.T.I)) (fun i => q7))
                                               have q220 := Oom.fuse_left _ _ _ _ _ _ q114 q125 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 q219 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q223 := Oom.fuse_neg _ _ _ _ _ _ q222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q218
                                               have q224 := @Oom.sum_bound E.T.I (Fintype.ofFinite E.T.I) (fun i => q7)
                                               have q225 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q219 (Oom.dot (Int.ofNat 1) q125 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q224) q223
                                               have q226 := Oom.fuse_cancel _ _ _ _ _ _ q120 q219 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q228 := Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q225)
                                               have q229 := Oom.fuse_left _ _ _ _ _ _ q114 q219 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q115 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q232 := Oom.fuse_neg _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q228
                                               have q233 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q115 (Oom.dot (Int.ofNat 1) q219 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q8 _
                                                 (@Oom.eq_le q8 _ rfl)) q232
                                               have q234 := Oom.fuse_pos _ _ _ _ _ _ q122 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q233)
                                               have q235 := Oom.fuse_neg _ _ _ _ _ _ q118 rfl rfl rfl false false q234
                                               have q236 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q84 (Oom.dot (Int.ofNat 1) q115 Oom.dotZ)))) _ _ (And.left q112) q235
                                                 (@Oom.FM.Forward.constImp _ _ q178)
                                               have q237 := Oom.fuse_pos _ _ _ _ _ _ q86 rfl rfl rfl true _ q111 (Oom.FM.Forward.toHolds _ _ q236)
                                               have q238 := Oom.fuse_left _ _ _ _ _ _ q71 q84 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 q72 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q241 := Oom.fuse_neg _ _ _ _ _ _ q240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q237
                                               have q242 := Oom.Laws.L_leRow _ _ (Oom.eq_le q10 _ (@Eq.refl ℕ (X E * Y E ^ 10 :)))
                                               let q244 := Oom.L (X E * Y E ^ 10)
                                               let q245 := Oom.L (Y E ^ 10)
                                               have q247 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (X E * Y E ^ 10 :))
                                               have q249 := fun (q243 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q244 (Oom.dot (Int.ofNat 1) q245 (Oom.dot (Int.ofNat 1) q25 Oom.dotZ))))) (q246 : Oom.Miss false
                                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q244 Oom.dotZ))) => And.left q247 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q244 _ _ _
                                                 (@Oom.Order.step _ _ q25 q245 _ _ rfl) rfl) q243) q246
                                               have q250 := Oom.fuse_cancel _ _ _ _ _ _ q70 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q251 := Oom.fuse_left _ _ _ _ _ _ q250 q245 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q252 := Oom.fuse_cancel _ _ _ _ _ _ q251 q244 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q254 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (Y E ^ 10 :)) _ (@Eq.refl ℕ 10) (@Eq.refl Bool true)
                                               have q255 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 5001)
                                               have q256 := Oom.fuse_cancel _ _ _ _ _ _ q255 q23 (Int.negSucc 9) (Int.ofNat 1) rfl
                                               have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                               have q258 := Oom.fuse_pos _ _ _ _ _ _ q257 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q110
                                               have q259 := Oom.fuse_cancel _ _ _ _ _ _ q70 q245 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q261 := Oom.fuse_neg _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q258
                                               have q262 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q245 (Oom.dot (Int.ofNat 10) q23 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q245 Oom.dotZ))) _ q254 (@Oom.FM.Forward.trivialImp _) q261
                                               have q263 := Oom.fuse_cancel _ _ _ _ _ _ q76 q245 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q265 := Oom.fuse_pos _ _ _ _ _ _ q264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q262)
                                               have q266 := Oom.fuse_neg _ _ _ _ _ _ q253 rfl rfl rfl false false q265
                                               have q267 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 11) (Int.ofNat 5501)
                                               have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 q23 (Int.negSucc 10) (Int.ofNat 1) rfl
                                               have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                               have q270 := Oom.fuse_pos _ _ _ _ _ _ q269 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q110
                                               have q271 := Oom.fuse_both _ _ _ _ _ _ q32 q23 (Int.negSucc 9) (Int.negSucc 0) (Int.negSucc 10) rfl
                                               have q272 := Oom.fuse_cancel _ _ _ _ _ _ q271 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q273 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q274 := Oom.fuse_pos _ _ _ _ _ _ q273 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q270 (Oom.FM.Forward.toHolds _ _ q207)
                                               have q275 := Oom.fuse_cancel _ _ _ _ _ _ q71 q244 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q277 := Oom.fuse_neg _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q274
                                               have q278 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q249 q266 q277)
                                               have q279 := Oom.fuse_cancel _ _ _ _ _ _ q77 q244 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q281 := Oom.fuse_pos _ _ _ _ _ _ q280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q278
                                               let q282 := Oom.L q10
                                               have q283 := Oom.fuse_left _ _ _ _ _ _ q71 q244 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 q282 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q285 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q286 := Oom.fuse_neg _ _ _ _ _ _ q285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q281
                                               have q287 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q282 (Oom.dot (Int.ofNat 1) q244 Oom.dotZ)))) _ q242 q286
                                               have q288 := Oom.fuse_cancel _ _ _ _ _ _ q77 q282 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q290 := Oom.fuse_pos _ _ _ _ _ _ q289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q287)
                                               have q291 := Oom.fuse_left _ _ _ _ _ _ q71 q282 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 q72 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q294 := Oom.fuse_neg _ _ _ _ _ _ q293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q290
                                               have q295 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q72 (Oom.dot (Int.ofNat 1) q84 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q72 (Oom.dot (Int.ofNat 1) q282 Oom.dotZ)))) _ q80 q241 q294
                                               have q296 := Oom.fuse_pos _ _ _ _ _ _ q79 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q295)
                                               have q297 := Oom.fuse_neg _ _ _ _ _ _ q75 rfl rfl rfl false false q296
                                               have q298 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q41 (Oom.dot (Int.ofNat 1) q72 Oom.dotZ)))) _ q69 q297
                                               have q299 := Oom.fuse_pos _ _ _ _ _ _ q53 rfl rfl rfl true _ q67 (Oom.FM.Forward.toHolds _ _ q298)
                                               have q300 := Oom.fuse_neg _ _ _ _ _ _ q48 rfl rfl rfl false false q299
                                               have q301 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                               have q302 := Oom.fuse_both _ _ _ _ _ _ q301 q23 (Int.negSucc 10) (Int.negSucc 0) (Int.negSucc 5) rfl
                                               have q303 := Oom.fuse_cancel _ _ _ _ _ _ q302 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q305 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 3001)
                                               have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q23 (Int.negSucc 5) (Int.ofNat 1) rfl
                                               have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                               have q308 := Oom.fuse_pos _ _ _ _ _ _ q307 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q110
                                               have q309 := Oom.fuse_pos _ _ _ _ _ _ q304 rfl rfl rfl true _ q308 (Oom.FM.Forward.toHolds _ _ q207)
                                               have q310 := Oom.fuse_cancel _ _ _ _ _ _ q26 q40 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                               have q312 := Oom.fuse_neg _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q309
                                               have q313 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q44 q300 q312)
                                               have q314 := Oom.fuse_cancel _ _ _ _ _ _ q34 q40 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q316 := Oom.fuse_pos _ _ _ _ _ _ q315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q313
                                               let q317 := @Oom.L (@Finset.sum q3.A ℕ _ (@Finset.univ q3.A (Fintype.ofFinite q3.A)) (fun i => q11))
                                               have q318 := Oom.fuse_left _ _ _ _ _ _ q26 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q319 := Oom.fuse_cancel _ _ _ _ _ _ q318 q317 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q321 := Oom.fuse_neg _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q316
                                               have q322 := @Oom.sum_bound q3.A (Fintype.ofFinite q3.A) (fun i => q11)
                                               have q323 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q317 (Oom.dot (Int.ofNat 1) q40 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q322) q321
                                               have q324 := Oom.fuse_cancel _ _ _ _ _ _ q34 q317 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q325 := Oom.fuse_both _ _ _ _ _ _ q324 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q326 := Oom.fuse_pos _ _ _ _ _ _ q325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q323)
                                               have q327 := Oom.fuse_left _ _ _ _ _ _ q26 q317 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q328 := Oom.fuse_cancel _ _ _ _ _ _ q327 q27 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q329 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q330 := Oom.fuse_neg _ _ _ _ _ _ q329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q326
                                               have q331 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q27 (Oom.dot (Int.ofNat 1) q317 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q12 _
                                                 (@Oom.eq_le q12 _ rfl)) q330
                                               have q332 := Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q331)
                                               have q333 := Oom.fuse_neg _ _ _ _ _ _ q31 rfl rfl rfl false false q332
                                               have q334 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 7)
                                               have q335 := Oom.fuse_both _ _ _ _ _ _ q334 q23 (Int.negSucc 10) (Int.ofNat 4) (Int.negSucc 0) rfl
                                               have q336 := Oom.fuse_cancel _ _ _ _ _ _ q335 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               let q337 := Oom.L q19
                                               have q338 := Oom.fuse_cancel _ _ _ _ _ _ q336 q337 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q340 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q19))
                                               let q342 := peak fun (i : E.T.I) => q16
                                               let q343 := Oom.L (q18 * q342)
                                               let q344 := Oom.L q342
                                               have q347 := fun (q341 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q343 (Oom.dot (Int.ofNat 1) q344 q127)))) (q345 : Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q343 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q18 q342 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q343 _ _ _
                                                 (@Oom.Order.step _ _ _ q344 _ q127 rfl) rfl) q341) q345
                                               have q349 := Oom.Laws.L_leRow _ _ (peak_le (fun (q348 : E.T.I) => Nat.le_refl q16))
                                               have q350 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q16))
                                               have q351 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q15))
                                               have q352 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q14))
                                               have q353 := @Eq.refl ℕ (@Finset.sum q3.A ℕ _ (@Finset.univ q3.A (Fintype.ofFinite q3.A)) (fun i => 0))
                                               have q354 := @Eq.refl ℕ (q38 * peak fun (i : q3.A) => OfNat.ofNat (nat_lit 0))
                                               have q355 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q354))
                                               have q357 := Oom.Laws.L_leRow _ _ (peak_le (fun (q356 : q3.A) => Nat.le_refl 0))
                                               have q358 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q359 := Oom.fuse_cancel _ _ _ _ _ _ q358 (Oom.L (peak fun (i : q3.A) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q361 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                               have q362 := Oom.fuse_pos _ _ _ _ _ _ q361 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                               have q363 := Oom.fuse_neg _ _ _ _ _ _ q360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q362
                                               have q364 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : q3.A) => OfNat.ofNat (nat_lit 0))) (Oom.dot
                                                 (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ q357 q363
                                               have q365 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L (peak fun (i : q3.A) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q367 := Oom.fuse_pos _ _ _ _ _ _ q366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q364)
                                               let q368 := Oom.L (q38 * peak fun (i : q3.A) => OfNat.ofNat (nat_lit 0))
                                               let q369 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q368 Oom.dotZ)
                                               have q370 := Oom.FM.Forward.constImp (Oom.Miss false q369) _ q367
                                               have q371 := Oom.FM.Forward.lift2 (Oom.Miss false q369) _ _ q355 (@Oom.FM.Forward.trivialImp _) q370
                                               have q372 := Oom.fuse_cancel _ _ _ _ _ _ q32 q368 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                               have q374 := Oom.fuse_pos _ _ _ _ _ _ q373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q371)
                                               have q375 := Oom.fuse_left _ _ _ _ _ _ q22 q368 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q376 := Oom.fuse_cancel _ _ _ _ _ _ q375 (@Oom.L (@Finset.sum q3.A ℕ _ (@Finset.univ q3.A (Fintype.ofFinite q3.A)) (fun i => 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q378 := Oom.fuse_neg _ _ _ _ _ _ q377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q374
                                               have q379 := @Oom.sum_bound q3.A (Fintype.ofFinite q3.A) (fun i => 0)
                                               have q380 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum q3.A ℕ _ (@Finset.univ q3.A (Fintype.ofFinite q3.A)) (fun i =>
                                                 0))) (Oom.dot (Int.ofNat 1) q368 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q379) q378
                                               have q381 := Oom.fuse_cancel _ _ _ _ _ _ q32 (@Oom.L (@Finset.sum q3.A ℕ _ (@Finset.univ q3.A (Fintype.ofFinite q3.A)) (fun i => 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                               have q383 := Oom.fuse_pos _ _ _ _ _ _ q382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q380)
                                               have q384 := Oom.fuse_left _ _ _ _ _ _ q22 (@Oom.L (@Finset.sum q3.A ℕ _ (@Finset.univ q3.A (Fintype.ofFinite q3.A)) (fun i => 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 (Oom.L q13) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q387 := Oom.fuse_neg _ _ _ _ _ _ q386 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q383
                                               have q388 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L q13) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum q3.A ℕ _
                                                 (@Finset.univ q3.A (Fintype.ofFinite q3.A)) (fun i => 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le q13 _ q353)) q387
                                               have q389 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L q13) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                               have q391 := Oom.fuse_pos _ _ _ _ _ _ q390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q388)
                                               have q392 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L q13) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q393 := Oom.L q14
                                               have q394 := Oom.fuse_cancel _ _ _ _ _ _ q392 q393 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q395 := Oom.fuse_both _ _ _ _ _ _ q394 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q396 := Oom.fuse_neg _ _ _ _ _ _ q395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q391
                                               have q397 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                               have q398 := Oom.fuse_cancel _ _ _ _ _ _ q358 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q400 := Oom.fuse_neg _ _ _ _ _ _ q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q362
                                               have q401 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q178
                                               have q402 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                 (And.right q397) q400 q401
                                               have q403 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q405 := Oom.fuse_pos _ _ _ _ _ _ q404 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q402)
                                               have q406 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q393 Oom.dotZ))) _ q405
                                               have q407 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q393 (Oom.dot (Int.ofNat 1) (Oom.L q13) Oom.dotZ)))) _ _ (And.right q352) q396 q406
                                               have q408 := Oom.fuse_cancel _ _ _ _ _ _ q32 q393 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                               have q410 := Oom.fuse_pos _ _ _ _ _ _ q409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q407)
                                               have q411 := Oom.fuse_left _ _ _ _ _ _ q22 q393 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q412 := Oom.L q15
                                               have q413 := Oom.fuse_cancel _ _ _ _ _ _ q411 q412 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q415 := Oom.fuse_neg _ _ _ _ _ _ q414 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q410
                                               have q416 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q412 (Oom.dot (Int.ofNat 1) q393 Oom.dotZ)))) _ _ (And.right q351) q415
                                                 (@Oom.FM.Forward.constImp _ _ q178)
                                               have q417 := Oom.fuse_cancel _ _ _ _ _ _ q32 q412 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q419 := Oom.fuse_pos _ _ _ _ _ _ q418 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q416)
                                               let q420 := Oom.L q16
                                               have q421 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q420 q166))) _ q419
                                               have q422 := Oom.fuse_cancel _ _ _ _ _ _ q171 q420 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q423 := Oom.fuse_both _ _ _ _ _ _ q422 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q424 := Oom.fuse_neg _ _ _ _ _ _ q423 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q170
                                               have q425 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q420 q180))) _ _ (And.right q350) q424 q421
                                               have q426 := Oom.fuse_cancel _ _ _ _ _ _ q119 q420 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q427 := Oom.fuse_both _ _ _ _ _ _ q426 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q428 := Oom.fuse_pos _ _ _ _ _ _ q427 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q425)
                                               have q429 := Oom.fuse_left _ _ _ _ _ _ q113 q420 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q430 := Oom.fuse_cancel _ _ _ _ _ _ q429 q344 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q432 := Oom.fuse_neg _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q428
                                               have q433 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q344 (Oom.dot (Int.ofNat 1) q420 Oom.dotZ)))) _ q349 q432
                                               have q434 := Oom.fuse_cancel _ _ _ _ _ _ q136 q344 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q436 := Oom.fuse_pos _ _ _ _ _ _ q435 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q152 (Oom.FM.Forward.toHolds _ _ q433)
                                               have q437 := Oom.fuse_left _ _ _ _ _ _ q131 q344 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 q343 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q440 := Oom.fuse_neg _ _ _ _ _ _ q439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q436
                                               have q441 := Oom.FM.Forward.lift2 _ _ _ q347 q440 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q114 q343 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                                 (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q211)
                                               have q442 := Oom.fuse_cancel _ _ _ _ _ _ q120 q343 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q444 := Oom.fuse_pos _ _ _ _ _ _ q443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q441)
                                               let q445 := @Oom.L (@Finset.sum E.T.I ℕ _ (@Finset.univ E.T.I (Fintype.ofFinite E.T.I)) (fun i => q16))
                                               have q446 := Oom.fuse_left _ _ _ _ _ _ q114 q343 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q447 := Oom.fuse_cancel _ _ _ _ _ _ q446 q445 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q449 := Oom.fuse_neg _ _ _ _ _ _ q448 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q444
                                               have q450 := @Oom.sum_bound E.T.I (Fintype.ofFinite E.T.I) (fun i => q16)
                                               have q451 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q445 (Oom.dot (Int.ofNat 1) q343 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q450) q449
                                               have q452 := Oom.fuse_cancel _ _ _ _ _ _ q120 q445 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q454 := Oom.fuse_pos _ _ _ _ _ _ q453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q451)
                                               let q455 := Oom.L q17
                                               have q456 := Oom.fuse_left _ _ _ _ _ _ q114 q445 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q457 := Oom.fuse_cancel _ _ _ _ _ _ q456 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q459 := Oom.fuse_neg _ _ _ _ _ _ q458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q454
                                               have q460 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot (Int.ofNat 1) q445 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q17 _
                                                 (@Oom.eq_le q17 _ rfl)) q459
                                               have q461 := Oom.fuse_cancel _ _ _ _ _ _ q120 q455 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q463 := Oom.fuse_pos _ _ _ _ _ _ q462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q460)
                                               have q464 := Oom.fuse_left _ _ _ _ _ _ q114 q455 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q337 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q467 := Oom.fuse_neg _ _ _ _ _ _ q466 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q463
                                               have q468 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                                               have q469 := Oom.fuse_left _ _ _ _ _ _ q468 q23 (Int.negSucc 3) (Int.negSucc 0) rfl
                                               have q470 := Oom.fuse_cancel _ _ _ _ _ _ q469 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               let q471 := Oom.L (65536 * q18)
                                               have q472 := Oom.fuse_cancel _ _ _ _ _ _ q470 q471 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q473 := Oom.fuse_both _ _ _ _ _ _ q472 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.ofNat 4) rfl
                                               have q474 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 496)
                                               have q475 := Oom.fuse_cancel _ _ _ _ _ _ q474 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q476 := Oom.fuse_both _ _ _ _ _ _ q475 Oom.dotU (Int.ofNat 4) (Int.negSucc 499) (Int.negSucc 0) rfl
                                               have q477 := Oom.fuse_pos _ _ _ _ _ _ q476 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q110
                                               have q478 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (65536 * q18))
                                               have q479 := Oom.fuse_left _ _ _ _ _ _ q139 (Oom.L q18) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q480 := Oom.fuse_left _ _ _ _ _ _ q479 (Oom.L 65536) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q481 := Oom.fuse_cancel _ _ _ _ _ _ q480 q471 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
                                               have q483 := Oom.fuse_left _ _ _ _ _ _ q32 q25 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q484 := Oom.fuse_left _ _ _ _ _ _ q483 (Oom.L q18) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q485 := Oom.fuse_cancel _ _ _ _ _ _ q484 (Oom.L 65536) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.negSucc 15) (Int.ofNat 16) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q487 := Oom.fuse_pos _ _ _ _ _ _ q486 rfl rfl rfl true _ q152 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 65536 rfl 16 (@Eq.refl Bool true)))
                                               have q488 := Oom.fuse_neg _ _ _ _ _ _ q482 rfl rfl rfl false false q487
                                               have q489 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 517)
                                               have q490 := Oom.fuse_cancel _ _ _ _ _ _ q489 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q491 := Oom.fuse_both _ _ _ _ _ _ q490 Oom.dotU (Int.negSucc 16) (Int.negSucc 499) (Int.negSucc 0) rfl
                                               have q492 := Oom.fuse_pos _ _ _ _ _ _ q491 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q110
                                               have q493 := Oom.fuse_right _ _ _ _ _ _ q32 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q494 := Oom.fuse_cancel _ _ _ _ _ _ q493 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.negSucc 16) (Int.ofNat 0) (Int.negSucc 16) rfl
                                               have q496 := Oom.fuse_pos _ _ _ _ _ _ q495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q492 (Oom.FM.Forward.toHolds _ _ q207)
                                               have q497 := Oom.fuse_cancel _ _ _ _ _ _ q139 q471 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.negSucc 0) (Int.ofNat 16) (Int.negSucc 16) rfl
                                               have q499 := Oom.fuse_neg _ _ _ _ _ _ q498 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q496
                                               have q500 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q471 (Oom.dot (Int.ofNat 1) (Oom.L 65536) q127)))) (Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q471 Oom.dotZ))) _ (And.left q478) q488 q499
                                               have q501 := Oom.fuse_pos _ _ _ _ _ _ q473 rfl rfl rfl true _ q477 (Oom.FM.Forward.toHolds _ _ q500)
                                               have q502 := Oom.fuse_left _ _ _ _ _ _ q114 q471 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q503 := Oom.fuse_cancel _ _ _ _ _ _ q502 q337 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q504 := Oom.fuse_both _ _ _ _ _ _ q503 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q505 := Oom.fuse_neg _ _ _ _ _ _ q504 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q501
                                               have q506 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q337 (Oom.dot (Int.ofNat 1) q455 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q337 (Oom.dot (Int.ofNat 1) q471 Oom.dotZ)))) _ q340 q467 q505
                                               have q507 := Oom.fuse_pos _ _ _ _ _ _ q339 rfl rfl rfl true _ q111 (Oom.FM.Forward.toHolds _ _ q506)
                                               have q508 := Oom.fuse_left _ _ _ _ _ _ q26 q337 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q509 := Oom.fuse_cancel _ _ _ _ _ _ q508 q29 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q510 := Oom.fuse_both _ _ _ _ _ _ q509 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q511 := Oom.fuse_neg _ _ _ _ _ _ q510 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q507
                                               have q512 := Oom.fuse_both _ _ _ _ _ _ q32 q23 (Int.ofNat 11) (Int.negSucc 15) (Int.negSucc 4) rfl
                                               have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 q25 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q514 := Oom.fuse_cancel _ _ _ _ _ _ q513 q29 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                               have q516 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 2498)
                                               have q517 := Oom.fuse_cancel _ _ _ _ _ _ q516 q23 (Int.negSucc 4) (Int.ofNat 1) rfl
                                               have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 2) (Int.negSucc 499) (Int.negSucc 0) rfl
                                               have q519 := Oom.fuse_pos _ _ _ _ _ _ q518 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q110
                                               let q521 := Oom.L (X E * q2)
                                               have q524 := Oom.fuse_right _ _ _ _ _ _ q22 q23 (Int.negSucc 15) (Int.ofNat 16) rfl
                                               have q525 := Oom.fuse_right _ _ _ _ _ _ q524 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q526 := Oom.fuse_left _ _ _ _ _ _ q525 q521 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q527 := Oom.fuse_cancel _ _ _ _ _ _ q526 q29 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q528 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q529 := Oom.fuse_cancel _ _ _ _ _ _ q32 q23 (Int.ofNat 16) (Int.negSucc 15) rfl
                                               have q530 := Oom.fuse_cancel _ _ _ _ _ _ q529 q25 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q531 := Oom.fuse_cancel _ _ _ _ _ _ q530 q521 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q532 := Oom.fuse_both _ _ _ _ _ _ q531 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q537 := fun (q533 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q521 (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.negSucc 0) q25 Oom.dotZ)))))
                                                 (q534 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q25 Oom.dotZ))) (q535 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                 (Oom.L q2) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q521 _ _ _ (@Oom.Order.step _ _ q25 _ _ _ rfl) rfl) q533) q534 q535
                                               have q538 := Oom.fuse_cancel _ _ _ _ _ _ q524 q25 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q539 := Oom.fuse_left _ _ _ _ _ _ q538 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q540 := Oom.fuse_cancel _ _ _ _ _ _ q539 q521 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q541 := Oom.fuse_both _ _ _ _ _ _ q540 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q542 := Oom.fuse_neg _ _ _ _ _ _ q541 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q529 _ _ _ (@Eq.refl ℤ
                                                 (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _
                                                 (@Oom.Laws.L_powRow_lo _ _ q2 rfl 16 rfl (@Eq.refl Bool true))))
                                               have q543 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 501)
                                               have q544 := Oom.fuse_cancel _ _ _ _ _ _ q543 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q545 := Oom.fuse_both _ _ _ _ _ _ q544 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                               have q546 := Oom.fuse_pos _ _ _ _ _ _ q545 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q110
                                               have q547 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q548 := Oom.fuse_pos _ _ _ _ _ _ q547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q546 (Oom.FM.Forward.toHolds _ _ q207)
                                               let q549 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q521 (Oom.dot (Int.negSucc 0) q25 (Oom.dot (Int.negSucc 15) q23 Oom.dotZ)))
                                               have q550 := Oom.FM.Forward.constImp (Oom.Miss false q549) _ q548
                                               have q551 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 16) (Int.ofNat 8001)
                                               have q552 := Oom.fuse_cancel _ _ _ _ _ _ q551 q23 (Int.negSucc 15) (Int.ofNat 1) rfl
                                               have q553 := Oom.fuse_both _ _ _ _ _ _ q552 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                               have q554 := Oom.fuse_pos _ _ _ _ _ _ q553 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q110
                                               have q555 := Oom.fuse_right _ _ _ _ _ _ q32 q23 (Int.negSucc 15) (Int.negSucc 15) rfl
                                               have q556 := Oom.fuse_cancel _ _ _ _ _ _ q555 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q557 := Oom.fuse_both _ _ _ _ _ _ q556 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q558 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 16) (@Eq.refl Bool true)
                                               have q559 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 15) q23 Oom.dotZ))) q558
                                               have q560 := Oom.fuse_pos _ _ _ _ _ _ q557 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q554 q559
                                               have q561 := Oom.FM.Forward.constImp (Oom.Miss false q549) _ q560
                                               have q562 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q537 q542 q550 q561)
                                               have q563 := Oom.fuse_pos _ _ _ _ _ _ q532 rfl rfl rfl true _ Oom.miss_zero q562
                                               have q564 := Oom.fuse_neg _ _ _ _ _ _ q528 rfl rfl rfl true true q563
                                               have q568 := fun (q1 : Nat.lt (X E * q2) q20) => have q523 := (fun (q520 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q29 (Oom.dot (Int.negSucc 0) q521 Oom.dotZ)))) =>
                                                 And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q521 q29 _ _ rfl) q520) :); have q565 := (Oom.FM.Forward.toHolds _ _
                                                 (Oom.FM.Forward.lift1 _ _ q523 q564) :); have q566 := (Oom.fuse_pos _ _ _ _ _ _ q515 rfl rfl rfl false _ q519 q565 :);
                                                 (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q29 (Oom.dot (Int.ofNat 1) q27 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                                    (Oom.dot (Int.negSucc 0) q29 (Oom.dot (Int.ofNat 1) q337 Oom.dotZ)))) _ q21 q333 q511 q566 :)
                                               exact Nat.le_of_not_gt q568)

lemma sign_wire (s) :
    Gates (fun p : _ × _ × _ => E.form.sign s p.1 p.2.1 p.2.2) (E.X * E.Y ^ 40) := by
  simp only [form]
  have tags_wire : Gates E.tags 0 := Ribbon.static_wire rfl
  unfold emit checked keep Market.audible Market.Sees Market.tell Market.hear head
  (suffices q0 : (tally fun (i : Fin (headLen E)) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + ((tally fun (i : E.M.A) => OfNat.ofNat (nat_lit 0) + (((tally fun (i : Fin (Market.publicLen E.M (headLen E) i)) => OfNat.ofNat
     (nat_lit 0)) + tally fun (i : Fin (Market.publicLen E.M (headLen E) i)) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 2) * width (Bits (Market.publicLen E.M (headLen E) i))) + OfNat.ofNat
     (nat_lit 1)) + Nat.card E.M.A + (OfNat.ofNat (nat_lit 0) + X E * Y E ^ OfNat.ofNat (nat_lit 10) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width (Code E) + (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + tally fun
     (i : E.M.A) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + X E * Y E ^ OfNat.ofNat (nat_lit 16) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width SignType + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat
     (nat_lit 4) * width SignType) ≤ X E * Y E ^ OfNat.ofNat (nat_lit 40) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q1 := headLen E
      let q3 := E.M
      let q4 := Market.via q3 s
      have q5 := @Cost.own (Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w)) instBusProd
      have q6 := Cost.snd (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q5)
      let q7 := Market.publicLen q3 q1 q4
      have q11 := @Market.hear._proof_1 q3 q1 s
      have q12 := @Ribbon.take._proof_1 _ q7 (head_le E q4)
      have q13 : (∀ (q2 : Fin q1), Cost (α := Bool) (Deck.own (Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w))) (fun (s : Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w)) => s.2.2 q4 ⟨(⟨q2.val, q11 q2⟩ : Fin q7).val, q12
        ⟨q2.val, q11 q2⟩⟩) (OfNat.ofNat (nat_lit 0))) := fun (q2 : Fin q1) => have q8 := (@Market.hear._proof_1 q3 q1 s q2 :); let q9 : (Fin q7) := ((⟨q2.val, q8⟩ : (Fin q7)) :); have q10 := (@Ribbon.take._proof_1 _ q7 (head_le E q4) q9 :);
        (Cost.eval (Cost.eval q6 q4) (⟨q9.val, q10⟩) :)
      have q14 := head_le E q4
      have q15 := @Cost.lam (Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w)) (Fin q1) (Deck.own (Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w))) (@Finite.of_fintype (Fin q1) (Fin.fintype q1)) (fun i => Bool) _ (fun s i =>
        Ribbon.take q14 (s.2.2 q4) ⟨i.val, q11 i⟩) (fun i => 0) q13
      have q19 := @Cost.weaken _ _ _ (Tag E) _ instBusForall _ (fun s => s) q5 (fun s => DFunLike.coe (tags E) fun i => Ribbon.take q14 (s.2.2 q4) ⟨i.val, q11 i⟩)
      have q41 := @Market.tell._proof_4 q1 q3
      have q42 := head_le E
      have q43 : (∀ (q16 : q3.A), Cost (α := Prop) (Deck.add (α := Tag E) (Deck.own (Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w))) fun (s : Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w)) => DFunLike.coe (β := fun
        (x : Bits q1) => Tag E) (tags E) fun (i : Fin q1) => Ribbon.take q14 (s.2.2 q4) ⟨i.val, q11 i⟩) (fun (s_1 : Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w)) => (Market.At q3 s q16, (fun (i : Fin
        (Market.publicLen q3 q1 q16)) => Ribbon.take q14 (s_1.2.2 q4) (⟨(⟨i.val, q41 q16 i⟩ : Fin q1).val, q11 (⟨i.val, q41 q16 i⟩ : Fin q1)⟩ : Fin (head E q4)), Ribbon.take (q42 q16) (s_1.2.2 q16)).1 = (fun (i : Fin
        (Market.publicLen q3 q1 q16)) => Ribbon.take q14 (s_1.2.2 q4) (⟨(⟨i.val, q41 q16 i⟩ : Fin q1).val, q11 (⟨i.val, q41 q16 i⟩ : Fin q1)⟩ : Fin (head E q4)), Ribbon.take (q42 q16) (s_1.2.2 q16)).2).1 → (Market.At q3 s q16, (fun (i : Fin
        (Market.publicLen q3 q1 q16)) => Ribbon.take q14 (s_1.2.2 q4) (⟨(⟨i.val, q41 q16 i⟩ : Fin q1).val, q11 (⟨i.val, q41 q16 i⟩ : Fin q1)⟩ : Fin (head E q4)), Ribbon.take (q42 q16) (s_1.2.2 q16)).1 = (fun (i : Fin
        (Market.publicLen q3 q1 q16)) => Ribbon.take q14 (s_1.2.2 q4) (⟨(⟨i.val, q41 q16 i⟩ : Fin q1).val, q11 (⟨i.val, q41 q16 i⟩ : Fin q1)⟩ : Fin (head E q4)), Ribbon.take (q42 q16) (s_1.2.2 q16)).2).2) (OfNat.ofNat (nat_lit 0) + (((tally
        fun (i : Fin (Market.publicLen q3 q1 q16)) => OfNat.ofNat (nat_lit 0)) + tally fun (i : Fin (Market.publicLen q3 q1 q16)) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 2) * width (Bits
        (Market.publicLen q3 q1 q16))) + OfNat.ofNat (nat_lit 1))) := fun (q16 : q3.A) => let q18 := (Market.publicLen q3 q1 q16 :); have q26 := (@Market.tell._proof_4 q1 q3 q16 :);
        have q27 : (∀ (q17 : Fin q18), Cost (α := Bool) (Deck.add (α := Tag E) (Deck.own (Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w))) fun (s : Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w)) => DFunLike.coe (β := fun
          (x : Bits q1) => Tag E) (tags E) fun (i : Fin q1) => Ribbon.take q14 (s.2.2 q4) ⟨i.val, q11 i⟩) (fun (s : Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w)) => s.2.2 q4 ⟨(⟨(⟨q17.val, q26 q17⟩ : Fin q1).val, q11
          (⟨q17.val, q26 q17⟩ : Fin q1)⟩ : Fin q7).val, q12 ⟨(⟨q17.val, q26 q17⟩ : Fin q1).val, q11 ⟨q17.val, q26 q17⟩⟩⟩) (OfNat.ofNat (nat_lit 0))) := (fun (q17 : Fin q18) => have q20 := (@Market.tell._proof_4 q1 q3 q16 q17 :);
        let q21 : (Fin q1) := ((⟨q17.val, q20⟩ : (Fin q1)) :); have q22 := (@Market.hear._proof_1 q3 q1 s q21 :); let q23 : (Fin q7) := ((⟨q21.val, q22⟩ : (Fin q7)) :); have q24 := (@Ribbon.take._proof_1 _ q7 q14 q23 :); (Cost.eval
        (Cost.eval (Cost.snd (Cost.snd q19)) q4) (⟨q23.val, q24⟩) :) :); have q28 := (@Cost.lam _ _ _ (@Finite.of_fintype _ _) _ _ (fun (s : Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w)) (i : Fin q18) => Ribbon.take q14 (s.2.2 q4)
        ⟨(⟨i.val, q26 i⟩ : Fin q1).val, q11 ⟨i.val, q26 i⟩⟩) _ q27 :); have q32 := (fun (q29 : Fin q18) => have q30 := (@Ribbon.take._proof_1 _ q18 (head_le E q16) q29 :); (Cost.eval (@Cost.eval _ _ _ _ _ _ _ (Cost.snd (Cost.snd q19)) q16)
        (⟨q29.val, q30⟩) :) :); have q33 := (@Cost.lam _ _ _ (@Finite.of_fintype _ _) _ _ _ _ q32 :); have q34 := (head_le E q16 :); have q35 := (@Finite.of_fintype (Fin q18) (Fin.fintype q18) :); have q36 := (@Cost.pair
        (Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w)) (((tally fun (i : Fin q18) => OfNat.ofNat (nat_lit 0)) : ℕ) :) (((tally fun (i : Fin q18) => OfNat.ofNat (nat_lit 0)) : ℕ) :) (Bits q18) (Bits q18) _ _ (((Deck.add (Deck.own
        (Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w))) fun s => DFunLike.coe (tags E) fun i => Ribbon.take q14 (s.2.2 q4) ⟨i.val, q11 i⟩) : (Deck (Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w)))) :) (((fun
        (s : Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w)) (i : Fin q18) => Ribbon.take q14 (s.2.2 q4) ⟨(⟨i.val, q26 i⟩ : Fin q1).val, q11
        ⟨i.val, q26 i⟩⟩) : (Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w) → Fin q18 → Bool)) :) (((fun s => Ribbon.take q34 (s.2.2 q16)) : (Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w) → Bits q18)) :) q28 q33 :);
        have q38 := (@instFinitePinForall _ _ _ q35 (fun (q37 : Fin q18) => instFinitePinBool) :); have q39 := (@Cost.const (Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w)) Prop instBusProp (Deck.add (Deck.own
        (Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w))) fun s => DFunLike.coe (tags E) fun i => Ribbon.take q14 (s.2.2 q4) ⟨i.val, q11 i⟩) (Market.At q3 s q16) :); have q40 := (Cost.pair q39 (Cost.map q36
        (@Gates.eq_pin _ _ q38)) :); (Cost.map q40 Gates.impProp :)
      have q44 := @Cost.lam _ _ _ (@Finite.of_fintype q3.A q3.finA) _ _ _ _ q43
      have q45 := @Gates.allFin _ (@Finite.of_fintype q3.A q3.finA)
      have q46 := @Key.bus_pin _ (@Finite.of_fintype q3.A q3.finA) E.w E.b
      have q47 := Cost.map (@Cost.pair _ _ _ _ _ _ _ _ _ _ (@Cost.map _ _ _ _ _ _ _ _ _ _ (@Cost.last _ _ _ _ _) (@code_wire E)) (@Cost.fst _ _ _ _ _ _ _ _ q19)) (@Gates.eq_pin _ _ q46)
      have q51 := fun (q48 : q3.A) => have q49 := (@Ribbon.drop_wire E.w (Market.publicLen q3 q1 q48) :); (Cost.map (Cost.eval (Cost.snd (Cost.snd q19)) q48) q49 :)
      have q52 := @Cost.lam _ _ _ (@Finite.of_fintype q3.A q3.finA) _ _ _ _ q51
      have q53 := Cost.pair (@Cost.fst _ _ _ _ _ _ _ _ (Cost.snd q19)) q52
      have q54 := Cost.map (Cost.pair (@Cost.last _ _ _ _ _) q53) (output_wire E s)
      have q55 := @Cost.const (Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w)) SignType instBusSignType (Deck.add (Deck.own (Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w))) fun s => DFunLike.coe (tags E) fun i =>
        Ribbon.take q14 (s.2.2 q4) ⟨i.val, q11 i⟩) 0
      have q56 := @Cost.itePin _ _ _ _ _ _ _ _ _ _ _ instFinitePinSignType q47 q54 q55
      have q57 := @Cost.itePin _ _ _ _ _ _ _ _ (fun (s_1 : Key q3.A E.w E.b × Pins E.r.width × (q3.A → Bits E.w)) => Classical.propDecidable (∀ (a : q3.A), Market.At q3 s a → (fun (i : Fin (Market.publicLen q3 q1 a)) => Ribbon.take q14
        (s_1.2.2 q4) ⟨(⟨i.val, q41 a i⟩ : Fin q1).val, q11 ⟨i.val, q41 a i⟩⟩) = Ribbon.take (q42 a) (s_1.2.2 a))) _ _ instFinitePinSignType (Cost.map q44 q45) q56 q55
      exact Cost.le (Cost.bind (Cost.map q15 tags_wire) q57) q0))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Y E ^ 40
   have q3 := @Finite.of_fintype (Fin (headLen E)) (Fin.fintype (headLen E))
   let q4 := (tally fun (i : Fin (headLen E)) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0)
   let q5 := E.M
   have q6 := @Finite.of_fintype q5.A q5.finA
   let q7 := tally fun (i : q5.A) => OfNat.ofNat (nat_lit 0) + (((tally fun (i : Fin (Market.publicLen q5 (headLen E) i)) => OfNat.ofNat (nat_lit 0)) + tally fun (i : Fin (Market.publicLen q5 (headLen E) i)) => OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 2) * width (Fin (Market.publicLen q5 (headLen E) i) → Bool)) + OfNat.ofNat (nat_lit 1)
   let q8 := Nat.card q5.A
   let q9 := q7 + q8
   let q10 := Y E ^ 10
   let q11 := 0 + X E * q10
   let q12 := q11 + 0
   let q13 := width (Key q5.A E.w E.b)
   let q14 := 2 * q13
   let q15 := q12 + q14
   let q16 := tally fun (i : q5.A) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
   let q17 := 0 + q16
   let q18 := 0 + q17
   let q19 := Y E ^ 16
   let q20 := q18 + X E * q19
   let q21 := q20 + 0
   let q22 := q15 + q21
   let q23 := q22 + 4 * width SignType
   let q24 := q23 + 0
   let q25 := q9 + q24
   let q26 := q25 + 4 * width SignType
   let q27 := q4 + q26
   have q28 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q27))
   have q29 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   let q30 := Oom.L (Y E)
   have q31 := Oom.fuse_right _ _ _ _ _ _ q29 q30 (Int.ofNat 16) (Int.negSucc 15) rfl
   let q32 := Oom.L (X E)
   have q33 := Oom.fuse_right _ _ _ _ _ _ q31 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q34 := Oom.L q26
   have q35 := Oom.fuse_left _ _ _ _ _ _ q33 q34 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q36 := Oom.L q27
   have q37 := Oom.fuse_cancel _ _ _ _ _ _ q35 q36 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) rfl
   have q39 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q30 (Int.negSucc 15) (Int.ofNat 16) rfl
   have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q34 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
   have q44 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q26))
   have q45 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q25))
   have q46 := Oom.fuse_both _ _ _ _ _ _ q39 q30 (Int.negSucc 15) (Int.ofNat 1) (Int.negSucc 14) rfl
   have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
   let q48 := Oom.L q9
   have q49 := Oom.fuse_cancel _ _ _ _ _ _ q47 q48 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.negSucc 1) (Int.ofNat 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q51 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 15) (Int.ofNat 7499)
   have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 q30 (Int.negSucc 14) (Int.ofNat 1) rfl
   have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 1) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q56 := fun (q54 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q30 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 500)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (power E) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q30 _ _ rfl) q54)
   have q57 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 500 :))
   have q58 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 499) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 500)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 500)))
   have q59 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.V (shield 500)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
   have q61 := Oom.fuse_pos _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q58
   have q62 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.V (shield 500)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L (2 ^ shield 500) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
   have q65 := Oom.fuse_neg _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q61
   have q66 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 500)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 500)) Oom.dotZ))) :) _ q57 q65
   have q67 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
   have q69 := Oom.fuse_pos _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q66)
   have q70 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
   have q73 := Oom.fuse_neg _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q69
   have q74 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q56 q73)
   have q75 := Oom.fuse_pos _ _ _ _ _ _ q53 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q74
   have q76 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
   have q77 := Oom.fuse_right _ _ _ _ _ _ q29 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q78 := Oom.fuse_right _ _ _ _ _ _ q77 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q79 := Oom.L q7
   have q80 := Oom.fuse_left _ _ _ _ _ _ q78 q79 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q48 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) rfl
   have q83 := Oom.fuse_cancel _ _ _ _ _ _ q39 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q79 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q88 := peak fun (i : q5.A) => OfNat.ofNat (nat_lit 0) + (((tally fun (i : Fin (Market.publicLen q5 (headLen E) i)) => OfNat.ofNat (nat_lit 0)) + tally fun (i : Fin (Market.publicLen q5 (headLen E) i)) => OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 2) * width (Fin (Market.publicLen q5 (headLen E) i) → Bool)) + OfNat.ofNat (nat_lit 1)
   let q89 := Oom.L (q8 * q88)
   let q90 := Oom.L q88
   let q91 := Oom.dot (Int.ofNat 1) (Oom.L q8) Oom.dotZ
   have q94 := fun (q87 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q89 (Oom.dot (Int.ofNat 1) q90 q91)))) (q92 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q89 Oom.dotZ))) =>
     And.left (@Oom.Laws.L_mulRow_up q8 q88 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q89 _ _ _ (@Oom.Order.step _ _ _ q90 _ q91 rfl) rfl) q87) q92
   have q95 := Oom.fuse_left _ _ _ _ _ _ q78 (Oom.L q8) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q96 := Oom.fuse_left _ _ _ _ _ _ q95 q90 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 q89 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q99 := Oom.fuse_left _ _ _ _ _ _ q39 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q101 := Oom.fuse_left _ _ _ _ _ _ q100 (Oom.L q8) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 q90 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q104 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (Job.base E.toJob)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q106 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Job.base E.toJob)) (Oom.dot (Int.ofNat 1) q30 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (cover E))
   have q107 := Oom.fuse_pos _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q106
   have q108 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.L (Job.base E.toJob)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 (Oom.L q8) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q111 := Oom.fuse_neg _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q107
   have q112 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q8) (Oom.dot (Int.ofNat 1) (Oom.L (Job.base E.toJob)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (baseA E)) q111
   have q113 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L q8) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q115 := Oom.fuse_pos _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q112)
   let q129 := E.w * 0
   let q130 := q129 + q129
   let q131 := E.w * width Bool
   let q132 := q130 + 2 * q131
   let q133 := 0 + q132
   have q134 : (∀ (q116 : q5.A), OfNat.ofNat (nat_lit 0) + (((tally fun (i : Fin (Market.publicLen q5 (headLen E) q116)) => OfNat.ofNat (nat_lit 0)) + tally fun (i : Fin (Market.publicLen q5 (headLen E) q116)) => OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 2) * width (Fin (Market.publicLen q5 (headLen E) q116) → Bool)) + OfNat.ofNat (nat_lit 1) ≤ q133 + OfNat.ofNat (nat_lit 1)) := fun (q116 : q5.A) => let q117 := (Market.publicLen q5
     (headLen E) q116 :); have q118 := (@Finite.of_fintype (Fin q117) (Fin.fintype q117) :); have q119 := (@Eq.refl ℕ (@Finset.sum (Fin q117) ℕ _ (@Finset.univ (Fin q117) (Fintype.ofFinite (Fin q117))) (fun i => 0)) :);
     have q120 := (Oom.eq_le (tally fun (i : Fin q117) => OfNat.ofNat (nat_lit 0)) _ q119 :); have q121 := (@Nat.le_trans q117 _ _ (head_le E q116) (Nat.le_refl E.w) :); have q122 := (Nat.le_trans (@Oom.eq_le _ q117
     (@Nat.card_fin q117)) q121 :); have q124 := (Oom.Push.mul _ _ _ _ q122 (peak_le (fun (q123 : Fin q117) => Nat.le_refl 0)) :); have q125 := (@Oom.sum_bound (Fin q117) (Fintype.ofFinite (Fin q117)) (fun i => 0) :);
     have q126 := (Oom.Push.add _ _ _ _ (Nat.le_trans q120 (Nat.le_trans q125 q124)) (Nat.le_trans q120 (Nat.le_trans q125 q124)) :); have q127 := (Oom.Push.mul _ _ _ _ (Nat.le_refl 2) (@Nat.le_trans _ _ _ (@Oom.eq_le _ _
     (@width_fun Bool _ _ q118 instFinitePinBool)) (@Oom.Push.mul _ _ _ _ q122 (@Nat.le_refl _))) :); have q128 := (Oom.Push.add _ _ _ _ (Nat.le_refl 0) (Oom.Push.add _ _ _ _ q126 q127) :); (Oom.Push.add _ _ _ _ q128 (Nat.le_refl 1) :)
   have q135 := Oom.fuse_right _ _ _ _ _ _ q29 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q136 := Oom.L (q133 + 1)
   have q137 := Oom.fuse_left _ _ _ _ _ _ q135 q136 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q90 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q140 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q133 + 1)))
   have q141 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q133))
   have q142 := And.right (And.right (@Oom.Laws.L_add_up q130 _ q132 rfl))
   let q144 := Oom.L (2 * q131)
   let q145 := Oom.L q131
   have q148 := fun (q143 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q144 (Oom.dot (Int.ofNat 1) q145 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q146 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q144 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q131 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q144 _ _ _ (@Oom.Order.step _ _ _ q145 _ _ rfl) rfl) q143) q146
   have q149 := Oom.fuse_left _ _ _ _ _ _ q135 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q150 := Oom.fuse_left _ _ _ _ _ _ q149 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 q144 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q153 := Oom.fuse_cancel _ _ _ _ _ _ q39 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q154 := Oom.fuse_left _ _ _ _ _ _ q153 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q145 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q160 := fun (q157 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q145 (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L E.w) Oom.dotZ))))) (q158 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q145 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q131)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q145 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q157) q158
   have q161 := Oom.fuse_left _ _ _ _ _ _ q135 (Oom.L E.w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q162 := Oom.fuse_left _ _ _ _ _ _ q161 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 q145 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q165 := Oom.fuse_left _ _ _ _ _ _ q39 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q166 := Oom.fuse_left _ _ _ _ _ _ q165 (Oom.L E.w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q169 := Oom.fuse_cancel _ _ _ _ _ _ q153 (Oom.L E.w) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q171 := Oom.dot (Int.ofNat 1) q32 Oom.dotZ
   have q172 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L E.w) q171)) (Oom.Laws.L_leRow _ _ (hw E))
   have q173 := Oom.fuse_pos _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q172
   have q174 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q175 := Oom.fuse_cancel _ _ _ _ _ _ q174 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q177 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q179 := Oom.fuse_pos _ _ _ _ _ _ q178 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
   have q180 := Oom.fuse_neg _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q179
   have q181 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q180
   have q182 := Oom.fuse_pos _ _ _ _ _ _ q168 rfl rfl rfl true _ q173 (Oom.FM.Forward.toHolds _ _ q181)
   have q183 := Oom.fuse_neg _ _ _ _ _ _ q164 rfl rfl rfl false false q182
   have q184 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 501)
   have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q187 := Oom.fuse_pos _ _ _ _ _ _ q186 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q74
   have q190 := fun (q188 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.negSucc 0) q30 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (higher E) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q30 q32 _ _ rfl) q188)
   have q191 := Oom.fuse_right _ _ _ _ _ _ q39 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q194 := Oom.fuse_pos _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q187 (Oom.FM.Forward.toHolds _ _ q190)
   have q195 := Oom.fuse_cancel _ _ _ _ _ _ q135 q145 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q197 := Oom.fuse_neg _ _ _ _ _ _ q196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q194
   have q198 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q160 q183 q197)
   have q199 := Oom.fuse_pos _ _ _ _ _ _ q156 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q39 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))) q198
   have q200 := Oom.fuse_neg _ _ _ _ _ _ q152 rfl rfl rfl false false q199
   have q201 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 502)
   have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.negSucc 1) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q204 := Oom.fuse_pos _ _ _ _ _ _ q203 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q74
   have q205 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
   have q206 := Oom.fuse_pos _ _ _ _ _ _ q205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q204 (Oom.FM.Forward.toHolds _ _ q190)
   have q207 := Oom.fuse_cancel _ _ _ _ _ _ q135 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q209 := Oom.fuse_neg _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q206
   have q210 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q148 q200 q209)
   have q211 := Oom.fuse_cancel _ _ _ _ _ _ q153 q144 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q213 := Oom.fuse_pos _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q210
   have q214 := Oom.fuse_left _ _ _ _ _ _ q135 q144 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q215 := Oom.L q132
   have q216 := Oom.fuse_cancel _ _ _ _ _ _ q214 q215 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q218 := Oom.fuse_neg _ _ _ _ _ _ q217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q213
   have q219 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q130))
   have q220 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q129))
   let q221 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q129) Oom.dotZ)
   have q222 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q224 := Oom.fuse_pos _ _ _ _ _ _ q223 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q225 := Oom.FM.Forward.constImp (Oom.Miss false q221) _ q224
   have q226 := Oom.FM.Forward.lift2 (Oom.Miss false q221) _ _ (And.right q220) (@Oom.FM.Forward.trivialImp _) q225
   have q227 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L q129) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q229 := Oom.fuse_pos _ _ _ _ _ _ q228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q226)
   have q230 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.L q129) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q231 := Oom.L q130
   have q232 := Oom.fuse_cancel _ _ _ _ _ _ q230 q231 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q234 := Oom.fuse_neg _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q229
   have q235 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q231 (Oom.dot (Int.ofNat 1) (Oom.L q129) Oom.dotZ)))) _ _ (And.right q219) q234 (@Oom.FM.Forward.constImp _ _
     (@Oom.fuse_pos _ _ _ _ q221 _ (@Oom.fuse_both _ _ _ _ _ _ q227 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl)
     (Oom.FM.Forward.toHolds _ _ q226)))
   have q236 := Oom.fuse_cancel _ _ _ _ _ _ q39 q231 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q238 := Oom.fuse_pos _ _ _ _ _ _ q237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q235)
   have q239 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q215 q171))) _ q238
   have q240 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q215 (Oom.dot (Int.ofNat 1) q144 Oom.dotZ)))) _ _ q142 q218 q239
   have q241 := Oom.fuse_cancel _ _ _ _ _ _ q153 q215 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q243 := Oom.fuse_pos _ _ _ _ _ _ q242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q240)
   have q244 := Oom.fuse_left _ _ _ _ _ _ q135 q215 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q245 := Oom.L q133
   have q246 := Oom.fuse_cancel _ _ _ _ _ _ q244 q245 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q248 := Oom.fuse_neg _ _ _ _ _ _ q247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q243
   have q249 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q245 (Oom.dot (Int.ofNat 1) q215 Oom.dotZ)))) _ _ (And.right q141) q248 (@Oom.FM.Forward.constImp _ _ q224)
   have q250 := Oom.fuse_cancel _ _ _ _ _ _ q153 q245 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q252 := Oom.fuse_pos _ _ _ _ _ _ q251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q249)
   have q253 := Oom.fuse_left _ _ _ _ _ _ q135 q245 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q254 := Oom.fuse_cancel _ _ _ _ _ _ q253 q136 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q256 := Oom.fuse_neg _ _ _ _ _ _ q255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q252
   have q257 := Oom.fuse_left _ _ _ _ _ _ q135 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 q136 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q260 := Oom.fuse_cancel _ _ _ _ _ _ q165 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q262 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   have q263 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q262
   have q264 := Oom.fuse_pos _ _ _ _ _ _ q261 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q194 q263
   have q265 := Oom.fuse_neg _ _ _ _ _ _ q259 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q264
   have q266 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q136 (Oom.dot (Int.ofNat 1) q245 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q136
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q140 q256 q265
   have q267 := Oom.fuse_cancel _ _ _ _ _ _ q153 q136 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q269 := Oom.fuse_pos _ _ _ _ _ _ q268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q266)
   have q270 := Oom.fuse_neg _ _ _ _ _ _ q139 rfl rfl rfl false false q269
   have q271 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q90 (Oom.dot (Int.ofNat 1) q136 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q134)) q270
   have q272 := Oom.fuse_pos _ _ _ _ _ _ q103 rfl rfl rfl true _ q115 (Oom.FM.Forward.toHolds _ _ q271)
   have q273 := Oom.fuse_neg _ _ _ _ _ _ q98 rfl rfl rfl false false q272
   have q274 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1003)
   have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 q30 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.negSucc 2) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q277 := Oom.fuse_pos _ _ _ _ _ _ q276 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q74
   have q278 := Oom.fuse_both _ _ _ _ _ _ q39 q30 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
   have q279 := Oom.fuse_cancel _ _ _ _ _ _ q278 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
   have q281 := Oom.fuse_pos _ _ _ _ _ _ q280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q277 (Oom.FM.Forward.toHolds _ _ q190)
   have q282 := Oom.fuse_cancel _ _ _ _ _ _ q78 q89 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q284 := Oom.fuse_neg _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q281
   have q285 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q94 q273 q284)
   have q286 := Oom.fuse_cancel _ _ _ _ _ _ q84 q89 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q288 := Oom.fuse_pos _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q285
   let q289 := @Oom.L (@Finset.sum q5.A ℕ _ (@Finset.univ q5.A (Fintype.ofFinite q5.A)) (fun (i : q5.A) => OfNat.ofNat (nat_lit 0) + (((tally fun (i : Fin (Market.publicLen q5 (headLen E) i)) => OfNat.ofNat (nat_lit 0)) + tally fun (i : Fin
     (Market.publicLen q5 (headLen E) i)) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 2) * width (Fin (Market.publicLen q5 (headLen E) i) → Bool)) + OfNat.ofNat (nat_lit 1)))
   have q290 := Oom.fuse_left _ _ _ _ _ _ q78 q89 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 q289 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q293 := Oom.fuse_neg _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q288
   have q294 := @Oom.sum_bound q5.A (Fintype.ofFinite q5.A) (fun (i : q5.A) => OfNat.ofNat (nat_lit 0) + (((tally fun (i : Fin (Market.publicLen q5 (headLen E) i)) => OfNat.ofNat (nat_lit 0)) + tally fun (i : Fin (Market.publicLen q5
     (headLen E) i)) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 2) * width (Fin (Market.publicLen q5 (headLen E) i) → Bool)) + OfNat.ofNat (nat_lit 1))
   have q295 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q289 (Oom.dot (Int.ofNat 1) q89 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q294) q293
   have q296 := Oom.fuse_cancel _ _ _ _ _ _ q84 q289 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q298 := Oom.fuse_pos _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q295)
   have q299 := Oom.fuse_left _ _ _ _ _ _ q78 q289 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q300 := Oom.fuse_cancel _ _ _ _ _ _ q299 q79 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q302 := Oom.fuse_neg _ _ _ _ _ _ q301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q298
   have q303 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q79 (Oom.dot (Int.ofNat 1) q289 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q7 _ (@Oom.eq_le q7 _ rfl)) q302
   have q304 := Oom.fuse_pos _ _ _ _ _ _ q86 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q303)
   have q305 := Oom.fuse_neg _ _ _ _ _ _ q82 rfl rfl rfl false false q304
   have q306 := Oom.fuse_left _ _ _ _ _ _ q83 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q307 := Oom.fuse_cancel _ _ _ _ _ _ q306 (Oom.L q8) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q309 := Oom.fuse_pos _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q206 (Oom.FM.Forward.toHolds _ _ q112)
   have q310 := Oom.fuse_cancel _ _ _ _ _ _ q95 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q312 := Oom.fuse_neg _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q309
   have q313 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q48 (Oom.dot (Int.ofNat 1) q79 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q48 q91))) _ q76 q305 q312
   have q314 := Oom.fuse_pos _ _ _ _ _ _ q50 rfl rfl rfl true _ q75 (Oom.FM.Forward.toHolds _ _ q313)
   let q315 := Oom.L q25
   have q316 := Oom.fuse_left _ _ _ _ _ _ q33 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q315 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q319 := Oom.fuse_neg _ _ _ _ _ _ q318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q314
   have q320 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q24))
   have q321 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q23))
   have q322 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q22))
   have q323 := Oom.fuse_both _ _ _ _ _ _ q39 q30 (Int.negSucc 15) (Int.ofNat 10) (Int.negSucc 5) rfl
   have q324 := Oom.fuse_cancel _ _ _ _ _ _ q323 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
   let q325 := Oom.L q15
   have q326 := Oom.fuse_cancel _ _ _ _ _ _ q324 q325 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q328 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 2999)
   have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 q30 (Int.negSucc 5) (Int.ofNat 1) rfl
   have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.ofNat 1) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q331 := Oom.fuse_pos _ _ _ _ _ _ q330 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q74
   have q332 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q15))
   have q333 := Oom.fuse_right _ _ _ _ _ _ q29 q30 (Int.ofNat 10) (Int.negSucc 9) rfl
   have q334 := Oom.fuse_right _ _ _ _ _ _ q333 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q335 := Oom.L q12
   have q336 := Oom.fuse_left _ _ _ _ _ _ q334 q335 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 q325 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q339 := Oom.fuse_cancel _ _ _ _ _ _ q39 q30 (Int.negSucc 9) (Int.ofNat 10) rfl
   have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q341 := Oom.fuse_cancel _ _ _ _ _ _ q340 q335 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q343 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q12))
   have q344 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
   let q346 := Oom.L (X E * q10)
   let q347 := Oom.L q10
   have q349 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (X E * q10))
   have q351 := fun (q345 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q346 (Oom.dot (Int.ofNat 1) q347 q171)))) (q348 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q346 Oom.dotZ))) => And.left q349 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q346 _ _ _ (@Oom.Order.step _ _ q32 q347 _ q171 rfl) rfl) q345) q348
   have q352 := Oom.fuse_cancel _ _ _ _ _ _ q333 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q353 := Oom.fuse_left _ _ _ _ _ _ q352 q347 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q354 := Oom.fuse_cancel _ _ _ _ _ _ q353 q346 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q356 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q10) _ (@Eq.refl ℕ 10) (@Eq.refl Bool true)
   have q357 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 5001)
   have q358 := Oom.fuse_cancel _ _ _ _ _ _ q357 q30 (Int.negSucc 9) (Int.ofNat 1) rfl
   have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q360 := Oom.fuse_pos _ _ _ _ _ _ q359 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q74
   have q361 := Oom.fuse_cancel _ _ _ _ _ _ q333 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q363 := Oom.fuse_neg _ _ _ _ _ _ q362 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q360
   have q364 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q347 (Oom.dot (Int.ofNat 10) q30 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q347 Oom.dotZ))) _ q356 (@Oom.FM.Forward.trivialImp _) q363
   have q365 := Oom.fuse_cancel _ _ _ _ _ _ q339 q347 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q367 := Oom.fuse_pos _ _ _ _ _ _ q366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q364)
   have q368 := Oom.fuse_neg _ _ _ _ _ _ q355 rfl rfl rfl false false q367
   have q369 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 11) (Int.ofNat 5501)
   have q370 := Oom.fuse_cancel _ _ _ _ _ _ q369 q30 (Int.negSucc 10) (Int.ofNat 1) rfl
   have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q372 := Oom.fuse_pos _ _ _ _ _ _ q371 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q74
   have q373 := Oom.fuse_both _ _ _ _ _ _ q39 q30 (Int.negSucc 9) (Int.negSucc 0) (Int.negSucc 10) rfl
   have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q376 := Oom.fuse_pos _ _ _ _ _ _ q375 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q372 (Oom.FM.Forward.toHolds _ _ q190)
   have q377 := Oom.fuse_cancel _ _ _ _ _ _ q334 q346 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q379 := Oom.fuse_neg _ _ _ _ _ _ q378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q376
   have q380 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q351 q368 q379)
   have q381 := Oom.fuse_cancel _ _ _ _ _ _ q340 q346 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q383 := Oom.fuse_pos _ _ _ _ _ _ q382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q380
   let q384 := Oom.L q11
   have q385 := Oom.fuse_left _ _ _ _ _ _ q334 q346 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q384 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q388 := Oom.fuse_neg _ _ _ _ _ _ q387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q383
   have q389 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q384 (Oom.dot (Int.ofNat 1) q346 Oom.dotZ)))) _ _ (And.right q344) q388 (@Oom.FM.Forward.constImp _ _ q224)
   have q390 := Oom.fuse_cancel _ _ _ _ _ _ q340 q384 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q391 := Oom.fuse_both _ _ _ _ _ _ q390 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q392 := Oom.fuse_pos _ _ _ _ _ _ q391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q389)
   have q393 := Oom.fuse_left _ _ _ _ _ _ q334 q384 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q394 := Oom.fuse_cancel _ _ _ _ _ _ q393 q335 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q395 := Oom.fuse_both _ _ _ _ _ _ q394 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q396 := Oom.fuse_neg _ _ _ _ _ _ q395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q392
   have q397 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q335 (Oom.dot (Int.ofNat 1) q384 Oom.dotZ)))) _ _ (And.left q343) q396 (@Oom.FM.Forward.constImp _ _ q224)
   have q398 := Oom.fuse_pos _ _ _ _ _ _ q342 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q397)
   have q399 := Oom.fuse_neg _ _ _ _ _ _ q338 rfl rfl rfl false false q398
   have q400 := Oom.fuse_both _ _ _ _ _ _ q39 q30 (Int.negSucc 9) (Int.ofNat 2) (Int.negSucc 7) rfl
   have q401 := Oom.fuse_left _ _ _ _ _ _ q400 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
   let q402 := Oom.L q14
   have q403 := Oom.fuse_cancel _ _ _ _ _ _ q401 q402 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q405 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 4496)
   have q406 := Oom.fuse_cancel _ _ _ _ _ _ q405 q30 (Int.negSucc 8) (Int.ofNat 1) rfl
   have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.ofNat 4) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q408 := Oom.fuse_pos _ _ _ _ _ _ q407 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q74
   have q409 := Oom.fuse_both _ _ _ _ _ _ q39 q30 (Int.negSucc 7) (Int.negSucc 0) (Int.negSucc 8) rfl
   have q410 := Oom.fuse_cancel _ _ _ _ _ _ q409 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q412 := Oom.fuse_pos _ _ _ _ _ _ q411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q408 (Oom.FM.Forward.toHolds _ _ q190)
   let q414 := Oom.L q13
   have q417 := fun (q413 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q402 (Oom.dot (Int.ofNat 1) q414 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q415 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q402 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q14)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q402 _ _ _ (@Oom.Order.step _ _ _ q414 _ _ rfl) rfl) q413) q415
   have q418 := Oom.fuse_right _ _ _ _ _ _ q29 q30 (Int.ofNat 2) (Int.negSucc 1) rfl
   have q419 := Oom.fuse_left _ _ _ _ _ _ q418 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q420 := Oom.fuse_left _ _ _ _ _ _ q419 q414 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q421 := Oom.fuse_cancel _ _ _ _ _ _ q420 q402 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q422 := Oom.fuse_both _ _ _ _ _ _ q421 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) rfl
   have q423 := Oom.fuse_cancel _ _ _ _ _ _ q39 q30 (Int.negSucc 1) (Int.ofNat 2) rfl
   have q424 := Oom.fuse_left _ _ _ _ _ _ q423 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q425 := Oom.fuse_cancel _ _ _ _ _ _ q424 q414 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.negSucc 3) (Int.ofNat 3) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   let q428 := E.w + 1
   have q429 := @instFinitePinForall _ _ _ q6 (fun (q427 : q5.A) => @instFinitePinFin q428)
   have q430 := @instFinitePinProd _ _ _ _ q429 (@Signed.instFinitePin E.b)
   let q431 := E.b + 1
   have q432 := @instFinitePinProd _ _ _ _ (@instFinitePinFin q431) (@instFinitePinFin q431)
   have q433 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_prod _ _ _ _ q430 q432))
   let q434 := width ((q5.A → Fin q428) × Signed E.b)
   let q435 := width (Fin q431 × Fin q431)
   have q436 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q434 + q435))
   let q437 := width (q5.A → Fin q428)
   let q438 := width (Signed E.b)
   have q439 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q437 + q438))
   let q441 := width (Fin q428)
   let q442 := peak fun (i : q5.A) => q441
   let q443 := Oom.L (q8 * q442)
   let q444 := Oom.L q442
   have q447 := fun (q440 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q443 (Oom.dot (Int.ofNat 1) q444 q91)))) (q445 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q443 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q8 q442 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q443 _ _ _ (@Oom.Order.step _ _ _ q444 _ q91 rfl) rfl) q440) q445
   have q448 := Oom.fuse_left _ _ _ _ _ _ q418 (Oom.L q8) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q449 := Oom.fuse_left _ _ _ _ _ _ q448 q444 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q450 := Oom.fuse_cancel _ _ _ _ _ _ q449 q443 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q451 := Oom.fuse_both _ _ _ _ _ _ q450 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q452 := Oom.fuse_both _ _ _ _ _ _ q39 q30 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q453 := Oom.fuse_left _ _ _ _ _ _ q452 (Oom.L q8) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q454 := Oom.fuse_cancel _ _ _ _ _ _ q453 q444 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q455 := Oom.fuse_both _ _ _ _ _ _ q454 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q457 := Oom.Laws.L_leRow _ _ (peak_le (fun (q456 : q5.A) => Nat.le_refl q441))
   have q458 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin q428))
   let q459 := max (Nat.clog 2 E.w) (Nat.clog 2 1)
   have q460 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q459 + 1)))
   have q461 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (Nat.clog 2 (X E))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q463 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (X E))) (Oom.dot (Int.ofNat 1) q30 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (logX E))
   have q464 := Oom.fuse_pos _ _ _ _ _ _ q462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q463
   have q465 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.L (Nat.clog 2 (X E))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q466 := Oom.fuse_cancel _ _ _ _ _ _ q465 (Oom.L (Nat.clog 2 E.w)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q467 := Oom.fuse_both _ _ _ _ _ _ q466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q468 := Oom.fuse_neg _ _ _ _ _ _ q467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q464
   let q469 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (X E))) Oom.dotZ
   have q470 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 E.w)) q469))) _ (Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (hw E))) q468
   have q471 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (Nat.clog 2 E.w)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q472 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q473 := Oom.fuse_pos _ _ _ _ _ _ q472 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q470)
   have q474 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.L (Nat.clog 2 E.w)) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q475 := Oom.L q459
   have q476 := Oom.fuse_cancel _ _ _ _ _ _ q474 q475 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q478 := Oom.fuse_neg _ _ _ _ _ _ q477 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q473
   have q479 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q480 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q481 := Oom.fuse_cancel _ _ _ _ _ _ q480 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q483 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q484 := Oom.fuse_pos _ _ _ _ _ _ q483 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q485 := Oom.fuse_neg _ _ _ _ _ _ q482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q484
   have q486 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q479)) q485
   have q487 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q489 := Oom.fuse_pos _ _ _ _ _ _ q488 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q187 (Oom.FM.Forward.toHolds _ _ q486)
   have q490 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q491 := Oom.fuse_cancel _ _ _ _ _ _ q490 q475 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q492 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q493 := Oom.fuse_neg _ _ _ _ _ _ q492 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q489
   have q494 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q475 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 E.w)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q475 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q459)) q478 q493
   have q495 := Oom.fuse_cancel _ _ _ _ _ _ q83 q475 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q496 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q497 := Oom.fuse_pos _ _ _ _ _ _ q496 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q494)
   have q498 := Oom.fuse_left _ _ _ _ _ _ q77 q475 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q499 := Oom.L (q459 + 1)
   have q500 := Oom.fuse_cancel _ _ _ _ _ _ q498 q499 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q502 := Oom.fuse_neg _ _ _ _ _ _ q501 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q497
   have q503 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500)
   have q504 := Oom.fuse_cancel _ _ _ _ _ _ q503 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q505 := Oom.fuse_both _ _ _ _ _ _ q504 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q506 := Oom.fuse_pos _ _ _ _ _ _ q505 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q74
   have q507 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q509 := Oom.fuse_pos _ _ _ _ _ _ q508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q506 q263
   have q510 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q511 := Oom.fuse_cancel _ _ _ _ _ _ q510 q499 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q512 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q513 := Oom.fuse_neg _ _ _ _ _ _ q512 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q509
   have q514 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q499 (Oom.dot (Int.ofNat 1) q475 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q499
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q460 q502 q513
   have q515 := Oom.fuse_cancel _ _ _ _ _ _ q83 q499 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q516 := Oom.fuse_both _ _ _ _ _ _ q515 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q517 := Oom.fuse_pos _ _ _ _ _ _ q516 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q514)
   have q518 := Oom.fuse_left _ _ _ _ _ _ q77 q499 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q519 := Oom.fuse_cancel _ _ _ _ _ _ q518 (Oom.L (Nat.clog 2 q428)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q521 := Oom.fuse_neg _ _ _ _ _ _ q520 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q517
   have q522 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q428)) (Oom.dot (Int.ofNat 1) q499 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q521
   have q523 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (Nat.clog 2 q428)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q525 := Oom.fuse_pos _ _ _ _ _ _ q524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q522)
   have q526 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.L (Nat.clog 2 q428)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q527 := Oom.fuse_cancel _ _ _ _ _ _ q526 (Oom.L q441) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q528 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q529 := Oom.fuse_neg _ _ _ _ _ _ q528 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q525
   have q530 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q441) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q428)) Oom.dotZ)))) _ q458 q529
   have q531 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L q441) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q532 := Oom.fuse_both _ _ _ _ _ _ q531 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q533 := Oom.fuse_pos _ _ _ _ _ _ q532 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q530)
   have q534 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.L q441) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q535 := Oom.fuse_cancel _ _ _ _ _ _ q534 q444 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q536 := Oom.fuse_both _ _ _ _ _ _ q535 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q537 := Oom.fuse_neg _ _ _ _ _ _ q536 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q533
   have q538 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q444 (Oom.dot (Int.ofNat 1) (Oom.L q441) Oom.dotZ)))) _ q457 q537
   have q539 := Oom.fuse_pos _ _ _ _ _ _ q455 rfl rfl rfl true _ q115 (Oom.FM.Forward.toHolds _ _ q538)
   have q540 := Oom.fuse_neg _ _ _ _ _ _ q451 rfl rfl rfl false false q539
   have q541 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
   have q542 := Oom.fuse_right _ _ _ _ _ _ q541 q30 (Int.ofNat 2) (Int.negSucc 0) rfl
   have q543 := Oom.fuse_cancel _ _ _ _ _ _ q542 q443 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q544 := Oom.fuse_both _ _ _ _ _ _ q543 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q545 := Oom.fuse_neg _ _ _ _ _ _ q544 rfl rfl rfl false false q187
   have q546 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q447 q540 q545)
   have q547 := Oom.fuse_cancel _ _ _ _ _ _ q423 q443 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q548 := Oom.fuse_both _ _ _ _ _ _ q547 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q549 := Oom.fuse_pos _ _ _ _ _ _ q548 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q546
   have q550 := Oom.fuse_left _ _ _ _ _ _ q418 q443 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q551 := @Oom.L (@Finset.sum q5.A ℕ _ (@Finset.univ q5.A (Fintype.ofFinite q5.A)) (fun i => q441))
   have q552 := Oom.fuse_cancel _ _ _ _ _ _ q550 q551 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q553 := Oom.fuse_both _ _ _ _ _ _ q552 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q554 := Oom.fuse_neg _ _ _ _ _ _ q553 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q549
   have q555 := @Oom.sum_bound q5.A (Fintype.ofFinite q5.A) (fun i => q441)
   have q556 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q551 (Oom.dot (Int.ofNat 1) q443 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q555) q554
   have q557 := Oom.fuse_cancel _ _ _ _ _ _ q423 q551 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q558 := Oom.fuse_both _ _ _ _ _ _ q557 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q559 := Oom.fuse_pos _ _ _ _ _ _ q558 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q556)
   have q560 := Oom.fuse_left _ _ _ _ _ _ q418 q551 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q561 := Oom.L (tally fun (i : q5.A) => q441)
   have q562 := Oom.fuse_cancel _ _ _ _ _ _ q560 q561 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q563 := Oom.fuse_both _ _ _ _ _ _ q562 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q564 := Oom.fuse_neg _ _ _ _ _ _ q563 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q559
   have q565 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q561 (Oom.dot (Int.ofNat 1) q551 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q564
   have q566 := Oom.fuse_cancel _ _ _ _ _ _ q423 q561 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q568 := Oom.fuse_pos _ _ _ _ _ _ q567 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q565)
   have q569 := Oom.fuse_left _ _ _ _ _ _ q418 q561 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q570 := Oom.L q437
   have q571 := Oom.fuse_cancel _ _ _ _ _ _ q569 q570 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q572 := Oom.fuse_both _ _ _ _ _ _ q571 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q573 := Oom.fuse_neg _ _ _ _ _ _ q572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q568
   have q574 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q570 (Oom.dot (Int.ofNat 1) q561 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q437 _ (@Oom.eq_le q437 _ (@width_pi _ _ _ q6 (fun
     (q427 : q5.A) => @instFinitePinFin q428)))) q573
   have q575 := Oom.fuse_cancel _ _ _ _ _ _ q423 q570 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q576 := Oom.fuse_both _ _ _ _ _ _ q575 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q577 := Oom.fuse_pos _ _ _ _ _ _ q576 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q574)
   have q578 := Oom.fuse_left _ _ _ _ _ _ q418 q570 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q579 := Oom.L (q437 + q438)
   have q580 := Oom.fuse_cancel _ _ _ _ _ _ q578 q579 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q581 := Oom.fuse_both _ _ _ _ _ _ q580 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q582 := Oom.fuse_neg _ _ _ _ _ _ q581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q577
   have q583 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 499)
   have q584 := Oom.fuse_cancel _ _ _ _ _ _ q583 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.ofNat 1) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q586 := Oom.fuse_pos _ _ _ _ _ _ q585 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q74
   let q587 := Nat.clog 2 (2 * E.b)
   let q588 := max q587 (Nat.clog 2 1)
   have q589 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q588 + 1)))
   let q590 := Nat.clog 2 E.b
   have q591 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 2 + q590))
   have q592 := Oom.C.num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q593 := Oom.fuse_cancel _ _ _ _ _ _ q174 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q594 := Oom.fuse_both _ _ _ _ _ _ q593 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q595 := Oom.fuse_neg _ _ _ _ _ _ q594 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q179
   have q596 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q592)) q595
   have q597 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q598 := Oom.fuse_both _ _ _ _ _ _ q597 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q599 := Oom.fuse_pos _ _ _ _ _ _ q598 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q506 (Oom.FM.Forward.toHolds _ _ q596)
   have q600 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q601 := Oom.L (Nat.clog 2 2 + q590)
   have q602 := Oom.fuse_cancel _ _ _ _ _ _ q600 q601 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q603 := Oom.fuse_both _ _ _ _ _ _ q602 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q604 := Oom.fuse_neg _ _ _ _ _ _ q603 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q599
   have q605 := Oom.fuse_cancel _ _ _ _ _ _ q465 (Oom.L q590) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q606 := Oom.fuse_both _ _ _ _ _ _ q605 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q607 := Oom.fuse_neg _ _ _ _ _ _ q606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q464
   have q608 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q590) q469))) _ (Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (hb E))) q607
   have q609 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L q590) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q611 := Oom.fuse_pos _ _ _ _ _ _ q610 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q608)
   have q612 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.L q590) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q613 := Oom.fuse_cancel _ _ _ _ _ _ q612 q601 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q614 := Oom.fuse_both _ _ _ _ _ _ q613 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q615 := Oom.fuse_neg _ _ _ _ _ _ q614 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q611
   let q616 := Oom.dot (Int.ofNat 1) (Oom.L q590) Oom.dotZ
   have q617 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q601 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q601 q616))) _ (And.left q591) q604 q615
   have q618 := Oom.fuse_cancel _ _ _ _ _ _ q83 q601 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q619 := Oom.fuse_both _ _ _ _ _ _ q618 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q620 := Oom.fuse_pos _ _ _ _ _ _ q619 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q617)
   have q621 := Oom.fuse_left _ _ _ _ _ _ q77 q601 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q622 := Oom.fuse_cancel _ _ _ _ _ _ q621 (Oom.L q587) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q623 := Oom.fuse_both _ _ _ _ _ _ q622 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q624 := Oom.fuse_neg _ _ _ _ _ _ q623 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q620
   have q625 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q587) (Oom.dot (Int.ofNat 1) q601 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q587 _ (@Oom.C.mul _ _)) q624
   have q626 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L q587) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q627 := Oom.fuse_both _ _ _ _ _ _ q626 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q628 := Oom.fuse_pos _ _ _ _ _ _ q627 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q625)
   let q629 := Oom.L q588
   have q630 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.L q587) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q631 := Oom.fuse_cancel _ _ _ _ _ _ q630 q629 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q632 := Oom.fuse_both _ _ _ _ _ _ q631 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q633 := Oom.fuse_neg _ _ _ _ _ _ q632 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q628
   have q634 := Oom.fuse_cancel _ _ _ _ _ _ q490 q629 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q635 := Oom.fuse_both _ _ _ _ _ _ q634 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q636 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
   have q637 := Oom.fuse_pos _ _ _ _ _ _ q636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q204 (Oom.FM.Forward.toHolds _ _ q486)
   have q638 := Oom.fuse_neg _ _ _ _ _ _ q635 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q637
   have q639 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q629 (Oom.dot (Int.ofNat 1) (Oom.L q587) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q629 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q588)) q633 q638
   have q640 := Oom.fuse_cancel _ _ _ _ _ _ q83 q629 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q641 := Oom.fuse_both _ _ _ _ _ _ q640 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q642 := Oom.fuse_pos _ _ _ _ _ _ q641 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q639)
   have q643 := Oom.fuse_left _ _ _ _ _ _ q77 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q644 := Oom.L (q588 + 1)
   have q645 := Oom.fuse_cancel _ _ _ _ _ _ q643 q644 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q646 := Oom.fuse_both _ _ _ _ _ _ q645 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q647 := Oom.fuse_neg _ _ _ _ _ _ q646 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q642
   have q648 := Oom.fuse_cancel _ _ _ _ _ _ q510 q644 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q649 := Oom.fuse_both _ _ _ _ _ _ q648 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q650 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q651 := Oom.fuse_pos _ _ _ _ _ _ q650 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q187 q263
   have q652 := Oom.fuse_neg _ _ _ _ _ _ q649 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q651
   have q653 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q644 (Oom.dot (Int.ofNat 1) q629 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q644
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q589 q647 q652
   have q654 := Oom.fuse_cancel _ _ _ _ _ _ q83 q644 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q656 := Oom.fuse_pos _ _ _ _ _ _ q655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q653)
   have q657 := Oom.fuse_left _ _ _ _ _ _ q77 q644 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q658 := Oom.L (Nat.clog 2 (2 * E.b + 1))
   have q659 := Oom.fuse_cancel _ _ _ _ _ _ q657 q658 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q660 := Oom.fuse_both _ _ _ _ _ _ q659 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q661 := Oom.fuse_neg _ _ _ _ _ _ q660 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q656
   have q662 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q658 (Oom.dot (Int.ofNat 1) q644 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q661
   have q663 := Oom.fuse_cancel _ _ _ _ _ _ q83 q658 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q664 := Oom.fuse_both _ _ _ _ _ _ q663 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q665 := Oom.fuse_pos _ _ _ _ _ _ q664 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q662)
   have q666 := Oom.fuse_left _ _ _ _ _ _ q77 q658 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q667 := Oom.fuse_cancel _ _ _ _ _ _ q666 (Oom.L q438) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q668 := Oom.fuse_both _ _ _ _ _ _ q667 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q669 := Oom.fuse_neg _ _ _ _ _ _ q668 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q665
   have q670 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q438) (Oom.dot (Int.ofNat 1) q658 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q438 _ (@Oom.eq_le q438 _ (@Signed.width_eq _))) q669
   have q671 := Oom.fuse_cancel _ _ _ _ _ _ q452 (Oom.L q438) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q672 := Oom.fuse_both _ _ _ _ _ _ q671 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q673 := Oom.fuse_pos _ _ _ _ _ _ q672 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q586 (Oom.FM.Forward.toHolds _ _ q670)
   have q674 := Oom.fuse_left _ _ _ _ _ _ q418 (Oom.L q438) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q675 := Oom.fuse_cancel _ _ _ _ _ _ q674 q579 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q677 := Oom.fuse_neg _ _ _ _ _ _ q676 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q673
   have q678 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q579 (Oom.dot (Int.ofNat 1) q570 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q579
     (Oom.dot (Int.ofNat 1) (Oom.L q438) Oom.dotZ)))) _ (And.left q439) q582 q677
   have q679 := Oom.fuse_cancel _ _ _ _ _ _ q423 q579 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q680 := Oom.fuse_both _ _ _ _ _ _ q679 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q681 := Oom.fuse_pos _ _ _ _ _ _ q680 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q678)
   have q682 := Oom.fuse_left _ _ _ _ _ _ q418 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q683 := Oom.L q434
   have q684 := Oom.fuse_cancel _ _ _ _ _ _ q682 q683 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q686 := Oom.fuse_neg _ _ _ _ _ _ q685 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q681
   have q687 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q683 (Oom.dot (Int.ofNat 1) q579 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q434 _ (@Oom.eq_le q434 _ (@width_prod _ _ _ _ q429
     (@Signed.instFinitePin E.b)))) q686
   have q688 := Oom.fuse_cancel _ _ _ _ _ _ q423 q683 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q689 := Oom.fuse_both _ _ _ _ _ _ q688 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q690 := Oom.fuse_pos _ _ _ _ _ _ q689 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q687)
   have q691 := Oom.fuse_left _ _ _ _ _ _ q418 q683 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q692 := Oom.L (q434 + q435)
   have q693 := Oom.fuse_cancel _ _ _ _ _ _ q691 q692 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q694 := Oom.fuse_both _ _ _ _ _ _ q693 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q695 := Oom.fuse_neg _ _ _ _ _ _ q694 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q690
   let q696 := width (Fin q431)
   have q697 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q696 + q696))
   have q698 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin q431))
   let q699 := max q590 (Nat.clog 2 1)
   have q700 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q699 + 1)))
   let q701 := Oom.L q699
   have q702 := Oom.fuse_cancel _ _ _ _ _ _ q612 q701 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q703 := Oom.fuse_both _ _ _ _ _ _ q702 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q704 := Oom.fuse_neg _ _ _ _ _ _ q703 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q611
   have q705 := Oom.fuse_cancel _ _ _ _ _ _ q490 q701 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q707 := Oom.fuse_neg _ _ _ _ _ _ q706 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q489
   have q708 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q701 q616))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q701 (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q699)) q704 q707
   have q709 := Oom.fuse_cancel _ _ _ _ _ _ q83 q701 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q710 := Oom.fuse_both _ _ _ _ _ _ q709 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q711 := Oom.fuse_pos _ _ _ _ _ _ q710 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q708)
   have q712 := Oom.fuse_left _ _ _ _ _ _ q77 q701 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q713 := Oom.L (q699 + 1)
   have q714 := Oom.fuse_cancel _ _ _ _ _ _ q712 q713 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q716 := Oom.fuse_neg _ _ _ _ _ _ q715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q711
   have q717 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q713 (Oom.dot (Int.ofNat 1) q701 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q713
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q700 q716 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q510 q713 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q509)
   have q718 := Oom.fuse_cancel _ _ _ _ _ _ q83 q713 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q719 := Oom.fuse_both _ _ _ _ _ _ q718 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q720 := Oom.fuse_pos _ _ _ _ _ _ q719 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q717)
   have q721 := Oom.fuse_left _ _ _ _ _ _ q77 q713 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q722 := Oom.fuse_cancel _ _ _ _ _ _ q721 (Oom.L (Nat.clog 2 q431)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q723 := Oom.fuse_both _ _ _ _ _ _ q722 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q724 := Oom.fuse_neg _ _ _ _ _ _ q723 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q720
   have q725 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q431)) (Oom.dot (Int.ofNat 1) q713 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q724
   have q726 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (Nat.clog 2 q431)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q727 := Oom.fuse_both _ _ _ _ _ _ q726 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q728 := Oom.fuse_pos _ _ _ _ _ _ q727 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q725)
   have q729 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.L (Nat.clog 2 q431)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q730 := Oom.fuse_cancel _ _ _ _ _ _ q729 (Oom.L q696) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q731 := Oom.fuse_both _ _ _ _ _ _ q730 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q732 := Oom.fuse_neg _ _ _ _ _ _ q731 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q728
   have q733 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q696) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q431)) Oom.dotZ)))) _ q698 q732
   have q734 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L q696) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q735 := Oom.fuse_both _ _ _ _ _ _ q734 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q736 := Oom.fuse_pos _ _ _ _ _ _ q735 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q733)
   have q737 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.L q696) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q738 := Oom.L (q696 + q696)
   have q739 := Oom.fuse_cancel _ _ _ _ _ _ q737 q738 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q740 := Oom.fuse_both _ _ _ _ _ _ q739 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q741 := Oom.fuse_neg _ _ _ _ _ _ q740 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q736
   let q742 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q738 (Oom.dot (Int.ofNat 1) (Oom.L q696) Oom.dotZ))
   have q743 := Oom.FM.Forward.lift2 (Oom.Miss false q742) (Oom.Miss false q742) _ (And.left q697) q741 q741
   have q744 := Oom.fuse_cancel _ _ _ _ _ _ q83 q738 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q745 := Oom.fuse_both _ _ _ _ _ _ q744 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q746 := Oom.fuse_pos _ _ _ _ _ _ q745 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q743)
   have q747 := Oom.fuse_left _ _ _ _ _ _ q77 q738 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q748 := Oom.L q435
   have q749 := Oom.fuse_cancel _ _ _ _ _ _ q747 q748 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q750 := Oom.fuse_both _ _ _ _ _ _ q749 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q751 := Oom.fuse_neg _ _ _ _ _ _ q750 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q746
   have q752 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q748 (Oom.dot (Int.ofNat 1) q738 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q435 _ (@Oom.eq_le q435 _ (@width_prod _ _ _ _
     (@instFinitePinFin q431) (@instFinitePinFin q431)))) q751
   have q753 := Oom.fuse_cancel _ _ _ _ _ _ q452 q748 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q754 := Oom.fuse_both _ _ _ _ _ _ q753 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q755 := Oom.fuse_pos _ _ _ _ _ _ q754 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q506 (Oom.FM.Forward.toHolds _ _ q752)
   have q756 := Oom.fuse_left _ _ _ _ _ _ q418 q748 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q757 := Oom.fuse_cancel _ _ _ _ _ _ q756 q692 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q758 := Oom.fuse_both _ _ _ _ _ _ q757 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q759 := Oom.fuse_neg _ _ _ _ _ _ q758 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q755
   have q760 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q692 (Oom.dot (Int.ofNat 1) q683 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q692
     (Oom.dot (Int.ofNat 1) q748 Oom.dotZ)))) _ (And.left q436) q695 q759
   have q761 := Oom.fuse_cancel _ _ _ _ _ _ q423 q692 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q762 := Oom.fuse_both _ _ _ _ _ _ q761 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
   have q763 := Oom.fuse_pos _ _ _ _ _ _ q762 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q760)
   have q764 := Oom.fuse_left _ _ _ _ _ _ q418 q692 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q765 := Oom.L (width (((q5.A → Fin q428) × Signed E.b) × Fin q431 × Fin q431))
   have q766 := Oom.fuse_cancel _ _ _ _ _ _ q764 q765 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q768 := Oom.fuse_neg _ _ _ _ _ _ q767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q763
   have q769 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q765 (Oom.dot (Int.ofNat 1) q692 Oom.dotZ)))) _ q433 q768
   have q770 := Oom.fuse_cancel _ _ _ _ _ _ q423 q765 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q771 := Oom.fuse_both _ _ _ _ _ _ q770 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
   have q772 := Oom.fuse_pos _ _ _ _ _ _ q771 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q769)
   have q773 := Oom.fuse_left _ _ _ _ _ _ q418 q765 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q774 := Oom.fuse_cancel _ _ _ _ _ _ q773 q414 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q775 := Oom.fuse_both _ _ _ _ _ _ q774 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q776 := Oom.fuse_neg _ _ _ _ _ _ q775 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q772
   have q777 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q414 (Oom.dot (Int.ofNat 1) q765 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q13 _ (@Oom.eq_le q13 _ (@Key.bus_width _ _ _))) q776
   have q778 := Oom.fuse_pos _ _ _ _ _ _ q426 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q39 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))) (Oom.FM.Forward.toHolds _ _ q777)
   have q779 := Oom.fuse_neg _ _ _ _ _ _ q422 rfl rfl rfl false false q778
   have q780 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1005)
   have q781 := Oom.fuse_cancel _ _ _ _ _ _ q780 q30 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q782 := Oom.fuse_both _ _ _ _ _ _ q781 Oom.dotU (Int.negSucc 4) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q783 := Oom.fuse_pos _ _ _ _ _ _ q782 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q74
   have q784 := Oom.fuse_cancel _ _ _ _ _ _ q418 q402 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q785 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) rfl
   have q786 := Oom.fuse_neg _ _ _ _ _ _ q785 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q783
   have q787 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q417 q779 q786)
   have q788 := Oom.fuse_pos _ _ _ _ _ _ q404 rfl rfl rfl true _ q412 q787
   have q789 := Oom.fuse_left _ _ _ _ _ _ q334 q402 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q790 := Oom.fuse_cancel _ _ _ _ _ _ q789 q325 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q792 := Oom.fuse_neg _ _ _ _ _ _ q791 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q788
   have q793 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q325 (Oom.dot (Int.ofNat 1) q335 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q325
     (Oom.dot (Int.ofNat 1) q402 Oom.dotZ)))) _ q332 q399 q792
   have q794 := Oom.fuse_pos _ _ _ _ _ _ q327 rfl rfl rfl true _ q331 (Oom.FM.Forward.toHolds _ _ q793)
   let q795 := Oom.L q22
   have q796 := Oom.fuse_left _ _ _ _ _ _ q33 q325 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q797 := Oom.fuse_cancel _ _ _ _ _ _ q796 q795 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q798 := Oom.fuse_both _ _ _ _ _ _ q797 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q799 := Oom.fuse_neg _ _ _ _ _ _ q798 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q794
   have q800 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q21))
   have q801 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q20))
   let q803 := Oom.L (X E * q19)
   let q804 := Oom.L q19
   have q806 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (X E * q19))
   have q808 := fun (q802 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q803 (Oom.dot (Int.ofNat 1) q804 q171)))) (q805 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q803 Oom.dotZ))) => And.left q806 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q803 _ _ _ (@Oom.Order.step _ _ q32 q804 _ q171 rfl) rfl) q802) q805
   have q809 := Oom.fuse_cancel _ _ _ _ _ _ q31 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q810 := Oom.fuse_left _ _ _ _ _ _ q809 q804 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q811 := Oom.fuse_cancel _ _ _ _ _ _ q810 q803 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q812 := Oom.fuse_both _ _ _ _ _ _ q811 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q813 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q19) _ (@Eq.refl ℕ 16) (@Eq.refl Bool true)
   have q814 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 16) (Int.ofNat 8001)
   have q815 := Oom.fuse_cancel _ _ _ _ _ _ q814 q30 (Int.negSucc 15) (Int.ofNat 1) rfl
   have q816 := Oom.fuse_both _ _ _ _ _ _ q815 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q817 := Oom.fuse_pos _ _ _ _ _ _ q816 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q74
   have q818 := Oom.fuse_cancel _ _ _ _ _ _ q31 q804 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q819 := Oom.fuse_both _ _ _ _ _ _ q818 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q820 := Oom.fuse_neg _ _ _ _ _ _ q819 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q817
   have q821 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q804 (Oom.dot (Int.ofNat 16) q30 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q804 Oom.dotZ))) _ q813 (@Oom.FM.Forward.trivialImp _) q820
   have q822 := Oom.fuse_cancel _ _ _ _ _ _ q40 q804 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q823 := Oom.fuse_both _ _ _ _ _ _ q822 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q824 := Oom.fuse_pos _ _ _ _ _ _ q823 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q821)
   have q825 := Oom.fuse_neg _ _ _ _ _ _ q812 rfl rfl rfl false false q824
   have q826 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 17) (Int.ofNat 8501)
   have q827 := Oom.fuse_cancel _ _ _ _ _ _ q826 q30 (Int.negSucc 16) (Int.ofNat 1) rfl
   have q828 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q829 := Oom.fuse_pos _ _ _ _ _ _ q828 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q74
   have q830 := Oom.fuse_both _ _ _ _ _ _ q39 q30 (Int.negSucc 15) (Int.negSucc 0) (Int.negSucc 16) rfl
   have q831 := Oom.fuse_cancel _ _ _ _ _ _ q830 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q832 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q833 := Oom.fuse_pos _ _ _ _ _ _ q832 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q829 (Oom.FM.Forward.toHolds _ _ q190)
   have q834 := Oom.fuse_cancel _ _ _ _ _ _ q33 q803 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q835 := Oom.fuse_both _ _ _ _ _ _ q834 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q836 := Oom.fuse_neg _ _ _ _ _ _ q835 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q833
   have q837 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q808 q825 q836)
   have q838 := Oom.fuse_cancel _ _ _ _ _ _ q41 q803 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q839 := Oom.fuse_both _ _ _ _ _ _ q838 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q840 := Oom.fuse_pos _ _ _ _ _ _ q839 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q837
   let q841 := Oom.L q20
   have q842 := Oom.fuse_left _ _ _ _ _ _ q33 q803 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q843 := Oom.fuse_cancel _ _ _ _ _ _ q842 q841 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q844 := Oom.fuse_both _ _ _ _ _ _ q843 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q845 := Oom.fuse_neg _ _ _ _ _ _ q844 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q840
   have q846 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q18))
   have q847 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q17))
   have q848 := @Eq.refl ℕ (q8 * peak fun (i : q5.A) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
   have q849 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q848))
   have q851 := peak_le (fun (q850 : q5.A) => Nat.le_refl (0 + 0))
   have q852 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
   have q853 := Oom.fuse_cancel _ _ _ _ _ _ q480 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q854 := Oom.fuse_both _ _ _ _ _ _ q853 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q855 := Oom.fuse_neg _ _ _ _ _ _ q854 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q484
   have q856 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q224
   have q857 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q852) q855 q856
   have q858 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q859 := Oom.fuse_both _ _ _ _ _ _ q858 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q860 := Oom.fuse_pos _ _ _ _ _ _ q859 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q857)
   have q861 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q862 := Oom.fuse_cancel _ _ _ _ _ _ q861 (Oom.L (peak fun (i : q5.A) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q863 := Oom.fuse_both _ _ _ _ _ _ q862 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q864 := Oom.fuse_neg _ _ _ _ _ _ q863 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q860
   have q865 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : q5.A) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat
     (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q851) q864
   have q866 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (peak fun (i : q5.A) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q867 := Oom.fuse_both _ _ _ _ _ _ q866 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q868 := Oom.fuse_pos _ _ _ _ _ _ q867 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q865)
   let q869 := Oom.L (q8 * peak fun (i : q5.A) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
   let q870 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q869 Oom.dotZ)
   have q871 := Oom.FM.Forward.constImp (Oom.Miss false q870) _ q868
   have q872 := Oom.FM.Forward.lift2 (Oom.Miss false q870) _ _ q849 (@Oom.FM.Forward.trivialImp _) q871
   have q873 := Oom.fuse_cancel _ _ _ _ _ _ q39 q869 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q874 := Oom.fuse_both _ _ _ _ _ _ q873 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q875 := Oom.fuse_pos _ _ _ _ _ _ q874 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q872)
   have q876 := Oom.fuse_left _ _ _ _ _ _ q29 q869 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q877 := @Oom.L (@Finset.sum q5.A ℕ _ (@Finset.univ q5.A (Fintype.ofFinite q5.A)) (fun i => 0 + 0))
   have q878 := Oom.fuse_cancel _ _ _ _ _ _ q876 q877 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q879 := Oom.fuse_both _ _ _ _ _ _ q878 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q880 := Oom.fuse_neg _ _ _ _ _ _ q879 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q875
   have q881 := @Oom.sum_bound q5.A (Fintype.ofFinite q5.A) (fun i => 0 + 0)
   have q882 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q877 (Oom.dot (Int.ofNat 1) q869 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q881) q880
   have q883 := Oom.fuse_cancel _ _ _ _ _ _ q39 q877 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q884 := Oom.fuse_both _ _ _ _ _ _ q883 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q885 := Oom.fuse_pos _ _ _ _ _ _ q884 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q882)
   have q886 := Oom.fuse_left _ _ _ _ _ _ q29 q877 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q887 := Oom.fuse_cancel _ _ _ _ _ _ q886 (Oom.L q16) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q888 := Oom.fuse_both _ _ _ _ _ _ q887 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q889 := Oom.fuse_neg _ _ _ _ _ _ q888 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q885
   have q890 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q16) (Oom.dot (Int.ofNat 1) q877 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q16 _ (@Oom.eq_le q16 _ rfl)) q889
   have q891 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L q16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q892 := Oom.fuse_both _ _ _ _ _ _ q891 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q893 := Oom.fuse_pos _ _ _ _ _ _ q892 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q890)
   let q894 := Oom.L q17
   have q895 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.L q16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q896 := Oom.fuse_cancel _ _ _ _ _ _ q895 q894 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q897 := Oom.fuse_both _ _ _ _ _ _ q896 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q898 := Oom.fuse_neg _ _ _ _ _ _ q897 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q893
   have q899 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q894 (Oom.dot (Int.ofNat 1) (Oom.L q16) Oom.dotZ)))) _ _ (And.right q847) q898 (@Oom.FM.Forward.constImp _ _ q224)
   have q900 := Oom.fuse_cancel _ _ _ _ _ _ q39 q894 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q901 := Oom.fuse_both _ _ _ _ _ _ q900 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q902 := Oom.fuse_pos _ _ _ _ _ _ q901 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q899)
   have q903 := Oom.fuse_left _ _ _ _ _ _ q29 q894 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q904 := Oom.L q18
   have q905 := Oom.fuse_cancel _ _ _ _ _ _ q903 q904 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q907 := Oom.fuse_neg _ _ _ _ _ _ q906 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q902
   have q908 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q904 (Oom.dot (Int.ofNat 1) q894 Oom.dotZ)))) _ _ (And.right q846) q907 (@Oom.FM.Forward.constImp _ _ q224)
   have q909 := Oom.fuse_cancel _ _ _ _ _ _ q39 q904 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q911 := Oom.fuse_pos _ _ _ _ _ _ q910 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q908)
   let q912 := Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.ofNat 16) q30 Oom.dotZ)
   have q913 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q841 q912))) _ q911
   have q914 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q841 (Oom.dot (Int.ofNat 1) q803 Oom.dotZ)))) _ _ (And.right q801) q845 q913
   have q915 := Oom.fuse_cancel _ _ _ _ _ _ q41 q841 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q916 := Oom.fuse_both _ _ _ _ _ _ q915 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q917 := Oom.fuse_pos _ _ _ _ _ _ q916 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q914)
   let q918 := Oom.L q21
   have q919 := Oom.fuse_left _ _ _ _ _ _ q33 q841 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q920 := Oom.fuse_cancel _ _ _ _ _ _ q919 q918 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q921 := Oom.fuse_both _ _ _ _ _ _ q920 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q922 := Oom.fuse_neg _ _ _ _ _ _ q921 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q917
   have q923 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q918 (Oom.dot (Int.ofNat 1) q841 Oom.dotZ)))) _ _ (And.left q800) q922 (@Oom.FM.Forward.constImp _ _ q224)
   have q924 := Oom.fuse_cancel _ _ _ _ _ _ q41 q918 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q925 := Oom.fuse_both _ _ _ _ _ _ q924 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q926 := Oom.fuse_pos _ _ _ _ _ _ q925 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q923)
   have q927 := Oom.fuse_left _ _ _ _ _ _ q33 q918 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q928 := Oom.fuse_cancel _ _ _ _ _ _ q927 q795 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q929 := Oom.fuse_both _ _ _ _ _ _ q928 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q930 := Oom.fuse_neg _ _ _ _ _ _ q929 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q926
   have q931 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q795 (Oom.dot (Int.ofNat 1) q325 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q795
     (Oom.dot (Int.ofNat 1) q918 Oom.dotZ)))) _ q322 q799 q930
   have q932 := Oom.fuse_cancel _ _ _ _ _ _ q41 q795 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q933 := Oom.fuse_both _ _ _ _ _ _ q932 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q934 := Oom.fuse_pos _ _ _ _ _ _ q933 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q931)
   let q935 := Oom.L q23
   have q936 := Oom.fuse_left _ _ _ _ _ _ q33 q795 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q937 := Oom.fuse_cancel _ _ _ _ _ _ q936 q935 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q938 := Oom.fuse_both _ _ _ _ _ _ q937 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q939 := Oom.fuse_neg _ _ _ _ _ _ q938 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q934
   have q940 := Oom.fuse_left _ _ _ _ _ _ q39 q30 (Int.negSucc 15) (Int.negSucc 15) rfl
   have q941 := Oom.fuse_left _ _ _ _ _ _ q940 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q942 := Oom.fuse_cancel _ _ _ _ _ _ q941 (Oom.L (4 * width SignType)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q943 := Oom.fuse_both _ _ _ _ _ _ q942 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q944 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 17) (Int.ofNat 8498)
   have q945 := Oom.fuse_cancel _ _ _ _ _ _ q944 q30 (Int.negSucc 16) (Int.ofNat 1) rfl
   have q946 := Oom.fuse_both _ _ _ _ _ _ q945 Oom.dotU (Int.ofNat 2) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q947 := Oom.fuse_pos _ _ _ _ _ _ q946 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q74
   have q948 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
   have q949 := Oom.fuse_pos _ _ _ _ _ _ q948 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q947 (Oom.FM.Forward.toHolds _ _ q190)
   have q952 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4 * width SignType))
   have q954 := fun (q950 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L (width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ)))))
     (q951 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) Oom.dotZ))) => And.left q952 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
     (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q950) q951
   have q955 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q956 := Oom.fuse_left _ _ _ _ _ _ q955 (Oom.L (width SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q957 := Oom.fuse_cancel _ _ _ _ _ _ q956 (Oom.L (4 * width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q958 := Oom.fuse_both _ _ _ _ _ _ q957 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q959 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q960 := Oom.fuse_cancel _ _ _ _ _ _ q959 (Oom.L (width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q961 := Oom.fuse_both _ _ _ _ _ _ q960 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q962 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q963 := Oom.fuse_both _ _ _ _ _ _ q962 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q964 := Oom.fuse_pos _ _ _ _ _ _ q963 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))
   have q965 := Oom.fuse_neg _ _ _ _ _ _ q961 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q964
   have q966 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_sign)) q965
   have q967 := Oom.fuse_left _ _ _ _ _ _ q39 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q968 := Oom.fuse_cancel _ _ _ _ _ _ q967 (Oom.L (width SignType)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q969 := Oom.fuse_both _ _ _ _ _ _ q968 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q970 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q971 := Oom.fuse_both _ _ _ _ _ _ q970 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q972 := Oom.fuse_pos _ _ _ _ _ _ q971 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 rfl 2 (@Eq.refl Bool true)))
   have q973 := Oom.fuse_pos _ _ _ _ _ _ q969 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q972 (Oom.FM.Forward.toHolds _ _ q966)
   have q974 := Oom.fuse_neg _ _ _ _ _ _ q958 rfl rfl rfl false false q973
   have q975 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
   have q976 := Oom.fuse_cancel _ _ _ _ _ _ q975 (Oom.L (4 * width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q977 := Oom.fuse_both _ _ _ _ _ _ q976 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 0) rfl
   have q978 := Oom.fuse_neg _ _ _ _ _ _ q977 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q979 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q954 q974 q978)
   have q980 := Oom.fuse_pos _ _ _ _ _ _ q943 rfl rfl rfl true _ q949 q979
   have q981 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.L (4 * width SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q982 := Oom.fuse_cancel _ _ _ _ _ _ q981 q935 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q983 := Oom.fuse_both _ _ _ _ _ _ q982 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q984 := Oom.fuse_neg _ _ _ _ _ _ q983 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q980
   have q985 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q935 (Oom.dot (Int.ofNat 1) q795 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q935
     (Oom.dot (Int.ofNat 1) (Oom.L (4 * width SignType)) Oom.dotZ)))) _ q321 q939 q984
   have q986 := Oom.fuse_cancel _ _ _ _ _ _ q41 q935 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q987 := Oom.fuse_both _ _ _ _ _ _ q986 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q988 := Oom.fuse_pos _ _ _ _ _ _ q987 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q985)
   let q989 := Oom.L q24
   have q990 := Oom.fuse_left _ _ _ _ _ _ q33 q935 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q991 := Oom.fuse_cancel _ _ _ _ _ _ q990 q989 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q992 := Oom.fuse_both _ _ _ _ _ _ q991 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q993 := Oom.fuse_neg _ _ _ _ _ _ q992 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q988
   have q994 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q989 (Oom.dot (Int.ofNat 1) q935 Oom.dotZ)))) _ _ (And.left q320) q993 (@Oom.FM.Forward.constImp _ _ q224)
   have q995 := Oom.fuse_cancel _ _ _ _ _ _ q41 q989 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q996 := Oom.fuse_both _ _ _ _ _ _ q995 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q997 := Oom.fuse_pos _ _ _ _ _ _ q996 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q994)
   have q998 := Oom.fuse_left _ _ _ _ _ _ q33 q989 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q999 := Oom.fuse_cancel _ _ _ _ _ _ q998 q315 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1000 := Oom.fuse_both _ _ _ _ _ _ q999 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1001 := Oom.fuse_neg _ _ _ _ _ _ q1000 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q997
   have q1002 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q315 (Oom.dot (Int.ofNat 1) q48 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q315
     (Oom.dot (Int.ofNat 1) q989 Oom.dotZ)))) _ q45 q319 q1001
   have q1003 := Oom.fuse_cancel _ _ _ _ _ _ q41 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1004 := Oom.fuse_both _ _ _ _ _ _ q1003 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1005 := Oom.fuse_pos _ _ _ _ _ _ q1004 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1002)
   have q1006 := Oom.fuse_left _ _ _ _ _ _ q33 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1007 := Oom.fuse_cancel _ _ _ _ _ _ q1006 q34 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1008 := Oom.fuse_both _ _ _ _ _ _ q1007 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q1009 := Oom.fuse_neg _ _ _ _ _ _ q1008 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1005
   have q1010 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 17)
   have q1011 := Oom.fuse_both _ _ _ _ _ _ q1010 q30 (Int.negSucc 15) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q1011 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1013 := Oom.fuse_both _ _ _ _ _ _ q1012 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1014 := Oom.fuse_pos _ _ _ _ _ _ q1013 rfl rfl rfl true _ q506 (Oom.FM.Forward.toHolds _ _ q190)
   have q1015 := Oom.fuse_both _ _ _ _ _ _ q942 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
   have q1016 := Oom.fuse_pos _ _ _ _ _ _ q1015 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1014 q979
   have q1017 := Oom.fuse_cancel _ _ _ _ _ _ q981 q34 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1018 := Oom.fuse_both _ _ _ _ _ _ q1017 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q1019 := Oom.fuse_neg _ _ _ _ _ _ q1018 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1016
   have q1020 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q34 (Oom.dot (Int.ofNat 1) q315 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q34
     (Oom.dot (Int.ofNat 1) (Oom.L (4 * width SignType)) Oom.dotZ)))) _ q44 q1009 q1019
   have q1021 := Oom.fuse_pos _ _ _ _ _ _ q43 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1020)
   have q1022 := Oom.fuse_neg _ _ _ _ _ _ q38 rfl rfl rfl false false q1021
   have q1023 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
   have q1024 := @Eq.refl ℕ (@Finset.sum (Fin (headLen E)) ℕ _ (@Finset.univ (Fin (headLen E)) (Fintype.ofFinite (Fin (headLen E)))) (fun i => 0))
   have q1025 := Oom.eq_le (tally fun (i : Fin (headLen E)) => OfNat.ofNat (nat_lit 0)) _ q1024
   have q1026 := @Eq.refl ℕ (Nat.card (Fin (headLen E)) * peak fun (i : Fin (headLen E)) => OfNat.ofNat (nat_lit 0))
   have q1027 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q1026))
   have q1029 := peak_le (fun (q1028 : Fin (headLen E)) => Nat.le_refl 0)
   have q1030 := Oom.fuse_cancel _ _ _ _ _ _ q480 (Oom.L (peak fun (i : Fin (headLen E)) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1031 := Oom.fuse_both _ _ _ _ _ _ q1030 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1032 := Oom.fuse_neg _ _ _ _ _ _ q1031 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q484
   have q1033 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin (headLen E)) => OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
     (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1029) q1032
   have q1034 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (peak fun (i : Fin (headLen E)) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1035 := Oom.fuse_both _ _ _ _ _ _ q1034 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1036 := Oom.fuse_pos _ _ _ _ _ _ q1035 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1033)
   let q1037 := Oom.L (Nat.card (Fin (headLen E)) * peak fun (i : Fin (headLen E)) => OfNat.ofNat (nat_lit 0))
   let q1038 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1037 Oom.dotZ)
   have q1039 := Oom.FM.Forward.constImp (Oom.Miss false q1038) _ q1036
   have q1040 := Oom.FM.Forward.lift2 (Oom.Miss false q1038) _ _ q1027 (@Oom.FM.Forward.trivialImp _) q1039
   have q1041 := Oom.fuse_cancel _ _ _ _ _ _ q39 q1037 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1042 := Oom.fuse_both _ _ _ _ _ _ q1041 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1043 := Oom.fuse_pos _ _ _ _ _ _ q1042 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1040)
   have q1044 := Oom.fuse_left _ _ _ _ _ _ q29 q1037 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1045 := Oom.fuse_cancel _ _ _ _ _ _ q1044 (@Oom.L (@Finset.sum (Fin (headLen E)) ℕ _ (@Finset.univ (Fin (headLen E)) (Fintype.ofFinite (Fin (headLen E)))) (fun i => 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1046 := Oom.fuse_both _ _ _ _ _ _ q1045 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1047 := Oom.fuse_neg _ _ _ _ _ _ q1046 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1043
   have q1048 := @Oom.sum_bound (Fin (headLen E)) (Fintype.ofFinite (Fin (headLen E))) (fun i => 0)
   have q1049 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin (headLen E)) ℕ _ (@Finset.univ (Fin (headLen E)) (Fintype.ofFinite (Fin (headLen E)))) (fun i =>
     0))) (Oom.dot (Int.ofNat 1) q1037 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1048) q1047
   have q1050 := Oom.fuse_cancel _ _ _ _ _ _ q39 (@Oom.L (@Finset.sum (Fin (headLen E)) ℕ _ (@Finset.univ (Fin (headLen E)) (Fintype.ofFinite (Fin (headLen E)))) (fun i => 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1051 := Oom.fuse_both _ _ _ _ _ _ q1050 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1052 := Oom.fuse_pos _ _ _ _ _ _ q1051 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1049)
   have q1053 := Oom.fuse_left _ _ _ _ _ _ q29 (@Oom.L (@Finset.sum (Fin (headLen E)) ℕ _ (@Finset.univ (Fin (headLen E)) (Fintype.ofFinite (Fin (headLen E)))) (fun i => 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1054 := Oom.fuse_cancel _ _ _ _ _ _ q1053 (Oom.L (tally fun (i : Fin (headLen E)) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1055 := Oom.fuse_both _ _ _ _ _ _ q1054 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1056 := Oom.fuse_neg _ _ _ _ _ _ q1055 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1052
   have q1057 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Fin (headLen E)) => OfNat.ofNat (nat_lit 0))) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin
     (headLen E)) ℕ _ (@Finset.univ (Fin (headLen E)) (Fintype.ofFinite (Fin (headLen E)))) (fun i => 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1025) q1056
   have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (tally fun (i : Fin (headLen E)) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1059 := Oom.fuse_both _ _ _ _ _ _ q1058 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1060 := Oom.fuse_pos _ _ _ _ _ _ q1059 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1057)
   have q1061 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q4) Oom.dotZ))) _ q1060
   have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q480 (Oom.L q4) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1064 := Oom.fuse_neg _ _ _ _ _ _ q1063 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q484
   have q1065 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q4) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1023) q1064 q1061
   have q1066 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L q4) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1067 := Oom.fuse_both _ _ _ _ _ _ q1066 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1068 := Oom.fuse_pos _ _ _ _ _ _ q1067 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1065)
   have q1069 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q36 q912))) _ q1068
   have q1070 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
   have q1071 := Oom.fuse_both _ _ _ _ _ _ q1070 q30 (Int.ofNat 16) (Int.negSucc 39) (Int.negSucc 5) rfl
   have q1072 := Oom.fuse_cancel _ _ _ _ _ _ q1071 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1073 := Oom.fuse_cancel _ _ _ _ _ _ q1072 q36 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1074 := Oom.fuse_both _ _ _ _ _ _ q1073 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 1) rfl
   let q1076 := Oom.L (X E * q2)
   have q1079 := Oom.fuse_right _ _ _ _ _ _ q29 q30 (Int.negSucc 39) (Int.ofNat 40) rfl
   have q1080 := Oom.fuse_right _ _ _ _ _ _ q1079 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1081 := Oom.fuse_left _ _ _ _ _ _ q1080 q1076 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1082 := Oom.fuse_cancel _ _ _ _ _ _ q1081 q36 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1083 := Oom.fuse_both _ _ _ _ _ _ q1082 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q39 q30 (Int.ofNat 40) (Int.negSucc 39) rfl
   have q1085 := Oom.fuse_cancel _ _ _ _ _ _ q1084 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1086 := Oom.fuse_cancel _ _ _ _ _ _ q1085 q1076 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1087 := Oom.fuse_both _ _ _ _ _ _ q1086 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1092 := fun (q1088 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1076 (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.negSucc 0) q32 Oom.dotZ))))) (q1089 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 Oom.dotZ))) (q1090 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
     (@Oom.Order.ins _ q1076 _ _ _ (@Oom.Order.step _ _ q32 _ _ _ rfl) rfl) q1088) q1089 q1090
   have q1093 := Oom.fuse_cancel _ _ _ _ _ _ q1079 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1094 := Oom.fuse_left _ _ _ _ _ _ q1093 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1095 := Oom.fuse_cancel _ _ _ _ _ _ q1094 q1076 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1096 := Oom.fuse_both _ _ _ _ _ _ q1095 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1097 := Oom.fuse_neg _ _ _ _ _ _ q1096 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q1084 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo _ _ q2 rfl 40 rfl (@Eq.refl Bool true))))
   have q1098 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 40) (Int.ofNat 20001)
   have q1099 := Oom.fuse_cancel _ _ _ _ _ _ q1098 q30 (Int.negSucc 39) (Int.ofNat 1) rfl
   have q1100 := Oom.fuse_both _ _ _ _ _ _ q1099 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q1101 := Oom.fuse_pos _ _ _ _ _ _ q1100 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q74
   have q1102 := Oom.fuse_right _ _ _ _ _ _ q39 q30 (Int.negSucc 39) (Int.negSucc 39) rfl
   have q1103 := Oom.fuse_cancel _ _ _ _ _ _ q1102 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1104 := Oom.fuse_both _ _ _ _ _ _ q1103 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1105 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 40) (@Eq.refl Bool true)
   have q1106 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 39) q30 Oom.dotZ))) q1105
   have q1107 := Oom.fuse_pos _ _ _ _ _ _ q1104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1101 q1106
   let q1108 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1076 (Oom.dot (Int.negSucc 0) q32 (Oom.dot (Int.negSucc 39) q30 Oom.dotZ)))
   have q1109 := Oom.FM.Forward.constImp (Oom.Miss false q1108) _ q1107
   have q1110 := Oom.fuse_pos _ _ _ _ _ _ q186 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q74
   have q1111 := Oom.fuse_pos _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1110 (Oom.FM.Forward.toHolds _ _ q190)
   have q1112 := Oom.FM.Forward.constImp (Oom.Miss false q1108) _ q1111
   have q1113 := Oom.FM.Forward.lift3 _ _ _ _ q1092 q1097 q1112 q1109
   have q1114 := Oom.fuse_pos _ _ _ _ _ _ q1087 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1113)
   have q1115 := Oom.fuse_neg _ _ _ _ _ _ q1083 rfl rfl rfl true true q1114
   have q1119 := fun (q1 : Nat.lt (X E * q2) q27) => have q1078 := (fun (q1075 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q36 (Oom.dot (Int.negSucc 0) q1076 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1076 q36 _ _ rfl) q1075) :); have q1116 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1078 q1115) :);
     have q1117 := (Oom.fuse_pos _ _ _ _ _ _ q1074 rfl rfl rfl false _ q331 q1116 :); (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q36 (Oom.dot (Int.ofNat 1) q34 Oom.dotZ)))) _ _
                                                                                         (And.right q28) q1022 q1069 q1117 :)
   exact Nat.le_of_not_gt q1119)

end Engine

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
