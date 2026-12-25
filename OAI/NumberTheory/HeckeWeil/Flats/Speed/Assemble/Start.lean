-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Representation
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Finish

/-!
# Starting representation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

set_option maxHeartbeats 4000000 in
/-- At initial height and one tick per block. Use a single public term;
each block guesses also the call pins, so we have the finish format. -/
lemma start {c : Scale} (w : c.Worker) (tag : c.Taggable w)
    (l : Level c) (d : l.d = c.h) (t : l.t = 1) :
    ∃ r : Rep l, ∀ x, r.eval x = ∏ a, w (x a) := by
  have tag' : Tagged w l.n l.w c.s c.workerCost c.workerCost := by
    rw [Level.n, Level.w, d]
    exact tag
  obtain ⟨m, hm, F, ⟨g, hg, s, gs, hs⟩, hw⟩ := tag'
  have mc : m ≤ l.calls := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                               let q3 := Oom.V c.S
                               have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 31) (Int.negSucc 31) rfl
                               have q5 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q6 := Oom.fuse_cancel _ _ _ _ _ _ q5 (Oom.L (Level.calls l)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q7 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 31)
                               have q9 := Oom.fuse_both _ _ _ _ _ _ q8 q3 (Int.negSucc 31) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               let q13 := Oom.V (shield 1000000000000000000 * c.dS)
                               have q15 := fun (q12 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q13 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ q13 q3 _ _ rfl) q12)
                               have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                               have q17 := Oom.fuse_left _ _ _ _ _ _ q16 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q19 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q20 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q19
                               have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                               have q22 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                               have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q19
                               let q26 := Oom.V (shield 1000000000000000000 * c.R)
                               have q28 := fun (q25 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q26 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q26 _ _ _ rfl) q25)
                               let q30 := Oom.V (shield 1000000000000000000 * c.R0)
                               have q32 := fun (q29 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q30 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q30 _ _ _ rfl) q29)
                               have q33 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                               let q36 := Oom.V (shield 1000000000000000000 * c.M)
                               have q38 := fun (q35 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q36 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q36 _ _ _ rfl) q35)
                               have q39 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                               have q43 := fun (q41 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                 (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q41)
                               have q44 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                               have q45 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q44)
                               have q46 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                               have q48 := Oom.fuse_pos _ _ _ _ _ _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q45
                               have q49 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                               have q52 := Oom.fuse_neg _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q48
                               have q53 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q43 q52)
                               have q54 := Oom.fuse_pos _ _ _ _ _ _ q40 rfl rfl rfl true _ Oom.miss_zero q53
                               have q55 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                               have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q36 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q57 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                               have q58 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q57
                               have q59 := Oom.fuse_neg _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q54
                               have q60 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q36 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q59
                               have q61 := Oom.fuse_cancel _ _ _ _ _ _ q2 q36 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                               have q63 := Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q60)
                               have q64 := Oom.fuse_left _ _ _ _ _ _ q16 q36 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q57
                               have q67 := Oom.fuse_neg _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q63
                               have q68 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q38 q67)
                               have q69 := Oom.fuse_pos _ _ _ _ _ _ q34 rfl rfl rfl true _ Oom.miss_zero q68
                               have q70 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                               have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q72 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                               have q73 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q72
                               have q74 := Oom.fuse_neg _ _ _ _ _ _ q73 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q69
                               have q75 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q30 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q74
                               have q76 := Oom.fuse_cancel _ _ _ _ _ _ q2 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                               have q78 := Oom.fuse_pos _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q75)
                               have q79 := Oom.fuse_left _ _ _ _ _ _ q16 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q72
                               have q82 := Oom.fuse_neg _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q78
                               have q83 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q32 q82)
                               have q84 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                               have q86 := Oom.fuse_pos _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q83
                               have q87 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                               have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q89 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q90 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q89
                               have q91 := Oom.fuse_neg _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q86
                               have q92 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q91
                               have q93 := Oom.fuse_cancel _ _ _ _ _ _ q2 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                               have q95 := Oom.fuse_pos _ _ _ _ _ _ q94 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q92)
                               have q96 := Oom.fuse_left _ _ _ _ _ _ q16 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q89
                               have q99 := Oom.fuse_neg _ _ _ _ _ _ q98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q95
                               have q100 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q28 q99)
                               have q101 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                               have q103 := Oom.fuse_pos _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q100
                               have q104 := Oom.fuse_neg _ _ _ _ _ _ q24 rfl rfl rfl false false q103
                               have q105 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q104
                               have q106 := Oom.fuse_cancel _ _ _ _ _ _ q2 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                               have q108 := Oom.fuse_pos _ _ _ _ _ _ q107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q105)
                               have q109 := Oom.fuse_neg _ _ _ _ _ _ q20 rfl rfl rfl false false q108
                               have q110 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q15 q109)
                               have q111 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q112 := Oom.fuse_cancel _ _ _ _ _ _ q111 q3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q113 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                               have q114 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q113
                               have q115 := Oom.fuse_pos _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q110
                               have q116 := Oom.fuse_right _ _ _ _ _ _ q16 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                               let q117 := Oom.L c.s
                               have q118 := Oom.fuse_left _ _ _ _ _ _ q116 q117 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q121 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                               have q122 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q125 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                               have q126 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q3 Oom.dotZ)) :) q125
                               have q127 := Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q126
                               have q128 := Oom.fuse_left _ _ _ _ _ _ q116 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q117 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q131 := Oom.fuse_neg _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q127
                               have q132 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q117 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _ q121 q131
                               have q133 := Oom.fuse_cancel _ _ _ _ _ _ q122 q117 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q135 := Oom.fuse_pos _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q132)
                               have q136 := Oom.fuse_neg _ _ _ _ _ _ q120 rfl rfl rfl false false q135
                               have q137 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L m) (Oom.dot (Int.ofNat 1) q117 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ hm) q136
                               have q138 := Oom.fuse_pos _ _ _ _ _ _ q11 rfl rfl rfl true _ q115 (Oom.FM.Forward.toHolds _ _ q137)
                               let q140 := Level.volume l
                               let q141 := Oom.L (q140 / Level.hop l)
                               have q142 := Oom.eq_le _ (Level.calls l) (@Eq.refl ℕ (q140 / Level.hop l))
                               have q144 := fun (q139 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Level.calls l)) (Oom.dot (Int.negSucc 0) q141 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q142
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q141 _ _ _ rfl) q139)
                               have q145 := Oom.fuse_right _ _ _ _ _ _ q16 q3 (Int.negSucc 31) (Int.ofNat 32) rfl
                               have q146 := Oom.fuse_left _ _ _ _ _ _ q145 q141 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 (Oom.L (Level.calls l)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q149 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                               have q150 := Oom.binary_eq _ _ (@Level.G_pow c l) (Binary.pow l.GBits q149)
                               have q151 := Oom.binary_num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                               have q152 := Oom.binary_eq _ _ (@Level.d_pow c l) (Binary.pow l.dBits q149)
                               have q153 := Binary.mul (Binary.pow c.h q149) (Oom.binary_eq _ _ (Oom.eq_bwd _ _ d) q152)
                               have q154 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q149)
                               have q155 := Oom.binary_eq _ _ (Scale.P_eq c) (Binary.div q153 (Binary.pow 4 q154))
                               have q156 := Oom.binary_eq (Level.B l) _ rfl (Binary.mul (Oom.binary_eq _ _ t q151) q155)
                               have q157 := Oom.binary_eq (Level.n l) _ rfl (Binary.pow l.d q149)
                               have q158 := Oom.binary_eq (Level.w l) _ rfl (Binary.mul q152 (Binary.pow (shield 104) q154))
                               have q159 := Oom.binary_eq (Level.hop l) _ rfl (Binary.mul q157 q158)
                               have q160 := Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq q140 _ rfl (Binary.mul q150 q156)) q159
                               let q161 := Oom.L (Level.hop l)
                               have q162 := Oom.fuse_left _ _ _ _ _ _ q145 q161 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q163 := Oom.fuse_left _ _ _ _ _ _ q162 (Oom.L q140) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 q141 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q166 := Oom.fuse_both _ _ _ _ _ _ q2 q3 (Int.ofNat 32) (Int.negSucc 135) (Int.negSucc 103) rfl
                               let q167 := Oom.V c.dp
                               have q168 := Oom.fuse_right _ _ _ _ _ _ q166 q167 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               let q169 := Oom.V c.h
                               have q170 := Oom.fuse_right _ _ _ _ _ _ q168 q169 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q171 := Oom.fuse_left _ _ _ _ _ _ q170 q161 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 (Oom.L q140) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q174 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.negSucc 103) (Int.ofNat 104) rfl
                               have q175 := Oom.fuse_cancel _ _ _ _ _ _ q174 q167 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                               have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q169 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 q161 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q179 := Oom.eq_le (Level.hop l) _ (@Eq.refl ℕ (Level.n l * Level.w l))
                               let q180 := Oom.L (Level.n l * Level.w l)
                               have q181 := Oom.fuse_right _ _ _ _ _ _ q16 q3 (Int.ofNat 104) (Int.negSucc 103) rfl
                               have q182 := Oom.fuse_right _ _ _ _ _ _ q181 q167 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               have q183 := Oom.fuse_right _ _ _ _ _ _ q182 q169 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q184 := Oom.fuse_left _ _ _ _ _ _ q183 q180 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q161 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               let q188 := Oom.L (Level.w l)
                               let q189 := Oom.L (Level.n l)
                               let q191 := Oom.dot (Int.negSucc 0) q180 Oom.dotZ
                               have q192 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Level.n l * Level.w l))
                               have q194 := fun (q187 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q180 (Oom.dot (Int.ofNat 1) q188 (Oom.dot (Int.ofNat 1) q189 Oom.dotZ))))) (q190 : Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU q191)) => And.left q192 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q180 _ _ _ (@Oom.Order.step _ _ q189 q188 _ _ rfl) rfl) q187) q190
                               have q195 := Oom.fuse_left _ _ _ _ _ _ q183 q189 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q196 := Oom.fuse_left _ _ _ _ _ _ q195 q188 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 q180 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q199 := Oom.fuse_left _ _ _ _ _ _ q175 q169 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q200 := Oom.fuse_left _ _ _ _ _ _ q199 q189 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q188 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q203 := Oom.Laws.L_leRow _ _ (Oom.eq_le (Level.n l) _ (@Eq.refl ℕ (2 ^ l.d :)))
                               have q204 := Oom.fuse_right _ _ _ _ _ _ q16 q169 (Int.ofNat 1) (Int.negSucc 0) rfl
                               let q205 := Oom.L (2 ^ l.d)
                               have q206 := Oom.fuse_left _ _ _ _ _ _ q204 q205 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q207 := Oom.fuse_cancel _ _ _ _ _ _ q206 q189 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q209 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ l.d :))
                               have q210 := Oom.fuse_cancel _ _ _ _ _ _ q2 q169 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.V l.d) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q213 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V l.d) (Oom.dot (Int.ofNat 1) q169 Oom.dotZ))) (Oom.Laws.V_le _ _ (Oom.eq_le _ _ d))
                               have q214 := Oom.fuse_pos _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q213
                               have q215 := Oom.fuse_left _ _ _ _ _ _ q204 (Oom.V l.d) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q216 := Oom.fuse_cancel _ _ _ _ _ _ q215 q205 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q218 := Oom.fuse_neg _ _ _ _ _ _ q217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q214
                               have q219 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q205 (Oom.dot (Int.ofNat 1) (Oom.V l.d) Oom.dotZ)))) _ q209 q218
                               have q220 := Oom.fuse_cancel _ _ _ _ _ _ q210 q205 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q222 := Oom.fuse_pos _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q219)
                               have q223 := Oom.fuse_neg _ _ _ _ _ _ q208 rfl rfl rfl false false q222
                               have q224 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q189 (Oom.dot (Int.ofNat 1) q205 Oom.dotZ)))) _ q203 q223
                               have q225 := Oom.fuse_cancel _ _ _ _ _ _ q210 q189 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q227 := Oom.fuse_pos _ _ _ _ _ _ q226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q224)
                               let q229 := Oom.L (l.d * c.s ^ shield 104)
                               let q230 := Oom.L (c.s ^ shield 104)
                               let q232 := Oom.dot (Int.negSucc 0) q229 Oom.dotZ
                               have q234 := fun (q228 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q229 (Oom.dot (Int.ofNat 1) q230 (Oom.dot (Int.ofNat 1) (Oom.L l.d) Oom.dotZ))))) (q231 : Oom.Miss false
                                 (Oom.dot (Int.negSucc 0) Oom.dotU q232)) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q229 _ _ _ (@Oom.Order.step _ _ _ q230 _ _ rfl) rfl) q228) q231
                               have q235 := Oom.fuse_left _ _ _ _ _ _ q182 (Oom.L l.d) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q236 := Oom.fuse_left _ _ _ _ _ _ q235 q230 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q237 := Oom.fuse_cancel _ _ _ _ _ _ q236 q229 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q239 := Oom.fuse_left _ _ _ _ _ _ q174 q167 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q240 := Oom.fuse_left _ _ _ _ _ _ q239 (Oom.L l.d) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q241 := Oom.fuse_cancel _ _ _ _ _ _ q240 q230 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q243 := Oom.fuse_right _ _ _ _ _ _ q16 q167 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               have q244 := Oom.fuse_left _ _ _ _ _ _ q243 (Oom.L c.h) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 (Oom.L l.d) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q247 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                               have q248 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                               have q249 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                               have q250 := Oom.fuse_right _ _ _ _ _ _ q249 q167 (Int.ofNat 10000) (Int.negSucc 0) rfl
                               have q251 := Oom.fuse_left _ _ _ _ _ _ q250 (Oom.L c.p) (Int.ofNat 10000) (Int.ofNat 1) rfl
                               let q252 := Oom.L (c.p ^ shield 10000)
                               have q253 := Oom.fuse_cancel _ _ _ _ _ _ q251 q252 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q255 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                               have q256 := Oom.fuse_right _ _ _ _ _ _ q16 q167 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q257 := Oom.fuse_left _ _ _ _ _ _ q256 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 (Oom.L c.p) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q260 := Oom.fuse_cancel _ _ _ _ _ _ q2 q167 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q263 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                               have q264 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q167 Oom.dotZ)) :) q263
                               have q265 := Oom.fuse_pos _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q264
                               have q266 := Oom.fuse_neg _ _ _ _ _ _ q259 rfl rfl rfl false false q265
                               have q267 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.p) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q255 q266
                               have q268 := Oom.fuse_cancel _ _ _ _ _ _ q260 (Oom.L c.p) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q270 := Oom.fuse_pos _ _ _ _ _ _ q269 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q267)
                               have q271 := Oom.fuse_neg _ _ _ _ _ _ q254 rfl rfl rfl false false q270
                               have q272 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                               have q273 := Oom.fuse_right _ _ _ _ _ _ q272 q3 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                               have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 q167 (Int.negSucc 9999) (Int.ofNat 1) rfl
                               have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q276 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q277 := Oom.fuse_cancel _ _ _ _ _ _ q276 q3 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q278 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q279 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q278
                               have q280 := Oom.fuse_pos _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q110
                               have q283 := fun (q281 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q167 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                 (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q167 _ _ rfl) q281)
                               have q284 := Oom.fuse_right _ _ _ _ _ _ q16 q3 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q285 := Oom.fuse_left _ _ _ _ _ _ q284 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q286 := Oom.fuse_cancel _ _ _ _ _ _ q285 q167 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q288 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                               have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q291 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q3 Oom.dotZ)))
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                               have q292 := Oom.fuse_pos _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q291
                               have q293 := Oom.fuse_neg _ _ _ _ _ _ q287 rfl rfl rfl false false q292
                               have q294 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q283 q293)
                               have q295 := Oom.fuse_pos _ _ _ _ _ _ q275 rfl rfl rfl true _ q280 q294
                               have q296 := Oom.fuse_cancel _ _ _ _ _ _ q243 q252 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q298 := Oom.fuse_neg _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q295
                               let q299 := Oom.dot (Int.negSucc 0) q252 Oom.dotZ
                               have q300 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q252 (Oom.dot (Int.ofNat 10000) (Oom.L c.p) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU q299)) _ q248 q271 q298
                               have q301 := Oom.fuse_cancel _ _ _ _ _ _ q2 q167 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                               have q302 := Oom.fuse_cancel _ _ _ _ _ _ q301 q252 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q303 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q304 := Oom.fuse_pos _ _ _ _ _ _ q303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q300)
                               have q305 := Oom.fuse_left _ _ _ _ _ _ q243 q252 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 (Oom.L c.h) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q308 := Oom.fuse_neg _ _ _ _ _ _ q307 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q304
                               have q309 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.h) (Oom.dot (Int.ofNat 1) q252 Oom.dotZ)))) _ q247 q308
                               have q310 := Oom.fuse_cancel _ _ _ _ _ _ q301 (Oom.L c.h) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q312 := Oom.fuse_pos _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q309)
                               have q313 := Oom.fuse_neg _ _ _ _ _ _ q246 rfl rfl rfl false false q312
                               have q314 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L l.d) (Oom.dot (Int.ofNat 1) (Oom.L c.h) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                 (Oom.eq_le _ _ d)) q313
                               have q315 := Oom.fuse_cancel _ _ _ _ _ _ q301 (Oom.L l.d) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q317 := Oom.fuse_pos _ _ _ _ _ _ q316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q314)
                               have q318 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ shield 104 :)) _ (shield_eq 104) (@Eq.refl Bool true)
                               have q319 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
                               have q320 := Oom.fuse_right _ _ _ _ _ _ q319 q3 (Int.ofNat 104) (Int.negSucc 0) rfl
                               have q321 := Oom.fuse_left _ _ _ _ _ _ q320 q117 (Int.ofNat 104) (Int.ofNat 1) rfl
                               have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q324 := Oom.fuse_neg _ _ _ _ _ _ q323 rfl rfl rfl false false q135
                               have q325 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 q3 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q327 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q328 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q327
                               have q329 := Oom.fuse_pos _ _ _ _ _ _ q328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q110
                               have q330 := Oom.fuse_cancel _ _ _ _ _ _ q181 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q332 := Oom.fuse_neg _ _ _ _ _ _ q331 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q329
                               let q333 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q230 Oom.dotZ)
                               have q334 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q230 (Oom.dot (Int.ofNat 104) q117 Oom.dotZ)))) (Oom.Miss false q333) _ q318 q324 q332
                               have q335 := Oom.fuse_pos _ _ _ _ _ _ q242 rfl rfl rfl true _ q317 (Oom.FM.Forward.toHolds _ _ q334)
                               have q336 := Oom.fuse_neg _ _ _ _ _ _ q238 rfl rfl rfl false false q335
                               have q337 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000104) (Int.ofNat 10000000000000000000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q3 (Int.negSucc 10000000000000000000103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q339 := @Eq.refl ℤ (Int.negSucc 10000000000000000000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q340 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q339
                               have q341 := Oom.fuse_pos _ _ _ _ _ _ q340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q110
                               have q342 := Oom.fuse_both _ _ _ _ _ _ q272 q3 (Int.negSucc 103) (Int.negSucc 999999999999999999) (Int.negSucc 10000000000000000000103) rfl
                               have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 q167 (Int.negSucc 9999) (Int.ofNat 1) rfl
                               have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q345 := Oom.fuse_pos _ _ _ _ _ _ q344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q341 q294
                               have q346 := Oom.fuse_cancel _ _ _ _ _ _ q182 q229 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q348 := Oom.fuse_neg _ _ _ _ _ _ q347 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q345
                               have q349 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q234 q336 q348)
                               have q350 := Oom.fuse_cancel _ _ _ _ _ _ q175 q229 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q352 := Oom.fuse_pos _ _ _ _ _ _ q351 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q349
                               have q353 := Oom.fuse_left _ _ _ _ _ _ q182 q229 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q354 := Oom.fuse_cancel _ _ _ _ _ _ q353 q188 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q356 := Oom.fuse_neg _ _ _ _ _ _ q355 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q352
                               have q357 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q188 (Oom.dot (Int.ofNat 1) q229 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q356
                               have q358 := Oom.fuse_pos _ _ _ _ _ _ q202 rfl rfl rfl true _ q227 (Oom.FM.Forward.toHolds _ _ q357)
                               have q359 := Oom.fuse_neg _ _ _ _ _ _ q198 rfl rfl rfl false false q358
                               have q360 := Oom.fuse_left _ _ _ _ _ _ q2 q3 (Int.negSucc 103) (Int.negSucc 103) rfl
                               have q361 := Oom.fuse_both _ _ _ _ _ _ q360 q167 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                               have q362 := Oom.fuse_cancel _ _ _ _ _ _ q361 q169 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q363 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q364 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                               have q365 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103)
                               have q366 := Oom.fuse_both _ _ _ _ _ _ q364 q3 (Int.negSucc 103) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103) q365
                               have q367 := Oom.fuse_cancel _ _ _ _ _ _ q366 q167 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q369 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000104)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q370 := Oom.fuse_cancel _ _ _ _ _ _ q369 q3 (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q371 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q372 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q371
                               have q373 := Oom.fuse_pos _ _ _ _ _ _ q372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q110
                               have q374 := Oom.fuse_pos _ _ _ _ _ _ q368 rfl rfl rfl true _ q373 q294
                               let q376 := Oom.V (shield 1000000000000000000 * c.dT)
                               have q378 := fun (q375 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q169 (Oom.dot (Int.negSucc 0) q376 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c) (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ q376 q169 _ _ rfl) q375)
                               have q379 := Oom.fuse_right _ _ _ _ _ _ q16 q167 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                               have q380 := Oom.fuse_left _ _ _ _ _ _ q379 q376 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 q169 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q383 := Oom.fuse_right _ _ _ _ _ _ q21 q167 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                               have q384 := Oom.fuse_left _ _ _ _ _ _ q383 (Oom.V c.dT) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                               have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 q376 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               let q388 := Oom.V (shield 1000000000000000000 * c.dJ)
                               have q390 := fun (q387 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dT) (Oom.dot (Int.negSucc 0) q388 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q388 _ _ _ rfl) q387)
                               have q391 := Oom.fuse_right _ _ _ _ _ _ q16 q167 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                               have q392 := Oom.fuse_left _ _ _ _ _ _ q391 q388 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q393 := Oom.fuse_cancel _ _ _ _ _ _ q392 (Oom.V c.dT) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q394 := Oom.fuse_both _ _ _ _ _ _ q393 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q395 := Oom.fuse_right _ _ _ _ _ _ q21 q167 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q396 := Oom.fuse_left _ _ _ _ _ _ q395 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                               have q397 := Oom.fuse_cancel _ _ _ _ _ _ q396 q388 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q401 := fun (q399 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) =>
                                 Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q399)
                               have q402 := Oom.fuse_right _ _ _ _ _ _ q16 q167 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q403 := Oom.fuse_left _ _ _ _ _ _ q402 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q406 := Oom.fuse_cancel _ _ _ _ _ _ q2 q167 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                               have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q409 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q167 Oom.dotZ)))
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                               have q410 := Oom.fuse_pos _ _ _ _ _ _ q408 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q409
                               have q411 := Oom.fuse_neg _ _ _ _ _ _ q405 rfl rfl rfl false false q410
                               have q412 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q401 q411)
                               have q413 := Oom.fuse_cancel _ _ _ _ _ _ q406 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q415 := Oom.fuse_pos _ _ _ _ _ _ q414 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q412
                               have q416 := Oom.fuse_neg _ _ _ _ _ _ q398 rfl rfl rfl false false q415
                               have q417 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q388 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q416
                               have q418 := Oom.fuse_cancel _ _ _ _ _ _ q2 q167 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                               have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q388 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q421 := Oom.fuse_pos _ _ _ _ _ _ q420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q417)
                               have q422 := Oom.fuse_neg _ _ _ _ _ _ q394 rfl rfl rfl false false q421
                               have q423 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q390 q422)
                               have q424 := Oom.fuse_cancel _ _ _ _ _ _ q418 (Oom.V c.dT) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q426 := Oom.fuse_pos _ _ _ _ _ _ q425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q423
                               have q427 := Oom.fuse_neg _ _ _ _ _ _ q386 rfl rfl rfl false false q426
                               have q428 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q376 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dT) Oom.dotZ)))) _
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q427
                               have q429 := Oom.fuse_cancel _ _ _ _ _ _ q2 q167 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                               have q430 := Oom.fuse_cancel _ _ _ _ _ _ q429 q376 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q432 := Oom.fuse_pos _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q428)
                               have q433 := Oom.fuse_neg _ _ _ _ _ _ q382 rfl rfl rfl false false q432
                               have q434 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q378 q433)
                               have q435 := Oom.fuse_pos _ _ _ _ _ _ q363 rfl rfl rfl true _ q374 q434
                               have q436 := Oom.fuse_cancel _ _ _ _ _ _ q183 q180 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q438 := Oom.fuse_neg _ _ _ _ _ _ q437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q435
                               have q439 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q194 q359 q438)
                               have q440 := Oom.fuse_cancel _ _ _ _ _ _ q176 q180 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q441 := Oom.fuse_both _ _ _ _ _ _ q440 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q442 := Oom.fuse_pos _ _ _ _ _ _ q441 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q439
                               have q443 := Oom.fuse_neg _ _ _ _ _ _ q186 rfl rfl rfl false false q442
                               have q444 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q161 (Oom.dot (Int.ofNat 1) q180 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q179) q443
                               have q445 := Oom.fuse_pos _ _ _ _ _ _ q178 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q444)
                               let q447 := Oom.L (l.G * Level.B l)
                               have q449 := fun (q446 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q140) (Oom.dot (Int.negSucc 0) q447 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ q140 (@Eq.refl ℕ
                                 (l.G * Level.B l))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q447 _ _ _ rfl) q446)
                               have q450 := Oom.fuse_right _ _ _ _ _ _ q16 q3 (Int.negSucc 135) (Int.ofNat 136) rfl
                               have q451 := Oom.fuse_right _ _ _ _ _ _ q450 q167 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                               have q452 := Oom.fuse_right _ _ _ _ _ _ q451 q169 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q453 := Oom.fuse_left _ _ _ _ _ _ q452 q447 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q454 := Oom.fuse_cancel _ _ _ _ _ _ q453 (Oom.L q140) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q455 := Oom.fuse_both _ _ _ _ _ _ q454 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q456 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 136) (Int.negSucc 135) rfl
                               have q457 := Oom.fuse_cancel _ _ _ _ _ _ q456 q167 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 q169 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q459 := Oom.fuse_cancel _ _ _ _ _ _ q458 q447 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q460 := Oom.fuse_both _ _ _ _ _ _ q459 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               let q462 := Oom.L (Level.B l)
                               have q466 := fun (q461 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q447 (Oom.dot (Int.negSucc 0) q462 (Oom.dot (Int.negSucc 0) (Oom.L l.G) Oom.dotZ))))) (q463 : Oom.Miss false
                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L l.G) Oom.dotZ))) (q464 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q462 Oom.dotZ))) =>
                                 Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q447 _ _ _ (@Oom.Order.step _ _ _ q462 _ _ rfl) rfl) q461) q463 q464
                               have q467 := Oom.fuse_left _ _ _ _ _ _ q452 (Oom.L l.G) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q468 := Oom.fuse_left _ _ _ _ _ _ q467 q462 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q469 := Oom.fuse_cancel _ _ _ _ _ _ q468 q447 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q470 := Oom.fuse_both _ _ _ _ _ _ q469 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q471 := Oom.fuse_both _ _ _ _ _ _ q2 q3 (Int.ofNat 136) (Int.ofNat 4) (Int.ofNat 140) rfl
                               have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 q167 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               have q473 := Oom.fuse_cancel _ _ _ _ _ _ q472 q169 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q474 := Oom.fuse_left _ _ _ _ _ _ q473 (Oom.L l.G) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q475 := Oom.fuse_cancel _ _ _ _ _ _ q474 q462 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q476 := Oom.fuse_both _ _ _ _ _ _ q475 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               let q478 := Oom.L (c.s ^ shield 140)
                               have q480 := fun (q477 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L l.G) (Oom.dot (Int.negSucc 0) q478 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Level.G_low c l)
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q478 _ _ _ rfl) q477)
                               have q481 := Oom.fuse_right _ _ _ _ _ _ q16 q3 (Int.negSucc 139) (Int.ofNat 140) rfl
                               have q482 := Oom.fuse_left _ _ _ _ _ _ q481 q478 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q483 := Oom.fuse_cancel _ _ _ _ _ _ q482 (Oom.L l.G) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q484 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q485 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 140 :)) _ (shield_eq 140) (@Eq.refl Bool true)
                               have q486 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 140)
                               have q487 := Oom.fuse_right _ _ _ _ _ _ q486 q3 (Int.negSucc 139) (Int.ofNat 1) rfl
                               have q488 := Oom.fuse_left _ _ _ _ _ _ q487 q117 (Int.negSucc 139) (Int.negSucc 0) rfl
                               have q489 := Oom.fuse_cancel _ _ _ _ _ _ q488 q478 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q493 := fun (q491 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q117 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                 (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q117 _ _ rfl) q491)
                               have q494 := Oom.fuse_right _ _ _ _ _ _ q16 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q495 := Oom.fuse_left _ _ _ _ _ _ q494 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q496 := Oom.fuse_cancel _ _ _ _ _ _ q495 q117 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q497 := Oom.fuse_both _ _ _ _ _ _ q496 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q498 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q499 := Oom.fuse_cancel _ _ _ _ _ _ q498 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q500 := Oom.fuse_both _ _ _ _ _ _ q499 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q501 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                               have q502 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q3 Oom.dotZ)) :) q501
                               have q503 := Oom.fuse_pos _ _ _ _ _ _ q500 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q502
                               have q504 := Oom.fuse_neg _ _ _ _ _ _ q497 rfl rfl rfl false false q503
                               have q505 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q493 q504)
                               have q506 := Oom.fuse_cancel _ _ _ _ _ _ q498 q117 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q508 := Oom.fuse_pos _ _ _ _ _ _ q507 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q505
                               have q509 := Oom.fuse_neg _ _ _ _ _ _ q490 rfl rfl rfl false false q508
                               have q510 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q478 (Oom.dot (Int.negSucc 139) q117 Oom.dotZ)))) _ q485 q509
                               have q511 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 140) (Int.negSucc 139) rfl
                               have q512 := Oom.fuse_cancel _ _ _ _ _ _ q511 q478 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q514 := Oom.fuse_pos _ _ _ _ _ _ q513 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q510)
                               have q515 := Oom.fuse_neg _ _ _ _ _ _ q484 rfl rfl rfl false false q514
                               have q516 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q480 q515)
                               have q517 := Oom.fuse_cancel _ _ _ _ _ _ q511 (Oom.L l.G) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q519 := Oom.fuse_pos _ _ _ _ _ _ q518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q516
                               let q521 := Oom.L (l.t * c.P)
                               have q523 := fun (q520 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q462 (Oom.dot (Int.negSucc 0) q521 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ (Level.B l) (@Eq.refl ℕ
                                 (l.t * c.P))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q521 q462 _ _ rfl) q520)
                               have q524 := Oom.fuse_right _ _ _ _ _ _ q16 q3 (Int.ofNat 4) (Int.negSucc 3) rfl
                               have q525 := Oom.fuse_right _ _ _ _ _ _ q524 q167 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                               have q526 := Oom.fuse_right _ _ _ _ _ _ q525 q169 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q527 := Oom.fuse_left _ _ _ _ _ _ q526 q521 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q528 := Oom.fuse_cancel _ _ _ _ _ _ q527 q462 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q530 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.negSucc 3) (Int.ofNat 4) rfl
                               have q531 := Oom.fuse_cancel _ _ _ _ _ _ q530 q167 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               have q532 := Oom.fuse_cancel _ _ _ _ _ _ q531 q169 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 q521 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               let q536 := Oom.L c.P
                               let q537 := Oom.L l.t
                               have q541 := fun (q535 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q521 (Oom.dot (Int.negSucc 0) q536 (Oom.dot (Int.negSucc 0) q537 Oom.dotZ))))) (q538 : Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q537 Oom.dotZ))) (q539 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q536 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q521 _ _ _ (@Oom.Order.step _ _ q537 q536 _ _ rfl) rfl) q535) q538 q539
                               have q542 := Oom.fuse_left _ _ _ _ _ _ q526 q537 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q543 := Oom.fuse_left _ _ _ _ _ _ q542 q536 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q544 := Oom.fuse_cancel _ _ _ _ _ _ q543 q521 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q545 := Oom.fuse_both _ _ _ _ _ _ q544 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q546 := Oom.fuse_cancel _ _ _ _ _ _ q2 q537 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q547 := Oom.fuse_both _ _ _ _ _ _ q546 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q549 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Level.t_pow c l))
                               have q551 := fun (q548 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q537 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ l.tBits)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q549
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q537 _ _ rfl) q548)
                               have q552 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ l.tBits :))
                               have q553 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V l.tBits) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q554 := Oom.fuse_cancel _ _ _ _ _ _ q553 (Oom.L (2 ^ l.tBits) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q556 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V l.tBits) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q557 := Oom.fuse_both _ _ _ _ _ _ q556 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q558 := Oom.fuse_pos _ _ _ _ _ _ q557 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor _))
                               have q559 := Oom.fuse_neg _ _ _ _ _ _ q555 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q558
                               have q560 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ l.tBits)) (Oom.dot (Int.negSucc 0) (Oom.V l.tBits) Oom.dotZ))) :) _ q552 q559
                               have q561 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L (2 ^ l.tBits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q563 := Oom.fuse_pos _ _ _ _ _ _ q562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q560)
                               have q564 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.L (2 ^ l.tBits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q565 := Oom.fuse_cancel _ _ _ _ _ _ q564 q537 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q566 := Oom.fuse_both _ _ _ _ _ _ q565 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q567 := Oom.fuse_neg _ _ _ _ _ _ q566 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q563
                               have q568 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q551 q567)
                               have q569 := Oom.fuse_pos _ _ _ _ _ _ q547 rfl rfl rfl true _ Oom.miss_zero q568
                               let q571 := Oom.L (2 ^ c.h * c.h / c.s ^ 4)
                               have q573 := fun (q570 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q536 (Oom.dot (Int.negSucc 0) q571 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _
                                 (Scale.P_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q571 q536 _ _ rfl) q570)
                               let q574 := Oom.L (2 ^ c.h * c.h)
                               let q575 := Oom.L (c.s ^ 4)
                               have q576 := Oom.fuse_left _ _ _ _ _ _ q526 q575 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q577 := Oom.fuse_left _ _ _ _ _ _ q576 q574 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q578 := Oom.fuse_cancel _ _ _ _ _ _ q577 q571 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q580 := Oom.fuse_left _ _ _ _ _ _ q2 q3 (Int.negSucc 3) (Int.negSucc 3) rfl
                               have q581 := Oom.fuse_cancel _ _ _ _ _ _ q580 q167 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               have q582 := Oom.fuse_cancel _ _ _ _ _ _ q581 q169 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q583 := Oom.fuse_left _ _ _ _ _ _ q582 q575 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q584 := Oom.fuse_cancel _ _ _ _ _ _ q583 q574 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q586 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                               have q587 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                               have q588 := Oom.fuse_right _ _ _ _ _ _ q587 q3 (Int.ofNat 4) (Int.negSucc 0) rfl
                               have q589 := Oom.fuse_left _ _ _ _ _ _ q588 q117 (Int.ofNat 4) (Int.ofNat 1) rfl
                               have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 q575 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q592 := Oom.fuse_neg _ _ _ _ _ _ q591 rfl rfl rfl false false q135
                               have q593 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q594 := Oom.fuse_cancel _ _ _ _ _ _ q593 q3 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q595 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q596 := Oom.fuse_both _ _ _ _ _ _ q594 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q595
                               have q597 := Oom.fuse_pos _ _ _ _ _ _ q596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q110
                               have q598 := Oom.fuse_cancel _ _ _ _ _ _ q524 q575 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q599 := Oom.fuse_both _ _ _ _ _ _ q598 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q600 := Oom.fuse_neg _ _ _ _ _ _ q599 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q597
                               let q601 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q575 Oom.dotZ)
                               have q602 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q575 (Oom.dot (Int.ofNat 4) q117 Oom.dotZ)))) (Oom.Miss false q601) _ q586 q592 q600
                               have q603 := Oom.fuse_cancel _ _ _ _ _ _ q530 q575 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q604 := Oom.fuse_both _ _ _ _ _ _ q603 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q605 := Oom.fuse_pos _ _ _ _ _ _ q604 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q602)
                               have q606 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (2 ^ c.h * c.h :))
                               let q607 := Oom.L (2 ^ c.h)
                               have q608 := Oom.fuse_right _ _ _ _ _ _ q16 q167 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                               have q609 := Oom.fuse_right _ _ _ _ _ _ q608 q169 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q610 := Oom.fuse_left _ _ _ _ _ _ q609 (Oom.L c.h) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q611 := Oom.fuse_left _ _ _ _ _ _ q610 q607 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q612 := Oom.fuse_cancel _ _ _ _ _ _ q611 q574 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q613 := Oom.fuse_both _ _ _ _ _ _ q612 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q614 := Oom.fuse_left _ _ _ _ _ _ q2 q167 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                               have q615 := Oom.fuse_cancel _ _ _ _ _ _ q614 q169 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q616 := Oom.fuse_left _ _ _ _ _ _ q615 (Oom.L c.h) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q617 := Oom.fuse_cancel _ _ _ _ _ _ q616 q607 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q618 := Oom.fuse_both _ _ _ _ _ _ q617 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q621 := fun (q619 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.h) q299))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c)))
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q252 _ _ q299 rfl) q619)
                               have q622 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                               have q623 := Oom.fuse_right _ _ _ _ _ _ q249 q167 (Int.negSucc 9999) (Int.ofNat 1) rfl
                               have q624 := Oom.fuse_left _ _ _ _ _ _ q623 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                               have q625 := Oom.fuse_cancel _ _ _ _ _ _ q624 q252 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q626 := Oom.fuse_both _ _ _ _ _ _ q625 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q629 := fun (q627 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                 (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q627)
                               have q630 := Oom.fuse_right _ _ _ _ _ _ q16 q167 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q631 := Oom.fuse_left _ _ _ _ _ _ q630 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q632 := Oom.fuse_cancel _ _ _ _ _ _ q631 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q633 := Oom.fuse_both _ _ _ _ _ _ q632 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q634 := Oom.fuse_cancel _ _ _ _ _ _ q2 q167 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q635 := Oom.fuse_cancel _ _ _ _ _ _ q634 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q636 := Oom.fuse_both _ _ _ _ _ _ q635 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q637 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                               have q638 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q167 Oom.dotZ)) :) q637
                               have q639 := Oom.fuse_pos _ _ _ _ _ _ q636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q638
                               have q640 := Oom.fuse_neg _ _ _ _ _ _ q633 rfl rfl rfl false false q639
                               have q641 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q629 q640)
                               have q642 := Oom.fuse_cancel _ _ _ _ _ _ q634 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q643 := Oom.fuse_both _ _ _ _ _ _ q642 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q644 := Oom.fuse_pos _ _ _ _ _ _ q643 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q641
                               have q645 := Oom.fuse_neg _ _ _ _ _ _ q626 rfl rfl rfl false false q644
                               have q646 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q252 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q622 q645
                               have q647 := Oom.fuse_cancel _ _ _ _ _ _ q2 q167 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               have q648 := Oom.fuse_cancel _ _ _ _ _ _ q647 q252 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q649 := Oom.fuse_both _ _ _ _ _ _ q648 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q650 := Oom.fuse_pos _ _ _ _ _ _ q649 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q646)
                               have q651 := Oom.fuse_left _ _ _ _ _ _ q608 q252 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q652 := Oom.fuse_cancel _ _ _ _ _ _ q651 (Oom.L c.h) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q653 := Oom.fuse_both _ _ _ _ _ _ q652 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q654 := Oom.fuse_neg _ _ _ _ _ _ q653 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q650
                               have q655 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q621 q654)
                               have q656 := Oom.fuse_cancel _ _ _ _ _ _ q647 (Oom.L c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q657 := Oom.fuse_both _ _ _ _ _ _ q656 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q658 := Oom.fuse_pos _ _ _ _ _ _ q657 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q655
                               have q659 := Oom.fuse_pos _ _ _ _ _ _ q618 rfl rfl rfl true _ q658 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powTwo_lo _ _ rfl))
                               have q660 := Oom.fuse_neg _ _ _ _ _ _ q613 rfl rfl rfl false false q659
                               have q661 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                               have q662 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                               have q663 := Oom.fuse_right _ _ _ _ _ _ q661 q3 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q662
                               have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 q167 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q666 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q667 := Oom.fuse_cancel _ _ _ _ _ _ q666 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q668 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q669 := Oom.fuse_both _ _ _ _ _ _ q667 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q668
                               have q670 := Oom.fuse_pos _ _ _ _ _ _ q669 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q110
                               have q671 := Oom.fuse_pos _ _ _ _ _ _ q665 rfl rfl rfl false _ q670 q294
                               have q672 := Oom.fuse_right _ _ _ _ _ _ q2 q167 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                               have q673 := Oom.fuse_cancel _ _ _ _ _ _ q672 q169 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q674 := Oom.fuse_both _ _ _ _ _ _ q673 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q675 := Oom.fuse_pos _ _ _ _ _ _ q674 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q671 q434
                               have q676 := Oom.fuse_right _ _ _ _ _ _ q2 q169 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q677 := Oom.fuse_cancel _ _ _ _ _ _ q676 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q678 := Oom.fuse_both _ _ _ _ _ _ q677 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q679 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.h :))
                               have q680 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q607 (Oom.dot (Int.negSucc 0) q169 Oom.dotZ))) q679
                               have q681 := Oom.fuse_pos _ _ _ _ _ _ q678 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q675 q680
                               let q682 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q574 (Oom.dot (Int.negSucc 0) q169 (Oom.dot (Int.negSucc 9999) q167 Oom.dotZ)))
                               have q683 := Oom.FM.Forward.constImp (Oom.Miss false q682) _ q681
                               have q684 := Oom.fuse_right _ _ _ _ _ _ q2 q167 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q685 := Oom.fuse_cancel _ _ _ _ _ _ q684 (Oom.L c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q687 := Oom.fuse_pos _ _ _ _ _ _ q279 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q110
                               have q688 := Oom.fuse_pos _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q687 q294
                               have q689 := Oom.fuse_pos _ _ _ _ _ _ q686 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q688 q655
                               have q690 := Oom.FM.Forward.constImp (Oom.Miss false q682) _ q689
                               let q691 := Oom.dot (Int.negSucc 0) (Oom.L c.h) Oom.dotZ
                               have q692 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q574 (Oom.dot (Int.negSucc 0) q607 q691)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q607 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q691)) _ q606 q660 q683 q690
                               have q693 := Oom.fuse_pos _ _ _ _ _ _ q585 rfl rfl rfl true _ q605 (Oom.FM.Forward.toHolds _ _ q692)
                               have q694 := Oom.fuse_neg _ _ _ _ _ _ q579 rfl rfl rfl false false q693
                               have q695 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                               have q696 := Oom.fuse_right _ _ _ _ _ _ q587 q3 (Int.negSucc 3) (Int.ofNat 1) rfl
                               have q697 := Oom.fuse_left _ _ _ _ _ _ q696 q117 (Int.negSucc 3) (Int.negSucc 0) rfl
                               have q698 := Oom.fuse_cancel _ _ _ _ _ _ q697 q575 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q699 := Oom.fuse_both _ _ _ _ _ _ q698 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q700 := Oom.fuse_neg _ _ _ _ _ _ q699 rfl rfl rfl false false q508
                               have q701 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q575 (Oom.dot (Int.negSucc 3) q117 Oom.dotZ)))) _ q695 q700
                               have q702 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 3) (Int.negSucc 3) rfl
                               have q703 := Oom.fuse_cancel _ _ _ _ _ _ q702 q575 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q704 := Oom.fuse_both _ _ _ _ _ _ q703 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q705 := Oom.fuse_pos _ _ _ _ _ _ q596 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q110
                               have q706 := Oom.fuse_pos _ _ _ _ _ _ q704 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q705 (Oom.FM.Forward.toHolds _ _ q701)
                               let q707 := Oom.dot (Int.negSucc 0) q169 (Oom.dot (Int.negSucc 9999) q167 (Oom.dot (Int.ofNat 4) q3 Oom.dotZ))
                               have q708 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q571 q707))) _ q706
                               have q709 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q571 (Oom.dot (Int.negSucc 0) q574 (Oom.dot (Int.ofNat 1) q575 Oom.dotZ))))) (Oom.Miss false q601) _
                                 (@Oom.Laws.L_div_exact _ _ _ rfl q153 (Binary.pow 4 q154)) q694 q708
                               have q710 := Oom.fuse_cancel _ _ _ _ _ _ q532 q571 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q711 := Oom.fuse_both _ _ _ _ _ _ q710 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q712 := Oom.fuse_pos _ _ _ _ _ _ q711 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q709)
                               have q713 := Oom.fuse_left _ _ _ _ _ _ q526 q571 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q714 := Oom.fuse_cancel _ _ _ _ _ _ q713 q536 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q716 := Oom.fuse_neg _ _ _ _ _ _ q715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q712
                               have q717 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q573 q716)
                               have q718 := Oom.fuse_left _ _ _ _ _ _ q532 q537 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q719 := Oom.fuse_cancel _ _ _ _ _ _ q718 q536 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q720 := Oom.fuse_both _ _ _ _ _ _ q719 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q721 := Oom.fuse_pos _ _ _ _ _ _ q720 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q569 q717
                               have q722 := Oom.fuse_neg _ _ _ _ _ _ q545 rfl rfl rfl false false q721
                               have q723 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q724 := Oom.fuse_right _ _ _ _ _ _ q723 q167 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q725 := Oom.fuse_right _ _ _ _ _ _ q724 q169 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q726 := Oom.fuse_cancel _ _ _ _ _ _ q725 q536 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q727 := Oom.fuse_both _ _ _ _ _ _ q726 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q728 := Oom.fuse_left _ _ _ _ _ _ q2 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q729 := Oom.fuse_both _ _ _ _ _ _ q728 q167 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                               have q730 := Oom.fuse_cancel _ _ _ _ _ _ q729 q169 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q731 := Oom.fuse_both _ _ _ _ _ _ q730 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q732 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q733 := Oom.fuse_cancel _ _ _ _ _ _ q732 q3 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q734 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q735 := Oom.fuse_both _ _ _ _ _ _ q733 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q734
                               have q736 := Oom.fuse_pos _ _ _ _ _ _ q735 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q110
                               have q737 := Oom.fuse_both _ _ _ _ _ _ q364 q3 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                               have q738 := Oom.fuse_cancel _ _ _ _ _ _ q737 q167 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q739 := Oom.fuse_both _ _ _ _ _ _ q738 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q740 := Oom.fuse_pos _ _ _ _ _ _ q739 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q736 q294
                               have q741 := Oom.fuse_pos _ _ _ _ _ _ q731 rfl rfl rfl false _ q740 q434
                               have q742 := Oom.fuse_pos _ _ _ _ _ _ q727 rfl rfl rfl false _ q741 q717
                               have q743 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q521 q707))) _ q742
                               have q744 := Oom.FM.Forward.lift3 _ _ _ _ q541 q722 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q546 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q568)) q743
                               have q745 := Oom.fuse_pos _ _ _ _ _ _ q534 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q744)
                               have q746 := Oom.fuse_neg _ _ _ _ _ _ q529 rfl rfl rfl false false q745
                               have q747 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q523 q746)
                               have q748 := Oom.fuse_pos _ _ _ _ _ _ q476 rfl rfl rfl true _ q519 q747
                               have q749 := Oom.fuse_neg _ _ _ _ _ _ q470 rfl rfl rfl false false q748
                               have q750 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 140) (Int.ofNat 140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q751 := Oom.fuse_cancel _ _ _ _ _ _ q750 q3 (Int.negSucc 139) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q752 := @Eq.refl ℤ (Int.negSucc 140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q753 := Oom.fuse_both _ _ _ _ _ _ q751 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q752
                               have q754 := Oom.fuse_pos _ _ _ _ _ _ q753 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q110
                               have q755 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 139) (Int.negSucc 139) rfl
                               have q756 := Oom.fuse_cancel _ _ _ _ _ _ q755 (Oom.L l.G) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q757 := Oom.fuse_both _ _ _ _ _ _ q756 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q758 := Oom.fuse_pos _ _ _ _ _ _ q757 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q754 q516
                               let q759 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q447 (Oom.dot (Int.negSucc 0) q169 (Oom.dot (Int.negSucc 9999) q167 (Oom.dot (Int.negSucc 135) q3 Oom.dotZ))))
                               have q760 := Oom.FM.Forward.constImp (Oom.Miss false q759) _ q758
                               have q761 := Oom.fuse_cancel _ _ _ _ _ _ q725 q462 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q762 := Oom.fuse_both _ _ _ _ _ _ q761 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q763 := Oom.fuse_pos _ _ _ _ _ _ q762 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q741 q747
                               have q764 := Oom.FM.Forward.constImp (Oom.Miss false q759) _ q763
                               have q765 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q466 q749 q760 q764)
                               have q766 := Oom.fuse_pos _ _ _ _ _ _ q460 rfl rfl rfl true _ Oom.miss_zero q765
                               have q767 := Oom.fuse_neg _ _ _ _ _ _ q455 rfl rfl rfl false false q766
                               have q768 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q449 q767)
                               have q769 := Oom.fuse_pos _ _ _ _ _ _ q173 rfl rfl rfl true _ q445 q768
                               have q770 := Oom.fuse_neg _ _ _ _ _ _ q165 rfl rfl rfl false false q769
                               have q771 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 103) (Int.negSucc 103) rfl
                               have q772 := Oom.fuse_right _ _ _ _ _ _ q771 q167 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q773 := Oom.fuse_right _ _ _ _ _ _ q772 q169 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q774 := Oom.fuse_cancel _ _ _ _ _ _ q773 q161 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q775 := Oom.fuse_both _ _ _ _ _ _ q774 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q777 := Oom.eq_le _ (Level.hop l) (@Eq.refl ℕ (Level.n l * Level.w l))
                               have q779 := fun (q776 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q161 q191))) => Oom.Laws.L_leRow _ _ q777 (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ q180 q161 _ q191 rfl) q776)
                               have q780 := Oom.fuse_right _ _ _ _ _ _ q16 q3 (Int.negSucc 103) (Int.ofNat 104) rfl
                               have q781 := Oom.fuse_right _ _ _ _ _ _ q780 q167 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                               have q782 := Oom.fuse_right _ _ _ _ _ _ q781 q169 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q783 := Oom.fuse_left _ _ _ _ _ _ q782 q180 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q784 := Oom.fuse_cancel _ _ _ _ _ _ q783 q161 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q785 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q786 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 104) (Int.negSucc 103) rfl
                               have q787 := Oom.fuse_cancel _ _ _ _ _ _ q786 q167 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               have q788 := Oom.fuse_cancel _ _ _ _ _ _ q787 q169 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q789 := Oom.fuse_cancel _ _ _ _ _ _ q788 q180 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q790 := Oom.fuse_both _ _ _ _ _ _ q789 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q795 := fun (q791 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q180 (Oom.dot (Int.negSucc 0) q188 (Oom.dot (Int.negSucc 0) q189 Oom.dotZ))))) (q792 : Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q189 Oom.dotZ))) (q793 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q188 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q180 _ _ _ (@Oom.Order.step _ _ q189 q188 _ _ rfl) rfl) q791) q792 q793
                               have q796 := Oom.fuse_left _ _ _ _ _ _ q782 q189 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q797 := Oom.fuse_left _ _ _ _ _ _ q796 q188 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q798 := Oom.fuse_cancel _ _ _ _ _ _ q797 q180 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q799 := Oom.fuse_both _ _ _ _ _ _ q798 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q800 := Oom.fuse_left _ _ _ _ _ _ q787 q169 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q801 := Oom.fuse_left _ _ _ _ _ _ q800 q189 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q802 := Oom.fuse_cancel _ _ _ _ _ _ q801 q188 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q803 := Oom.fuse_both _ _ _ _ _ _ q802 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q806 := fun (q804 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q189 (Oom.dot (Int.negSucc 0) q205 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ (Level.n l) (@Eq.refl ℕ
                                 (2 ^ l.d :))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q205 q189 _ _ rfl) q804)
                               have q807 := Oom.fuse_right _ _ _ _ _ _ q16 q169 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q808 := Oom.fuse_left _ _ _ _ _ _ q807 q205 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q809 := Oom.fuse_cancel _ _ _ _ _ _ q808 q189 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q810 := Oom.fuse_both _ _ _ _ _ _ q809 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q811 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ l.d :))
                               have q814 := fun (q812 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V l.d) (Oom.dot (Int.negSucc 0) q169 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ d))
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q169 _ _ _ rfl) q812)
                               have q815 := Oom.fuse_cancel _ _ _ _ _ _ q2 q169 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q816 := Oom.fuse_cancel _ _ _ _ _ _ q815 (Oom.V l.d) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q817 := Oom.fuse_both _ _ _ _ _ _ q816 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q818 := Oom.fuse_pos _ _ _ _ _ _ q817 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q814)
                               have q819 := Oom.fuse_left _ _ _ _ _ _ q807 (Oom.V l.d) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q820 := Oom.fuse_cancel _ _ _ _ _ _ q819 q205 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q821 := Oom.fuse_both _ _ _ _ _ _ q820 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q822 := Oom.fuse_neg _ _ _ _ _ _ q821 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q818
                               have q823 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q205 (Oom.dot (Int.negSucc 0) (Oom.V l.d) Oom.dotZ)))) _ q811 q822
                               have q824 := Oom.fuse_cancel _ _ _ _ _ _ q815 q205 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q825 := Oom.fuse_both _ _ _ _ _ _ q824 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q826 := Oom.fuse_pos _ _ _ _ _ _ q825 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q823)
                               have q827 := Oom.fuse_neg _ _ _ _ _ _ q810 rfl rfl rfl false false q826
                               have q828 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q806 q827)
                               have q829 := Oom.fuse_cancel _ _ _ _ _ _ q815 q189 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q830 := Oom.fuse_both _ _ _ _ _ _ q829 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q831 := Oom.fuse_pos _ _ _ _ _ _ q830 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q828
                               have q834 := fun (q832 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q188 q232))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ q229 q188 _ q232 rfl) q832)
                               have q839 := fun (q835 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q229 (Oom.dot (Int.negSucc 0) q230 (Oom.dot (Int.negSucc 0) (Oom.L l.d) Oom.dotZ))))) (q836 : Oom.Miss false
                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L l.d) Oom.dotZ))) (q837 : Oom.Miss false q333) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q229 _ _ _
                                 (@Oom.Order.step _ _ _ q230 _ _ rfl) rfl) q835) q836 q837
                               have q840 := Oom.fuse_left _ _ _ _ _ _ q781 (Oom.L l.d) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q841 := Oom.fuse_left _ _ _ _ _ _ q840 q230 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q842 := Oom.fuse_cancel _ _ _ _ _ _ q841 q229 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q843 := Oom.fuse_both _ _ _ _ _ _ q842 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q844 := Oom.fuse_left _ _ _ _ _ _ q786 q167 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                               have q845 := Oom.fuse_left _ _ _ _ _ _ q844 (Oom.L l.d) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q846 := Oom.fuse_cancel _ _ _ _ _ _ q845 q230 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q847 := Oom.fuse_both _ _ _ _ _ _ q846 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q850 := fun (q848 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L l.d) q691))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ d)) (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ _ _ _ q691 rfl) q848)
                               have q851 := Oom.fuse_left _ _ _ _ _ _ q608 (Oom.L c.h) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q852 := Oom.fuse_cancel _ _ _ _ _ _ q851 (Oom.L l.d) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q853 := Oom.fuse_both _ _ _ _ _ _ q852 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q854 := Oom.fuse_neg _ _ _ _ _ _ q853 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q658
                               have q855 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q850 q854)
                               have q856 := Oom.fuse_cancel _ _ _ _ _ _ q647 (Oom.L l.d) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q858 := Oom.fuse_pos _ _ _ _ _ _ q857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q855
                               have q859 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 104 :)) _ (shield_eq 104) (@Eq.refl Bool true)
                               have q860 := Oom.fuse_right _ _ _ _ _ _ q319 q3 (Int.negSucc 103) (Int.ofNat 1) rfl
                               have q861 := Oom.fuse_left _ _ _ _ _ _ q860 q117 (Int.negSucc 103) (Int.negSucc 0) rfl
                               have q862 := Oom.fuse_cancel _ _ _ _ _ _ q861 q230 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q863 := Oom.fuse_both _ _ _ _ _ _ q862 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q864 := Oom.fuse_neg _ _ _ _ _ _ q863 rfl rfl rfl false false q508
                               have q865 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q230 (Oom.dot (Int.negSucc 103) q117 Oom.dotZ)))) _ q859 q864
                               have q866 := Oom.fuse_pos _ _ _ _ _ _ q847 rfl rfl rfl true _ q858 (Oom.FM.Forward.toHolds _ _ q865)
                               have q867 := Oom.fuse_neg _ _ _ _ _ _ q843 rfl rfl rfl false false q866
                               let q868 := Oom.dot (Int.negSucc 9999) q167 (Oom.dot (Int.negSucc 103) q3 Oom.dotZ)
                               let q869 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q229 q868)
                               have q870 := Oom.fuse_cancel _ _ _ _ _ _ q684 (Oom.L l.d) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q871 := Oom.fuse_both _ _ _ _ _ _ q870 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q872 := Oom.fuse_pos _ _ _ _ _ _ q871 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q688 q855
                               have q873 := Oom.FM.Forward.constImp (Oom.Miss false q869) _ q872
                               have q874 := Oom.fuse_cancel _ _ _ _ _ _ q771 q230 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q875 := Oom.fuse_both _ _ _ _ _ _ q874 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q876 := Oom.fuse_pos _ _ _ _ _ _ q328 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q110
                               have q877 := Oom.fuse_pos _ _ _ _ _ _ q875 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q876 (Oom.FM.Forward.toHolds _ _ q865)
                               have q878 := Oom.FM.Forward.constImp (Oom.Miss false q869) _ q877
                               have q879 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q839 q867 q873 q878)
                               have q880 := Oom.fuse_cancel _ _ _ _ _ _ q787 q229 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q881 := Oom.fuse_both _ _ _ _ _ _ q880 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q882 := Oom.fuse_pos _ _ _ _ _ _ q881 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q879
                               have q883 := Oom.fuse_left _ _ _ _ _ _ q781 q229 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q884 := Oom.fuse_cancel _ _ _ _ _ _ q883 q188 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q885 := Oom.fuse_both _ _ _ _ _ _ q884 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q886 := Oom.fuse_neg _ _ _ _ _ _ q885 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q882
                               have q887 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q834 q886)
                               have q888 := Oom.fuse_pos _ _ _ _ _ _ q803 rfl rfl rfl true _ q831 q887
                               have q889 := Oom.fuse_neg _ _ _ _ _ _ q799 rfl rfl rfl false false q888
                               let q890 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q180 (Oom.dot (Int.negSucc 0) q169 q868))
                               have q891 := Oom.fuse_cancel _ _ _ _ _ _ q676 q189 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q892 := Oom.fuse_both _ _ _ _ _ _ q891 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q893 := Oom.fuse_pos _ _ _ _ _ _ q892 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q675 q828
                               have q894 := Oom.FM.Forward.constImp (Oom.Miss false q890) _ q893
                               have q895 := Oom.fuse_cancel _ _ _ _ _ _ q772 q188 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q896 := Oom.fuse_both _ _ _ _ _ _ q895 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q897 := Oom.fuse_pos _ _ _ _ _ _ q340 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q110
                               have q898 := Oom.fuse_pos _ _ _ _ _ _ q344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q897 q294
                               have q899 := Oom.fuse_pos _ _ _ _ _ _ q896 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q898 q887
                               have q900 := Oom.FM.Forward.constImp (Oom.Miss false q890) _ q899
                               have q901 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q795 q889 q894 q900)
                               have q902 := Oom.fuse_pos _ _ _ _ _ _ q790 rfl rfl rfl true _ Oom.miss_zero q901
                               have q903 := Oom.fuse_neg _ _ _ _ _ _ q785 rfl rfl rfl false false q902
                               have q904 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q779 q903)
                               have q905 := Oom.fuse_pos _ _ _ _ _ _ q372 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q110
                               have q906 := Oom.fuse_pos _ _ _ _ _ _ q368 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q905 q294
                               have q907 := Oom.fuse_pos _ _ _ _ _ _ q363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q906 q434
                               have q908 := Oom.fuse_pos _ _ _ _ _ _ q775 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q907 q904
                               have q909 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q141 (Oom.dot (Int.negSucc 31) q3 Oom.dotZ)))) _ q908
                               have q910 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q141 (Oom.dot (Int.negSucc 0) (Oom.L q140) (Oom.dot (Int.ofNat 1) q161 Oom.dotZ))))) (Oom.Miss false
                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q161 Oom.dotZ))) _ q160 q770 q909
                               have q911 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 32) (Int.negSucc 31) rfl
                               have q912 := Oom.fuse_cancel _ _ _ _ _ _ q911 q141 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q913 := Oom.fuse_both _ _ _ _ _ _ q912 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q914 := Oom.fuse_pos _ _ _ _ _ _ q913 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q910)
                               have q915 := Oom.fuse_neg _ _ _ _ _ _ q148 rfl rfl rfl false false q914
                               have q916 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q144 q915)
                               have q917 := Oom.fuse_pos _ _ _ _ _ _ q7 rfl rfl rfl true _ q138 q916
                               have q918 := fun (q1 : Nat.lt (Level.calls l) m) => And.left (Oom.Laws.L_ltRow _ _ q1) q917
                               exact Nat.le_of_not_gt q918)
  let one : Bank := { α := Unit }
  let e : l.Block ≃ c.Tick := Fintype.equivOfCardEq (by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := Level.count l
                                                         have q3 := Oom.eq_le _ _ (@Oom.fcard (Fin q2) (Fin.fintype q2))
                                                         have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                         have q5 := Oom.fuse_right _ _ _ _ _ _ q4 (Oom.V c.dT) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         let q6 := Oom.L (Nat.card (Fin q2))
                                                         have q7 := Oom.fuse_left _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         let q8 := Oom.L (Fintype.card (Fin q2))
                                                         have q9 := Oom.fuse_cancel _ _ _ _ _ _ q7 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                         have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V c.dT) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q15 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q2))
                                                         have q16 := Oom.Laws.L_leRow _ _ (Oom.eq_le q2 _ (@Eq.refl ℕ (c.T / l.t)))
                                                         have q17 := And.right (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.T / l.t)))
                                                         have q18 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                                                         have q19 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         let q20 := Oom.L c.T
                                                         have q21 := Oom.fuse_cancel _ _ _ _ _ _ q19 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q23 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q25 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                                                         have q26 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.ofNat 1) (Oom.V c.dT) Oom.dotZ)) :) q25
                                                         have q27 := Oom.fuse_pos _ _ _ _ _ _ q24 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q26
                                                         have q28 := Oom.fuse_neg _ _ _ _ _ _ q22 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q27
                                                         have q29 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :) _ q18 q28
                                                         have q30 := Oom.fuse_cancel _ _ _ _ _ _ q12 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q32 := Oom.fuse_pos _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q29)
                                                         have q33 := Oom.fuse_left _ _ _ _ _ _ q5 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         let q34 := Oom.L (c.T / l.t)
                                                         have q35 := Oom.fuse_cancel _ _ _ _ _ _ q33 q34 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q37 := Oom.fuse_neg _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q32
                                                         have q38 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q34 (Oom.dot (Int.ofNat 1) q20 Oom.dotZ)))) _ (And.left q17) q37
                                                         have q39 := Oom.fuse_cancel _ _ _ _ _ _ q12 q34 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q41 := Oom.fuse_pos _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q38)
                                                         have q42 := Oom.fuse_left _ _ _ _ _ _ q5 q34 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         let q43 := Oom.L q2
                                                         have q44 := Oom.fuse_cancel _ _ _ _ _ _ q42 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q46 := Oom.fuse_neg _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q41
                                                         have q47 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.ofNat 1) q34 Oom.dotZ)))) _ q16 q46
                                                         have q48 := Oom.fuse_cancel _ _ _ _ _ _ q12 q43 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q50 := Oom.fuse_pos _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q47)
                                                         have q51 := Oom.fuse_left _ _ _ _ _ _ q5 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q54 := Oom.fuse_neg _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q50
                                                         have q55 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) q43 Oom.dotZ)))) _ q15 q54
                                                         have q56 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q55)
                                                         have q57 := Oom.fuse_neg _ _ _ _ _ _ q10 rfl rfl rfl false false q56
                                                         let q59 := Oom.L (Fintype.card (Fin c.T))
                                                         have q62 := Oom.fuse_right _ _ _ _ _ _ q4 (Oom.V c.dT) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q63 := Oom.fuse_left _ _ _ _ _ _ q62 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         let q67 := Oom.L (Nat.card (Fin c.T))
                                                         have q68 := Oom.eq_bwd _ _ (@Oom.fcard (Fin c.T) (Fin.fintype c.T))
                                                         have q70 := fun (q66 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q59 (Oom.dot (Int.negSucc 0) q67 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q68)
                                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q67 q59 _ _ rfl) q66)
                                                         have q72 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_fin c.T))
                                                         have q74 := fun (q71 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q67 (Oom.dot (Int.negSucc 0) q20 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q72
                                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q20 q67 _ _ rfl) q71)
                                                         have q77 := fun (q75 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                                           (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q20 _ _ rfl) q75)
                                                         have q78 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V c.dT) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q81 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                                                         have q82 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) (Oom.V c.dT) Oom.dotZ)) :) q81
                                                         have q83 := Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q82
                                                         have q84 := Oom.fuse_left _ _ _ _ _ _ q62 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q87 := Oom.fuse_neg _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q83
                                                         have q88 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q77 q87)
                                                         have q89 := Oom.fuse_cancel _ _ _ _ _ _ q78 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q91 := Oom.fuse_pos _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q88
                                                         have q92 := Oom.fuse_left _ _ _ _ _ _ q62 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 q67 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q95 := Oom.fuse_neg _ _ _ _ _ _ q94 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q91
                                                         have q96 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q74 q95)
                                                         have q97 := Oom.fuse_cancel _ _ _ _ _ _ q78 q67 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q99 := Oom.fuse_pos _ _ _ _ _ _ q98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q96
                                                         have q100 := Oom.fuse_left _ _ _ _ _ _ q62 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 q59 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q103 := Oom.fuse_neg _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q99
                                                         have q104 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q70 q103)
                                                         have q105 := Oom.fuse_cancel _ _ _ _ _ _ q78 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q107 := Oom.fuse_pos _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q104
                                                         have q108 := Oom.fuse_neg _ _ _ _ _ _ q65 rfl rfl rfl true true q107
                                                         have q110 := Oom.fuse_cancel _ _ _ _ _ _ q78 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q114 := fun (q1 : Nat.lt (Fintype.card (Fin c.T)) (Fintype.card (Fin q2))) => have q61 := (fun (q58 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8
                                                           (Oom.dot (Int.negSucc 0) q59 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q59 q8 _ _ rfl) q58) :);
                                                           have q109 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q61 q108) :); have q112 := (Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                           (@Eq.refl Bool true) false _ Oom.miss_zero q109 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot
                                                                                                                  (Int.ofNat 1) q6 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q3) q57 q112 :)
                                                         have q116 := Oom.eq_le _ _ (@Oom.fcard (Fin c.T) (Fin.fintype c.T))
                                                         have q117 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin c.T))
                                                         have q118 := Oom.fuse_cancel _ _ _ _ _ _ q33 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q120 := Oom.fuse_neg _ _ _ _ _ _ q119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q32
                                                         have q121 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q67 (Oom.dot (Int.ofNat 1) q20 Oom.dotZ)))) _ q117 q120
                                                         have q122 := Oom.fuse_cancel _ _ _ _ _ _ q12 q67 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q124 := Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q121)
                                                         have q125 := Oom.fuse_left _ _ _ _ _ _ q5 q67 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q128 := Oom.fuse_neg _ _ _ _ _ _ q127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q124
                                                         let q129 := Oom.L l.t
                                                         have q130 := Oom.fuse_cancel _ _ _ _ _ _ q11 q129 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q132 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q135 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q137 := Oom.fuse_pos _ _ _ _ _ _ q136 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                                         have q138 := Oom.fuse_neg _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q137
                                                         have q139 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q129 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                           (Oom.eq_le _ _ t)) q138
                                                         have q140 := Oom.fuse_pos _ _ _ _ _ _ q131 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q139)
                                                         have q144 := Oom.fuse_right _ _ _ _ _ _ q62 q129 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q145 := Oom.fuse_left _ _ _ _ _ _ q144 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 q59 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q149 := Oom.eq_bwd _ _ (@Oom.fcard (Fin q2) (Fin.fintype q2))
                                                         have q151 := fun (q148 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q149)
                                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q6 q8 _ _ rfl) q148)
                                                         have q154 := fun (q152 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q43 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                           (Oom.eq_bwd _ _ (Nat.card_fin q2))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q43 q6 _ _ rfl) q152)
                                                         have q157 := fun (q155 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 0) q34 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ q2
                                                           (@Eq.refl ℕ (c.T / l.t))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q34 q43 _ _ rfl) q155)
                                                         have q160 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                         have q161 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q160)
                                                         have q162 := Oom.binary_num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                                         have q164 := fun (q158 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q34 (Oom.dot (Int.ofNat 1) q129 (Oom.dot (Int.negSucc 0) q20 Oom.dotZ)))))
                                                           (q159 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q129 Oom.dotZ))) => Oom.Laws.L_div_exact _ _ _ rfl q161 (Oom.binary_eq _ _ t q162)
                                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q34 _ _ _ (@Oom.Order.step _ _ q20 q129 _ _ rfl) rfl) q158) q159
                                                         have q165 := Oom.fuse_cancel _ _ _ _ _ _ q92 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q34 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q168 := Oom.fuse_neg _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q91
                                                         have q170 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Level.t_pow c l))
                                                         have q172 := fun (q169 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q129 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ l.tBits)) Oom.dotZ))) :)) =>
                                                           Oom.Laws.L_leRow _ _ q170 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q129 _ _ rfl) q169)
                                                         have q173 := Oom.fuse_right _ _ _ _ _ _ q4 (Oom.V l.tBits) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q174 := Oom.fuse_left _ _ _ _ _ _ q173 (Oom.L (2 ^ l.tBits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q175 := Oom.fuse_cancel _ _ _ _ _ _ q174 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q177 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V l.tBits) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 (Oom.L (2 ^ l.tBits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q180 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ l.tBits :))
                                                         have q181 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ l.tBits)) (Oom.dot (Int.negSucc 0) (Oom.V l.tBits) Oom.dotZ)) :) q180
                                                         have q182 := Oom.fuse_pos _ _ _ _ _ _ q179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q181
                                                         have q183 := Oom.fuse_neg _ _ _ _ _ _ q176 rfl rfl rfl false false q182
                                                         have q184 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q172 q183)
                                                         have q185 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.V l.tBits) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                         have q188 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V l.tBits) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q189 := Oom.fuse_both _ _ _ _ _ _ q188 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                         have q190 := Oom.fuse_pos _ _ _ _ _ _ q189 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor _))
                                                         have q191 := Oom.fuse_pos _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q190 q184
                                                         have q192 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q34 (Oom.dot (Int.ofNat 1) q129 (Oom.dot (Int.negSucc 0)
                                                           (Oom.V c.dT) Oom.dotZ))))) _ q191
                                                         have q193 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q164 q168 q192)
                                                         have q194 := Oom.fuse_cancel _ _ _ _ _ _ q78 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 q34 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q197 := Oom.fuse_pos _ _ _ _ _ _ q196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q193
                                                         have q198 := Oom.fuse_left _ _ _ _ _ _ q144 q34 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q199 := Oom.fuse_cancel _ _ _ _ _ _ q198 q43 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q200 := Oom.fuse_both _ _ _ _ _ _ q199 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q201 := Oom.fuse_neg _ _ _ _ _ _ q200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q197
                                                         have q202 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q157 q201)
                                                         have q203 := Oom.fuse_cancel _ _ _ _ _ _ q194 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q205 := Oom.fuse_pos _ _ _ _ _ _ q204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q202
                                                         have q206 := Oom.fuse_left _ _ _ _ _ _ q144 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q207 := Oom.fuse_cancel _ _ _ _ _ _ q206 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q209 := Oom.fuse_neg _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q205
                                                         have q210 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q154 q209)
                                                         have q211 := Oom.fuse_cancel _ _ _ _ _ _ q194 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q213 := Oom.fuse_pos _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q210
                                                         have q214 := Oom.fuse_left _ _ _ _ _ _ q144 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 q8 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q217 := Oom.fuse_neg _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q213
                                                         have q218 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q151 q217)
                                                         have q219 := Oom.fuse_cancel _ _ _ _ _ _ q194 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q221 := Oom.fuse_pos _ _ _ _ _ _ q220 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q218
                                                         have q222 := Oom.fuse_neg _ _ _ _ _ _ q147 rfl rfl rfl true true q221
                                                         have q224 := Oom.fuse_right _ _ _ _ _ _ q78 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q225 := Oom.fuse_cancel _ _ _ _ _ _ q224 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q229 := fun (q115 : Nat.lt (Fintype.card (Fin q2)) (Fintype.card (Fin c.T))) => have q143 := (fun (q141 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q59
                                                           (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q115) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q8 q59 _ _ rfl) q141) :);
                                                           have q223 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q143 q222) :); have q227 := (Oom.fuse_pos _ _ _ _ _ _ q226 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                           (@Eq.refl Bool true) false _ q140 q223 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q59 (Oom.dot
                                                                                                         (Int.ofNat 1) q67 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q116) q128 q227 :)
                                                         exact Nat.le_antisymm (Nat.le_of_not_gt q114) (Nat.le_of_not_gt q229)))
  let u : l.Time := ⟨0, by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                            have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q4 := Oom.fuse_both _ _ _ _ _ _ q3 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                            have q9 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L l.t) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q12 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L l.t) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q15 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Level.t_pow c l))
                            have q17 := fun (q14 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L l.t) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ l.tBits)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q15
                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q14)
                            have q18 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ l.tBits :))
                            have q19 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V l.tBits) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (2 ^ l.tBits) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q22 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V l.tBits) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q24 := Oom.fuse_pos _ _ _ _ _ _ q23 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor _))
                            have q25 := Oom.fuse_neg _ _ _ _ _ _ q21 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q24
                            have q26 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ l.tBits)) (Oom.dot (Int.negSucc 0) (Oom.V l.tBits) Oom.dotZ))) :) _ q18 q25
                            have q27 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L (2 ^ l.tBits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q29 := Oom.fuse_pos _ _ _ _ _ _ q28 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q26)
                            have q30 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (2 ^ l.tBits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L l.t) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q33 := Oom.fuse_neg _ _ _ _ _ _ q32 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q29
                            have q34 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q17 q33)
                            have q35 := Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl true _ Oom.miss_zero q34
                            have q36 := Oom.fuse_neg _ _ _ _ _ _ q11 rfl rfl rfl false false q35
                            have q39 := fun (q1 : Nat.le l.t 0) => have q7 := (fun (q5 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L l.t) Oom.dotZ)))) =>
                              Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q5) :); have q37 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q7 q36) :);
                              have q38 := (Oom.fuse_pos _ _ _ _ _ _ q4 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q37 :); (Oom.Laws.L_zeroRow _ rfl q38 :)
                            exact Nat.lt_of_not_ge q39)⟩
  let r : Rep l := {
    index := one
    key := one
    bank := { α := (Fin m → Call l.n l.w) × Bits g }
    small := width_unit.le.trans (Nat.zero_le _)
    size_key := width_unit.le.trans (Nat.zero_le _)
    size_bank := by dsimp; (set_option backward.isDefEq.respectTransparency false in
                            let q2 := width ((Fin m → Call (Level.n l) (Level.w l)) × (Fin g → Bool))
                            let q4 := Oom.V l.GBits
                            let q5 := Oom.dot (Int.ofNat 1) q4 Oom.dotZ
                            let q6 := Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103999999999999999999999999999999999999999999999990000000000000000000000000000000000000000003) Oom.dotU q5
                            let q8 := Oom.dot (Int.negSucc 0) q4 Oom.dotZ
                            let q9 := Oom.dot (Int.ofNat 0) Oom.dotU q8
                            let q10 := Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.negSucc 124999999999999999999) q4 Oom.dotZ)
                            let q11 := Oom.dot (Int.negSucc 29) Oom.dotU (Oom.dot (Int.negSucc 12) q4 Oom.dotZ)
                            let q12 := Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.negSucc 250000000000000000000000000000000000000000000000002499999999999999999998) q4 Oom.dotZ)
                            let q13 := Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.negSucc 6250000000000000000000000000000000000000000000000062499999999999999999) q4 Oom.dotZ)
                            let q14 := Oom.dot (Int.ofNat 299999999999999999999999999999999999999999880) Oom.dotU (Oom.dot (Int.negSucc 125000000000000000000000000000000000000000000000001250000000000000000012) q4 Oom.dotZ)
                            let q15 := Oom.dot (Int.ofNat 299999999999999999999999999999999999999999880) Oom.dotU (Oom.dot (Int.negSucc 125000000000000000000000000000000000000000000000001249999999999999999982) q4 Oom.dotZ)
                            let q16 := Oom.dot (Int.negSucc 279999999999999999999999999999999999999999943) Oom.dotU (Oom.dot (Int.negSucc 26) q4 Oom.dotZ)
                            let q17 := Oom.dot (Int.negSucc 1399999999999999999999999999999999999999999579) Oom.dotU (Oom.dot (Int.negSucc 30) q4 Oom.dotZ)
                            have q20 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000103999999999999999999999999999999999999999999999990000000000000000000000000000000000000000004)
                            have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q22 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103999999999999999999999999999999999999999999999990000000000000000000000000000000000000000003)
                            have q23 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0)
                              (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103999999999999999999999999999999999999999999999990000000000000000000000000000000000000000003) (Int.negSucc 0) q22
                            have q25 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000000)
                              (Int.ofNat 125000000000000000000000000000000000000000000000001250000000000000000012999999999999999999999999999999999999999999999998750000000000000000000000000000000000000000500000000000000000003)
                            have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q4 (Int.negSucc 124999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q27 := @Eq.refl ℤ (Int.negSucc 125000000000000000000000000000000000000000000000001250000000000000000012999999999999999999999999999999999999999999999998750000000000000000000000000000000000000000500000000000000000002)
                            have q28 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.negSucc 2)
                              (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103999999999999999999999999999999999999999999999990000000000000000000000000000000000000000003) (Int.negSucc 0) q27
                            have q30 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13)
                              (Int.ofNat 13000000000000000000000000000000000000000000000000130000000000000000001351999999999999999999999999999999999999999999999870000000000000000000000000000000000000000082)
                            have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q4 (Int.negSucc 12) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q32 := @Eq.refl ℤ (Int.negSucc 13000000000000000000000000000000000000000000000000130000000000000000001351999999999999999999999999999999999999999999999870000000000000000000000000000000000000000081)
                            have q33 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.negSucc 29)
                              (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103999999999999999999999999999999999999999999999990000000000000000000000000000000000000000003) (Int.negSucc 0) q32
                            have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000000000000000000000000000000000002499999999999999999999)
                              (Int.ofNat 250000000000000000000000000000000000000000000000005000000000000000000025000000000000000000000000000024999999999999999997749999999999999999999896000000000000000000999999975000000000000000000010000000000000000000010000000000000000000056)
                            have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q4 (Int.negSucc 250000000000000000000000000000000000000000000000002499999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q37 := @Eq.refl ℤ (Int.negSucc 250000000000000000000000000000000000000000000000005000000000000000000025000000000000000000000000000024999999999999999997749999999999999999999896000000000000000000999999975000000000000000000010000000000000000000010000000000000000000055)
                            have q38 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.negSucc 59)
                              (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103999999999999999999999999999999999999999999999990000000000000000000000000000000000000000003) (Int.negSucc 0) q37
                            have q40 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6250000000000000000000000000000000000000000000000062500000000000000000)
                              (Int.ofNat 6250000000000000000000000000000000000000000000000125000000000000000000650000000000000000000000000000624999999999999999944000000000000000000000000000000000000000024999999375000000000000000000000000000000000000000250000000000000000003)
                            have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q4 (Int.negSucc 6250000000000000000000000000000000000000000000000062499999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q42 := @Eq.refl ℤ (Int.negSucc 6250000000000000000000000000000000000000000000000125000000000000000000650000000000000000000000000000624999999999999999944000000000000000000000000000000000000000024999999375000000000000000000000000000000000000000250000000000000000002)
                            have q43 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.negSucc 2)
                              (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103999999999999999999999999999999999999999999999990000000000000000000000000000000000000000003) (Int.negSucc 0) q42
                            have q45 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000000000000000000000000000000000001250000000000000000013)
                              (Int.ofNat 125000000000000000000000000000000000000000000000002500000000000000000026000000000000000000000000000012499999999999999999010000000000000000001352000000000000000000499999987499999999999999999570000000000000000000005000000000000000000172)
                            have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q4 (Int.negSucc 125000000000000000000000000000000000000000000000001250000000000000000012) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q47 := @Eq.refl ℤ (Int.negSucc 125000000000000000000000000000000000000000000000002500000000000000000026000000000000000000000000000012499999999999999999010000000000000000001352000000000000000000499999987499999999999999999570000000000000000000005000000000000000000171)
                            have q48 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 299999999999999999999999999999999999999999880)
                              (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103999999999999999999999999999999999999999999999990000000000000000000000000000000000000000003) (Int.negSucc 0) q47
                            have q50 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000000000000000000000000000000000001249999999999999999983)
                              (Int.ofNat 125000000000000000000000000000000000000000000000002499999999999999999996000000000000000000000000000012499999999999999998709999999999999999998232000000000000000000499999987499999999999999999870000000000000000000005000000000000000000052)
                            have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q4 (Int.negSucc 125000000000000000000000000000000000000000000000001249999999999999999982) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q52 := @Eq.refl ℤ (Int.negSucc 125000000000000000000000000000000000000000000000002499999999999999999996000000000000000000000000000012499999999999999998709999999999999999998232000000000000000000499999987499999999999999999870000000000000000000005000000000000000000051)
                            have q53 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 299999999999999999999999999999999999999999880)
                              (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103999999999999999999999999999999999999999999999990000000000000000000000000000000000000000003) (Int.negSucc 0) q52
                            have q55 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 27)
                              (Int.ofNat 27000000000000000000000000000000000000000000000000270000000000000000002808000000000000000000000000000000000000000000000010000000000000000000000000000000000000000052)
                            have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q4 (Int.negSucc 26) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q57 := @Eq.refl ℤ (Int.negSucc 27000000000000000000000000000000000000000000000000270000000000000000002808000000000000000000000000000000000000000000000010000000000000000000000000000000000000000051)
                            have q58 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.negSucc 279999999999999999999999999999999999999999943)
                              (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103999999999999999999999999999999999999999999999990000000000000000000000000000000000000000003) (Int.negSucc 0) q57
                            have q60 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 31)
                              (Int.ofNat 31000000000000000000000000000000000000000000000000310000000000000000003224000000000000000000000000000000000000000000001089999999999999999999999999999999999999999704)
                            have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q4 (Int.negSucc 30) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q62 := @Eq.refl ℤ (Int.negSucc 31000000000000000000000000000000000000000000000000310000000000000000003224000000000000000000000000000000000000000000001089999999999999999999999999999999999999999703)
                            have q63 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.negSucc 1399999999999999999999999999999999999999999579)
                              (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103999999999999999999999999999999999999999999999990000000000000000000000000000000000000000003) (Int.negSucc 0) q62
                            have q67 := fun (q3 : Oom.Miss false q6 → False)
                              (q7 : Oom.Miss true q9 → Oom.Miss false q10 → Oom.Miss false q11 → Oom.Miss false q12 → Oom.Miss false q13 → Oom.Miss false q14 → Oom.Miss false q15 → Oom.Miss true q16 → Oom.Miss true q17 → False) =>
                              have q65 := (fun (q19 : Oom.Holds false q6) => have q24 := (Oom.fuse_pos _ _ _ _ _ _ q23 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q19 :);
                              have q29 := (Oom.fuse_pos _ _ _ _ _ _ q28 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q19 :); have q34 := (Oom.fuse_pos _ _ _ _ _ _ q33
                              (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q19 :); have q39 := (Oom.fuse_pos _ _ _ _ _ _ q38 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q19 :); have q44 := (Oom.fuse_pos _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                              (Int.negSucc 0) rfl) q19 :); have q49 := (Oom.fuse_pos _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q19 :);
                              have q54 := (Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q19 :); have q59 := (Oom.fuse_pos _ _ _ _ _ _ q58
                              (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q19 :); have q64 := (Oom.fuse_pos _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q19 :); (q7 q24 q29 q34 q39 q44 q49 q54 q59 q64 :) :); (Oom.pivot _ _ (fun (q18 : Oom.Miss false q6) => q3 q18) q65 :)
                            let q69 := Oom.dot (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU q5
                            have q74 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q76 := @Eq.refl ℤ (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                            have q77 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q76
                            have q79 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 27) (Int.ofNat 3780000000000000000000000000000000000000000000000279999999999999999999999999999999999999999944)
                            have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 q4 (Int.negSucc 26) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q81 := @Eq.refl ℤ (Int.negSucc 3780000000000000000000000000000000000000000000000279999999999999999999999999999999999999999943)
                            have q82 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.negSucc 279999999999999999999999999999999999999999943)
                              (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q81
                            have q84 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 31) (Int.ofNat 4340000000000000000000000000000000000000000000001399999999999999999999999999999999999999999580)
                            have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q4 (Int.negSucc 30) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q86 := @Eq.refl ℤ (Int.negSucc 4340000000000000000000000000000000000000000000001399999999999999999999999999999999999999999579)
                            have q87 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.negSucc 1399999999999999999999999999999999999999999579)
                              (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q86
                            have q91 := fun (q68 : Oom.Miss false q69 → False) (q70 : Oom.Miss true q9 → Oom.Miss false q6 → Oom.Miss true q16 → Oom.Miss true q17 → False) (q71 : Oom.Miss false q6) => have q89 := (fun
                              (q73 : Oom.Holds false q69) => have q78 := (Oom.fuse_pos _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q73 :);
                              have q83 := (Oom.fuse_pos _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q73 :); have q88 := (Oom.fuse_pos _ _ _ _ _ _ q87
                              (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q73 :); (q70 q78 q71 q83 q88 :) :);
                              (Oom.pivot _ _ (fun (q72 : Oom.Miss false q69) => q68 q72) q89 :)
                            let q93 := Oom.V c.S
                            let q94 := Oom.dot (Int.ofNat 1) q93 Oom.dotZ
                            let q95 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU q94
                            have q100 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 140) (Int.ofNat 1)
                            have q101 := Oom.fuse_left _ _ _ _ _ _ q100 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 q93 (Int.negSucc 139) (Int.ofNat 1) rfl
                            have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                              (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                            have q107 := fun (q92 : Oom.Miss false q95 → False) (q96 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 139) q93 q5)) → False) (q97 : Oom.Miss false q69) => have q105 := (fun
                              (q99 : Oom.Holds false q95) => have q104 := (Oom.fuse_pos _ _ _ _ _ _ q103 rfl rfl rfl false _ q97 q99 :); (q96 q104 :) :); (Oom.pivot _ _ (fun (q98 : Oom.Miss false q95) => q92 q98) q105 :)
                            let q109 := Oom.V (shield 1000000000000000000 * c.dS)
                            have q111 := fun (q108 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q93 (Oom.dot (Int.negSucc 0) q109 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
                              (@Oom.Order.step _ _ q109 q93 _ _ rfl) q108)
                            have q112 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                            have q113 := Oom.fuse_left _ _ _ _ _ _ q112 q109 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q93 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q115 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q116 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q115
                            have q117 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                            have q118 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                            have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q115
                            let q122 := Oom.V (shield 1000000000000000000 * c.R)
                            have q124 := fun (q121 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q122 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q122 _ _ _ rfl) q121)
                            let q126 := Oom.V (shield 1000000000000000000 * c.R0)
                            have q128 := fun (q125 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q126 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q126 _ _ _ rfl) q125)
                            have q129 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                            have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            let q133 := Oom.V (shield 1000000000000000000 * c.M)
                            have q135 := fun (q132 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q133 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q133 _ _ _ rfl) q132)
                            have q136 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                            have q140 := fun (q138 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                              (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q138)
                            have q141 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                            have q142 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q141)
                            have q143 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                            have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q142
                            have q146 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                            have q149 := Oom.fuse_neg _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q145
                            have q150 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q140 q149)
                            have q151 := Oom.fuse_pos _ _ _ _ _ _ q137 rfl rfl rfl true _ Oom.miss_zero q150
                            have q152 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                            have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 q133 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q154 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                            have q155 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q154
                            have q156 := Oom.fuse_neg _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q151
                            have q157 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q133 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q156
                            have q158 := Oom.fuse_cancel _ _ _ _ _ _ q129 q133 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            have q160 := Oom.fuse_pos _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q157)
                            have q161 := Oom.fuse_left _ _ _ _ _ _ q112 q133 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q162 := Oom.fuse_cancel _ _ _ _ _ _ q161 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q154
                            have q164 := Oom.fuse_neg _ _ _ _ _ _ q163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q160
                            have q165 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q135 q164)
                            have q166 := Oom.fuse_pos _ _ _ _ _ _ q131 rfl rfl rfl true _ Oom.miss_zero q165
                            have q167 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                            have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q126 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q169 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                            have q170 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q169
                            have q171 := Oom.fuse_neg _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q166
                            have q172 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q126 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q171
                            have q173 := Oom.fuse_cancel _ _ _ _ _ _ q129 q126 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            have q175 := Oom.fuse_pos _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q172)
                            have q176 := Oom.fuse_left _ _ _ _ _ _ q112 q126 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q169
                            have q179 := Oom.fuse_neg _ _ _ _ _ _ q178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q175
                            have q180 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q128 q179)
                            have q181 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            have q183 := Oom.fuse_pos _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q180
                            have q184 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                            have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q122 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q186 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q187 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q186
                            have q188 := Oom.fuse_neg _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q183
                            have q189 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q122 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q188
                            have q190 := Oom.fuse_cancel _ _ _ _ _ _ q129 q122 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                              (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            have q192 := Oom.fuse_pos _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q189)
                            have q193 := Oom.fuse_left _ _ _ _ _ _ q112 q122 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q186
                            have q196 := Oom.fuse_neg _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q192
                            have q197 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q124 q196)
                            have q198 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                              (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            have q200 := Oom.fuse_pos _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q197
                            have q201 := Oom.fuse_neg _ _ _ _ _ _ q120 rfl rfl rfl false false q200
                            have q202 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q109 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q201
                            have q203 := Oom.fuse_cancel _ _ _ _ _ _ q129 q109 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            have q205 := Oom.fuse_pos _ _ _ _ _ _ q204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q202)
                            have q206 := Oom.fuse_neg _ _ _ _ _ _ q116 rfl rfl rfl false false q205
                            let q208 := Oom.L (2 ^ c.S)
                            let q209 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q208 (Oom.dot (Int.negSucc 0) q93 Oom.dotZ))
                            have q214 := Oom.fuse_right _ _ _ _ _ _ q101 q93 (Int.negSucc 0) (Int.negSucc 139) rfl
                            have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 q208 (Int.negSucc 139) (Int.ofNat 1) rfl
                            have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q220 := fun (q207 : Oom.Miss false q209 → False) (q210 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 139) q208 q5)) → False) (q211 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                              (Oom.dot (Int.negSucc 139) q93 q5))) => have q218 := (fun (q213 : Oom.Holds false q209) => have q217 := (Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) false _ q211 q213 :); (q210 q217 :) :); (Oom.pivot _ _ (fun (q212 : Oom.Miss false q209) => q207 q212) q218 :)
                            have q221 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                            let q223 := Oom.L c.s
                            let q224 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q223 (Oom.dot (Int.negSucc 0) q208 Oom.dotZ))
                            have q229 := Oom.fuse_right _ _ _ _ _ _ q101 q208 (Int.negSucc 0) (Int.negSucc 139) rfl
                            have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q223 (Int.negSucc 139) (Int.ofNat 1) rfl
                            have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q235 := fun (q222 : Oom.Miss false q224 → False) (q225 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 139) q223 q5)) → False) (q226 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                              (Oom.dot (Int.negSucc 139) q208 q5))) => have q233 := (fun (q228 : Oom.Holds false q224) => have q232 := (Oom.fuse_pos _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) false _ q226 q228 :); (q225 q232 :) :); (Oom.pivot _ _ (fun (q227 : Oom.Miss false q224) => q222 q227) q233 :)
                            have q238 := fun (q236 : Oom.Miss false q224) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q208 q223 _ _ rfl) q236)
                            let q240 := Oom.L (c.s ^ shield 140)
                            let q241 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q240 (Oom.dot (Int.negSucc 139) q223 Oom.dotZ))
                            have q246 := Oom.fuse_left _ _ _ _ _ _ q129 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q247 := Oom.fuse_right _ _ _ _ _ _ q246 q223 (Int.negSucc 139) (Int.negSucc 139) rfl
                            have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 q240 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q253 := fun (q239 : Oom.Miss false q241 → False) (q242 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q240 q5)) → False) (q243 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                              (Oom.dot (Int.negSucc 139) q223 q5))) => have q251 := (fun (q245 : Oom.Holds false q241) => have q250 := (Oom.fuse_pos _ _ _ _ _ _ q249 rfl rfl rfl false _ q243 q245 :); (q242 q250 :) :);
                              (Oom.pivot _ _ (fun (q244 : Oom.Miss false q241) => q239 q244) q251 :)
                            have q254 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 140 :)) _ (shield_eq 140) (@Eq.refl Bool true)
                            let q256 := Oom.L l.G
                            let q257 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q256 (Oom.dot (Int.negSucc 0) q240 Oom.dotZ))
                            have q262 := Oom.fuse_right _ _ _ _ _ _ q246 q240 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q263 := Oom.fuse_cancel _ _ _ _ _ _ q262 q256 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q268 := fun (q255 : Oom.Miss false q257 → False) (q258 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q256 q5)) → False) (q259 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                              (Oom.dot (Int.negSucc 0) q240 q5))) => have q266 := (fun (q261 : Oom.Holds false q257) => have q265 := (Oom.fuse_pos _ _ _ _ _ _ q264 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) false _ q259 q261 :); (q258 q265 :) :); (Oom.pivot _ _ (fun (q260 : Oom.Miss false q257) => q255 q260) q266 :)
                            have q271 := fun (q269 : Oom.Miss false q257) => Oom.Laws.L_leRow _ _ (@Level.G_low c l) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q240 q256 _ _ rfl) q269)
                            have q272 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Level.G_pow c l))
                            have q273 := Oom.fuse_right _ _ _ _ _ _ q112 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                            let q274 := Oom.L (2 ^ l.GBits)
                            have q275 := Oom.fuse_left _ _ _ _ _ _ q273 q274 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q276 := Oom.fuse_cancel _ _ _ _ _ _ q275 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q278 := Oom.fuse_cancel _ _ _ _ _ _ q129 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q279 := Oom.fuse_cancel _ _ _ _ _ _ q278 q274 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q281 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ l.GBits :))
                            have q282 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q274 q5)) q281
                            have q283 := Oom.fuse_pos _ _ _ _ _ _ q280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q282
                            have q284 := Oom.fuse_neg _ _ _ _ _ _ q277 rfl rfl rfl false false q283
                            have q285 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q256 (Oom.dot (Int.ofNat 1) q274 Oom.dotZ)))) _ q272 q284
                            have q286 := Oom.combine _ _ _ q253 q254 (Oom.combine _ _ _ q268 q271 q285)
                            have q287 := Oom.combine _ _ _ q220 q221 (Oom.combine _ _ _ q235 q238 q286)
                            have q288 := Oom.combine _ _ _ q107 (Oom.FM.Forward.lift1 _ _ q111 q206) q287
                            let q290 := Oom.V (2 ^ c.dS)
                            let q291 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 139) q290 q5)
                            let q293 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999998) Oom.dotU (Oom.dot (Int.ofNat 128) q290 q8)
                            let q294 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.ofNat 5) q290 q8)
                            let q295 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.ofNat 109) q290 q8)
                            have q302 := Oom.fuse_nil (Int.ofNat 140) (Int.ofNat 128) (Int.ofNat 12)
                            have q303 := Oom.fuse_both _ _ _ _ _ _ q302 q4 (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q290 (Int.ofNat 128) (Int.negSucc 139) rfl
                            have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999998) (Int.ofNat 0) (Int.negSucc 116666666666666666666666666666666666666666654) rfl
                            have q308 := Oom.fuse_nil (Int.ofNat 140) (Int.ofNat 5) (Int.ofNat 5)
                            have q309 := Oom.fuse_both _ _ _ _ _ _ q308 q4 (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 26) rfl
                            have q310 := Oom.fuse_cancel _ _ _ _ _ _ q309 q290 (Int.ofNat 5) (Int.negSucc 139) rfl
                            have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 279999999999999999999999999999999999999999943) rfl
                            have q313 := Oom.fuse_nil (Int.ofNat 140) (Int.ofNat 109) (Int.ofNat 1)
                            have q314 := Oom.fuse_both _ _ _ _ _ _ q313 q4 (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 30) rfl
                            have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 q290 (Int.ofNat 109) (Int.negSucc 139) rfl
                            have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.negSucc 1399999999999999999999999999999999999999999579) rfl
                            have q320 := fun (q289 : Oom.Miss false q291 → False) (q292 : Oom.Miss true q9 → Oom.Miss true q293 → Oom.Miss false q6 → Oom.Miss true q294 → Oom.Miss true q295 → False) (q296 : Oom.Miss true q9)
                              (q297 : Oom.Miss false q6) (q298 : Oom.Miss true q16) (q299 : Oom.Miss true q17) => have q306 := (Oom.weaken true true (Int.negSucc 116666666666666666666666666666666666666666654) (Int.ofNat 0) q8 rfl q296 :);
                              have q318 := (fun (q301 : Oom.Holds false q291) => have q307 := (Oom.fuse_pos _ _ _ _ _ _ q305 rfl rfl rfl true _ q306 q301 :); have q312 := (Oom.fuse_pos _ _ _ _ _ _ q311 rfl rfl rfl true _ q298 q301 :);
                              have q317 := (Oom.fuse_pos _ _ _ _ _ _ q316 rfl rfl rfl true _ q299 q301 :); (q292 q296 q307 q297 q312 q317 :) :); (Oom.pivot _ _ (fun (q300 : Oom.Miss false q291) => q289 q300) q318 :)
                            let q322 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q93 (Oom.dot (Int.negSucc 0) q290 Oom.dotZ))
                            have q327 := Oom.fuse_right _ _ _ _ _ _ q101 q290 (Int.negSucc 0) (Int.negSucc 139) rfl
                            have q328 := Oom.fuse_cancel _ _ _ _ _ _ q327 q93 (Int.negSucc 139) (Int.ofNat 1) rfl
                            have q329 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q333 := fun (q321 : Oom.Miss false q322 → False) (q323 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 139) q93 q5)) → False) (q324 : Oom.Miss false q291) => have q331 := (fun
                              (q326 : Oom.Holds false q322) => have q330 := (Oom.fuse_pos _ _ _ _ _ _ q329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q324 q326 :); (q323 q330 :) :);
                              (Oom.pivot _ _ (fun (q325 : Oom.Miss false q322) => q321 q325) q331 :)
                            have q336 := fun (q334 : Oom.Miss false q322) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.S_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q290 q93 _ _ rfl) q334)
                            let q338 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q93 (Oom.dot (Int.ofNat 1) q290 Oom.dotZ))
                            let q340 := Oom.dot (Int.ofNat 128) q93 q8
                            let q341 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999998) Oom.dotU q340
                            let q342 := Oom.dot (Int.ofNat 5) q93 q8
                            let q343 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU q342
                            let q344 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.ofNat 109) q93 q8)
                            have q352 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 1)
                            have q353 := Oom.fuse_left _ _ _ _ _ _ q352 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q354 := Oom.fuse_right _ _ _ _ _ _ q353 q290 (Int.ofNat 1) (Int.ofNat 128) rfl
                            have q355 := Oom.fuse_cancel _ _ _ _ _ _ q354 q93 (Int.ofNat 128) (Int.negSucc 0) rfl
                            have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999998) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999998) rfl
                            have q358 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 1)
                            have q359 := Oom.fuse_left _ _ _ _ _ _ q358 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q360 := Oom.fuse_right _ _ _ _ _ _ q359 q290 (Int.ofNat 1) (Int.ofNat 5) rfl
                            have q361 := Oom.fuse_cancel _ _ _ _ _ _ q360 q93 (Int.ofNat 5) (Int.negSucc 0) rfl
                            have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999997) rfl
                            have q364 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 109) (Int.ofNat 1)
                            have q365 := Oom.fuse_left _ _ _ _ _ _ q364 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q366 := Oom.fuse_right _ _ _ _ _ _ q365 q290 (Int.ofNat 1) (Int.ofNat 109) rfl
                            have q367 := Oom.fuse_cancel _ _ _ _ _ _ q366 q93 (Int.ofNat 109) (Int.negSucc 0) rfl
                            have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) rfl
                            have q372 := fun (q337 : Oom.Miss false q338 → False) (q339 : Oom.Miss true q9 → Oom.Miss true q341 → Oom.Miss false q6 → Oom.Miss true q343 → Oom.Miss true q344 → False) (q345 : Oom.Miss true q9)
                              (q346 : Oom.Miss true q293) (q347 : Oom.Miss false q6) (q348 : Oom.Miss true q294) (q349 : Oom.Miss true q295) => have q370 := (fun (q351 : Oom.Holds false q338) =>
                              have q357 := (Oom.fuse_pos _ _ _ _ _ _ q356 rfl rfl rfl true _ q346 q351 :); have q363 := (Oom.fuse_pos _ _ _ _ _ _ q362 rfl rfl rfl true _ q348 q351 :);
                              have q369 := (Oom.fuse_pos _ _ _ _ _ _ q368 rfl rfl rfl true _ q349 q351 :); (q339 q345 q357 q347 q363 q369 :) :); (Oom.pivot _ _ (fun (q350 : Oom.Miss false q338) => q337 q350) q370 :)
                            let q375 := Oom.dot (Int.negSucc 103) q93 Oom.dotZ
                            let q376 := Oom.dot (Int.negSucc 0) Oom.dotU q375
                            let q377 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 3) q93 Oom.dotZ)
                            have q385 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                            have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q93 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q387 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q388 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q387
                            have q390 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                            have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 q93 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q392 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q393 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q392
                            have q395 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                            have q396 := Oom.fuse_cancel _ _ _ _ _ _ q395 q93 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q397 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q398 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q397
                            have q400 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                            have q401 := Oom.fuse_cancel _ _ _ _ _ _ q400 q93 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q402 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q403 := Oom.fuse_both _ _ _ _ _ _ q401 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q402
                            have q405 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000005000000000000000000000)
                              (Int.ofNat 500000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                            have q406 := Oom.fuse_cancel _ _ _ _ _ _ q405 q93 (Int.negSucc 500000000000000000000000000000000000000000000000004999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q407 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q408 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q407
                            have q410 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000000000000000000000000000000000002500000000000000000026)
                              (Int.ofNat 250000000000000000000000000000000000000000000000002500000000000000000025999999999999999999999999999999999999999999999997500000000000000000000000000000000000000001)
                            have q411 := Oom.fuse_cancel _ _ _ _ _ _ q410 q93 (Int.negSucc 250000000000000000000000000000000000000000000000002500000000000000000025) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q412 := @Eq.refl ℤ (Int.negSucc 250000000000000000000000000000000000000000000000002500000000000000000025999999999999999999999999999999999999999999999997500000000000000000000000000000000000000000)
                            have q413 := Oom.fuse_both _ _ _ _ _ _ q411 Oom.dotU (Int.ofNat 2499999999999999999999999999999999999999999)
                              (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q412
                            have q415 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000104) (Int.ofNat 1)
                            have q416 := Oom.fuse_left _ _ _ _ _ _ q415 q4 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                            have q417 := Oom.fuse_cancel _ _ _ _ _ _ q416 q93 (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 9999999999999999999999999999999999999999996)
                              (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                              (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103999999999999999999999999999999999999999999999990000000000000000000000000000000000000000003) q22
                            have q423 := fun (q373 : Oom.Miss false q95 → False) (q374 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                              (Int.negSucc 9999999999999999999999) q93 Oom.dotZ)) → Oom.Miss false q376 → Oom.Miss false q377 → Oom.Miss true q9 → Oom.Miss true q341 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                              (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q93 Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                              (Int.negSucc 500000000000000000000000000000000000000000000000004999999999999999999999) q93 Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.ofNat 2499999999999999999999999999999999999999999) Oom.dotU (Oom.dot
                              (Int.negSucc 250000000000000000000000000000000000000000000000002500000000000000000025) q93 Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot
                              (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103) q93 q5)) → Oom.Miss true q343 → Oom.Miss true q344 → False) (q378 : Oom.Miss true q9) (q379 : Oom.Miss true q341)
                              (q380 : Oom.Miss false q6) (q381 : Oom.Miss true q343) (q382 : Oom.Miss true q344) => have q421 := (fun (q384 : Oom.Holds false q95) => have q389 := (Oom.fuse_pos _ _ _ _ _ _ q388 (@Eq.refl Bool true)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q384 :); have q394 := (Oom.fuse_pos _ _ _ _ _ _ q393 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q384 :); have q399 := (Oom.fuse_pos _ _ _ _ _ _ q398 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _
                              (Oom.miss_neg false (Int.negSucc 0) rfl) q384 :); have q404 := (Oom.fuse_pos _ _ _ _ _ _ q403 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                              (Int.negSucc 0) rfl) q384 :); have q409 := (Oom.fuse_pos _ _ _ _ _ _ q408 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q384 :);
                              have q414 := (Oom.fuse_pos _ _ _ _ _ _ q413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q384 :);
                              have q419 := (Oom.fuse_pos _ _ _ _ _ _ q418 rfl rfl rfl false _ q380 q384 :); (q374 q389 q394 q399 q378 q379 q404 q409 q414 q419 q381 q382 :) :);
                              (Oom.pivot _ _ (fun (q383 : Oom.Miss false q95) => q373 q383) q421 :)
                            let q425 := Oom.V c.dp
                            let q426 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q425 (Oom.dot (Int.negSucc 999999999999999999) q93 Oom.dotZ))
                            let q428 := Oom.dot (Int.negSucc 9999) q425 Oom.dotZ
                            let q429 := Oom.dot (Int.negSucc 0) Oom.dotU q428
                            let q430 := Oom.dot (Int.negSucc 103) q93 q5
                            have q444 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                            have q445 := Oom.fuse_right _ _ _ _ _ _ q444 q93 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                            have q446 := Oom.fuse_cancel _ _ _ _ _ _ q445 q425 (Int.negSucc 9999) (Int.ofNat 1) rfl
                            have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q449 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                            have q450 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995)
                            have q451 := Oom.fuse_both _ _ _ _ _ _ q449 q93 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q450
                            have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q425 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q455 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000005000) (Int.ofNat 1)
                            have q456 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000004999999999999999999999)
                            have q457 := Oom.fuse_right _ _ _ _ _ _ q455 q93 (Int.negSucc 999999999999999999) (Int.negSucc 500000000000000000000000000000000000000000000000004999999999999999999999) q456
                            have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 q425 (Int.negSucc 500000000000000000000000000000000000000000000000004999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q461 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000000000000000000000000000000000002500) (Int.ofNat 1)
                            have q462 := @Eq.refl ℤ (Int.negSucc 250000000000000000000000000000000000000000000000002500000000000000000025)
                            have q463 := Oom.fuse_both _ _ _ _ _ _ q461 q93 (Int.negSucc 25) (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000000000000000000000000000000000002500000000000000000025) q462
                            have q464 := Oom.fuse_cancel _ _ _ _ _ _ q463 q425 (Int.negSucc 250000000000000000000000000000000000000000000000002499) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q465 := @Eq.refl ℤ (Int.ofNat 2499999999999999999999999999999999999999999)
                            have q466 := Oom.fuse_both _ _ _ _ _ _ q464 Oom.dotU (Int.ofNat 2499999999999999999999999999999999999999999) (Int.ofNat 0) (Int.ofNat 2499999999999999999999999999999999999999999) q465
                            have q468 := Oom.fuse_left _ _ _ _ _ _ q449 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q469 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103)
                            have q470 := Oom.fuse_both _ _ _ _ _ _ q468 q93 (Int.negSucc 103) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103) q469
                            have q471 := Oom.fuse_cancel _ _ _ _ _ _ q470 q425 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q472 := @Eq.refl ℤ (Int.ofNat 9999999999999999999999999999999999999999996)
                            have q473 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.ofNat 9999999999999999999999999999999999999999996) q472
                            have q478 := fun (q424 : Oom.Miss false q426 → False) (q427 : Oom.Miss false q429 → Oom.Miss false q376 → Oom.Miss false q377 → Oom.Miss true q9 → Oom.Miss true q341 → Oom.Miss false (Oom.dot
                              (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q425 (Oom.dot (Int.ofNat 4) q93 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                              (Int.negSucc 500000000000000000000000000000000000000000000000004999) q425 Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.ofNat 2499999999999999999999999999999999999999999) Oom.dotU (Oom.dot
                              (Int.negSucc 250000000000000000000000000000000000000000000000002499) q425 (Oom.dot (Int.negSucc 25) q93 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU
                              (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q425 q430)) → Oom.Miss true q343 → Oom.Miss true q344 → False) (q431 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                              (Int.negSucc 9999999999999999999999) q93 Oom.dotZ))) (q432 : Oom.Miss false q376) (q433 : Oom.Miss false q377) (q434 : Oom.Miss true q9) (q435 : Oom.Miss true q341) (q436 : Oom.Miss false (Oom.dot
                              (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q93 Oom.dotZ))) (q437 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                              (Int.negSucc 500000000000000000000000000000000000000000000000004999999999999999999999) q93 Oom.dotZ))) (q438 : Oom.Miss false (Oom.dot (Int.ofNat 2499999999999999999999999999999999999999999) Oom.dotU (Oom.dot
                              (Int.negSucc 250000000000000000000000000000000000000000000000002500000000000000000025) q93 Oom.dotZ))) (q439 : Oom.Miss false (Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot
                              (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103) q93 q5))) (q440 : Oom.Miss true q343) (q441 : Oom.Miss true q344) => have q476 := (fun (q443 : Oom.Holds false q426) =>
                              have q448 := (Oom.fuse_pos _ _ _ _ _ _ q447 rfl rfl rfl false _ q431 q443 :); have q454 := (Oom.fuse_pos _ _ _ _ _ _ q453 rfl rfl rfl false _ q436 q443 :);
                              have q460 := (Oom.fuse_pos _ _ _ _ _ _ q459 rfl rfl rfl false _ q437 q443 :); have q467 := (Oom.fuse_pos _ _ _ _ _ _ q466 rfl rfl rfl false _ q438 q443 :);
                              have q474 := (Oom.fuse_pos _ _ _ _ _ _ q473 rfl rfl rfl false _ q439 q443 :); (q427 q448 q432 q433 q434 q435 q454 q460 q467 q474 q440 q441 :) :);
                              (Oom.pivot _ _ (fun (q442 : Oom.Miss false q426) => q424 q442) q476 :)
                            have q481 := fun (q479 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q425 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                              (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q425 _ _ rfl) q479)
                            have q482 := Oom.fuse_right _ _ _ _ _ _ q112 q93 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                            have q483 := Oom.fuse_left _ _ _ _ _ _ q482 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q484 := Oom.fuse_cancel _ _ _ _ _ _ q483 q425 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q485 := Oom.fuse_both _ _ _ _ _ _ q484 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q486 := Oom.fuse_cancel _ _ _ _ _ _ q129 q93 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                            have q487 := Oom.fuse_cancel _ _ _ _ _ _ q486 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q489 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q93 Oom.dotZ)))
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                            have q490 := Oom.fuse_pos _ _ _ _ _ _ q488 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q489
                            have q491 := Oom.fuse_neg _ _ _ _ _ _ q485 rfl rfl rfl false false q490
                            let q493 := Oom.V c.dT
                            let q494 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q493 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q425 Oom.dotZ))
                            let q496 := Oom.dot (Int.negSucc 9999) q425 (Oom.dot (Int.ofNat 4) q93 Oom.dotZ)
                            let q497 := Oom.dot (Int.negSucc 9999) q425 q430
                            have q511 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                            have q512 := Oom.fuse_left _ _ _ _ _ _ q511 q93 (Int.ofNat 4) (Int.ofNat 4) rfl
                            have q513 := Oom.fuse_both _ _ _ _ _ _ q512 q425 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                            have q514 := Oom.fuse_cancel _ _ _ _ _ _ q513 q493 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q517 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000) (Int.ofNat 1)
                            have q518 := Oom.fuse_both _ _ _ _ _ _ q517 q425 (Int.negSucc 4999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 500000000000000000000000000000000000000000000000004999) rfl
                            have q519 := Oom.fuse_cancel _ _ _ _ _ _ q518 q493 (Int.negSucc 499999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q522 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000) (Int.ofNat 1)
                            have q523 := Oom.fuse_left _ _ _ _ _ _ q522 q93 (Int.negSucc 25) (Int.negSucc 25) rfl
                            have q524 := Oom.fuse_both _ _ _ _ _ _ q523 q425 (Int.negSucc 2499) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 250000000000000000000000000000000000000000000000002499) rfl
                            have q525 := Oom.fuse_cancel _ _ _ _ _ _ q524 q493 (Int.negSucc 249999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q526 := Oom.fuse_both _ _ _ _ _ _ q525 Oom.dotU (Int.ofNat 2499999999999999999999999999999999999999999) (Int.ofNat 0) (Int.ofNat 2499999999999999999999999999999999999999999) rfl
                            have q528 := Oom.fuse_left _ _ _ _ _ _ q511 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q529 := Oom.fuse_left _ _ _ _ _ _ q528 q93 (Int.negSucc 103) (Int.negSucc 103) rfl
                            have q530 := Oom.fuse_both _ _ _ _ _ _ q529 q425 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                            have q531 := Oom.fuse_cancel _ _ _ _ _ _ q530 q493 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q532 := Oom.fuse_both _ _ _ _ _ _ q531 Oom.dotU (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.ofNat 9999999999999999999999999999999999999999996) rfl
                            have q537 := fun (q492 : Oom.Miss false q494 → False) (q495 : Oom.Miss false q429 → Oom.Miss false q376 → Oom.Miss false q377 → Oom.Miss true q9 → Oom.Miss true q341 → Oom.Miss false (Oom.dot
                              (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999) q493 q496)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 499999999999999999) q493 (Oom.dot
                              (Int.negSucc 4999) q425 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 2499999999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.negSucc 249999999999999999) q493 (Oom.dot (Int.negSucc 2499) q425
                              (Oom.dot (Int.negSucc 25) q93 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot
                              (Int.negSucc 999999999999999999) q493 q497)) → Oom.Miss true q343 → Oom.Miss true q344 → False) (q498 : Oom.Miss false q429) (q499 : Oom.Miss false q376) (q500 : Oom.Miss false q377) (q501 : Oom.Miss true q9)
                              (q502 : Oom.Miss true q341) (q503 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q425 (Oom.dot (Int.ofNat 4) q93 Oom.dotZ))))
                              (q504 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 500000000000000000000000000000000000000000000000004999) q425 Oom.dotZ))) (q505 : Oom.Miss false (Oom.dot
                              (Int.ofNat 2499999999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.negSucc 250000000000000000000000000000000000000000000000002499) q425 (Oom.dot (Int.negSucc 25) q93 Oom.dotZ))))
                              (q506 : Oom.Miss false (Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q425 q430)))
                              (q507 : Oom.Miss true q343) (q508 : Oom.Miss true q344) => have q535 := (fun (q510 : Oom.Holds false q494) => have q516 := (Oom.fuse_pos _ _ _ _ _ _ q515 rfl rfl rfl false _ q503 q510 :);
                              have q521 := (Oom.fuse_pos _ _ _ _ _ _ q520 rfl rfl rfl false _ q504 q510 :); have q527 := (Oom.fuse_pos _ _ _ _ _ _ q526 rfl rfl rfl false _ q505 q510 :);
                              have q533 := (Oom.fuse_pos _ _ _ _ _ _ q532 rfl rfl rfl false _ q506 q510 :); (q495 q498 q499 q500 q501 q502 q516 q521 q527 q533 q507 q508 :) :);
                              (Oom.pivot _ _ (fun (q509 : Oom.Miss false q494) => q492 q509) q535 :)
                            let q539 := Oom.V (shield 1000000000000000000 * c.dJ)
                            have q541 := fun (q538 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q493 (Oom.dot (Int.negSucc 0) q539 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
                              (@Oom.Order.step _ _ q539 q493 _ _ rfl) q538)
                            have q542 := Oom.fuse_right _ _ _ _ _ _ q112 q425 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                            have q543 := Oom.fuse_left _ _ _ _ _ _ q542 q539 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q544 := Oom.fuse_cancel _ _ _ _ _ _ q543 q493 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q545 := Oom.fuse_both _ _ _ _ _ _ q544 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q546 := Oom.fuse_right _ _ _ _ _ _ q117 q425 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                            have q547 := Oom.fuse_left _ _ _ _ _ _ q546 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                            have q548 := Oom.fuse_cancel _ _ _ _ _ _ q547 q539 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q552 := fun (q550 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                              (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q550)
                            have q553 := Oom.fuse_right _ _ _ _ _ _ q112 q425 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                            have q554 := Oom.fuse_left _ _ _ _ _ _ q553 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q555 := Oom.fuse_cancel _ _ _ _ _ _ q554 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q556 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q557 := Oom.fuse_cancel _ _ _ _ _ _ q129 q425 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                            have q558 := Oom.fuse_cancel _ _ _ _ _ _ q557 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q559 := Oom.fuse_both _ _ _ _ _ _ q558 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q560 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q425 Oom.dotZ)))
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                            have q561 := Oom.fuse_pos _ _ _ _ _ _ q559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q560
                            have q562 := Oom.fuse_neg _ _ _ _ _ _ q556 rfl rfl rfl false false q561
                            have q563 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q552 q562)
                            have q564 := Oom.fuse_cancel _ _ _ _ _ _ q557 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q566 := Oom.fuse_pos _ _ _ _ _ _ q565 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q563
                            have q567 := Oom.fuse_neg _ _ _ _ _ _ q549 rfl rfl rfl false false q566
                            have q568 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q539 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q567
                            have q569 := Oom.fuse_cancel _ _ _ _ _ _ q129 q425 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                            have q570 := Oom.fuse_cancel _ _ _ _ _ _ q569 q539 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q571 := Oom.fuse_both _ _ _ _ _ _ q570 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q572 := Oom.fuse_pos _ _ _ _ _ _ q571 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q568)
                            have q573 := Oom.fuse_neg _ _ _ _ _ _ q545 rfl rfl rfl false false q572
                            let q575 := Oom.V c.h
                            let q576 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q575 (Oom.dot (Int.negSucc 999999999999999999) q493 Oom.dotZ))
                            let q578 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q575 q496)
                            let q579 := Oom.dot (Int.negSucc 0) q575 q428
                            let q580 := Oom.dot (Int.negSucc 1) Oom.dotU q579
                            have q594 := Oom.fuse_left _ _ _ _ _ _ q129 q93 (Int.ofNat 4) (Int.ofNat 4) rfl
                            have q595 := Oom.fuse_left _ _ _ _ _ _ q594 q425 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                            have q596 := Oom.fuse_right _ _ _ _ _ _ q595 q493 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                            have q597 := Oom.fuse_cancel _ _ _ _ _ _ q596 q575 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q598 := Oom.fuse_both _ _ _ _ _ _ q597 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q600 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                            have q601 := Oom.fuse_left _ _ _ _ _ _ q600 q425 (Int.negSucc 9999) (Int.negSucc 4999) rfl
                            have q602 := Oom.fuse_right _ _ _ _ _ _ q601 q493 (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999) rfl
                            have q603 := Oom.fuse_cancel _ _ _ _ _ _ q602 q575 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q604 := Oom.fuse_both _ _ _ _ _ _ q603 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q606 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                            have q607 := Oom.fuse_left _ _ _ _ _ _ q606 q93 (Int.negSucc 103) (Int.negSucc 25) rfl
                            have q608 := Oom.fuse_left _ _ _ _ _ _ q607 q425 (Int.negSucc 9999) (Int.negSucc 2499) rfl
                            have q609 := Oom.fuse_right _ _ _ _ _ _ q608 q493 (Int.negSucc 999999999999999999) (Int.negSucc 249999999999999999) rfl
                            have q610 := Oom.fuse_cancel _ _ _ _ _ _ q609 q575 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q611 := Oom.fuse_both _ _ _ _ _ _ q610 Oom.dotU (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.ofNat 2499999999999999999999999999999999999999999) rfl
                            have q613 := Oom.fuse_left _ _ _ _ _ _ q246 q93 (Int.negSucc 103) (Int.negSucc 103) rfl
                            have q614 := Oom.fuse_left _ _ _ _ _ _ q613 q425 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                            have q615 := Oom.fuse_right _ _ _ _ _ _ q614 q493 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                            have q616 := Oom.fuse_cancel _ _ _ _ _ _ q615 q575 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q617 := Oom.fuse_both _ _ _ _ _ _ q616 Oom.dotU (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.ofNat 9999999999999999999999999999999999999999996) rfl
                            have q622 := fun (q574 : Oom.Miss false q576 → False)
                              (q577 : Oom.Miss false q429 → Oom.Miss false q376 → Oom.Miss false q377 → Oom.Miss true q9 → Oom.Miss true q341 → Oom.Miss false q578 → Oom.Miss false q580 → Oom.Miss false (Oom.dot
                              (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q575 (Oom.dot (Int.negSucc 9999) q425 q375))) → Oom.Miss false (Oom.dot
                              (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q575 q497)) → Oom.Miss true q343 → Oom.Miss true q344 → False) (q581 : Oom.Miss false q429) (q582 : Oom.Miss false q376)
                              (q583 : Oom.Miss false q377) (q584 : Oom.Miss true q9) (q585 : Oom.Miss true q341) (q586 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999) q493 q496)))
                              (q587 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 499999999999999999) q493 (Oom.dot (Int.negSucc 4999) q425 Oom.dotZ)))) (q588 : Oom.Miss false (Oom.dot
                              (Int.ofNat 2499999999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.negSucc 249999999999999999) q493 (Oom.dot (Int.negSucc 2499) q425 (Oom.dot (Int.negSucc 25) q93 Oom.dotZ)))))
                              (q589 : Oom.Miss false (Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999) q493 q497))) (q590 : Oom.Miss true q343) (q591 : Oom.Miss true q344) =>
                              have q620 := (fun (q593 : Oom.Holds false q576) => have q599 := (Oom.fuse_pos _ _ _ _ _ _ q598 rfl rfl rfl false _ q586 q593 :); have q605 := (Oom.fuse_pos _ _ _ _ _ _ q604 rfl rfl rfl false _ q587 q593 :);
                              have q612 := (Oom.fuse_pos _ _ _ _ _ _ q611 rfl rfl rfl false _ q588 q593 :); have q618 := (Oom.fuse_pos _ _ _ _ _ _ q617 rfl rfl rfl false _ q589 q593 :);
                              (q577 q581 q582 q583 q584 q585 q599 q605 q612 q618 q590 q591 :) :); (Oom.pivot _ _ (fun (q592 : Oom.Miss false q576) => q574 q592) q620 :)
                            have q625 := fun (q623 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q575 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                              (Scale.h_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q575 _ _ rfl) q623)
                            have q626 := Oom.fuse_right _ _ _ _ _ _ q112 q493 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                            have q627 := Oom.fuse_left _ _ _ _ _ _ q626 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q628 := Oom.fuse_cancel _ _ _ _ _ _ q627 q575 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q630 := Oom.fuse_cancel _ _ _ _ _ _ q129 q493 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                            have q631 := Oom.fuse_cancel _ _ _ _ _ _ q630 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q632 := Oom.fuse_both _ _ _ _ _ _ q631 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q633 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot (Int.negSucc 999999999999999999) q493 Oom.dotZ)))
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                            have q634 := Oom.fuse_pos _ _ _ _ _ _ q632 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q633
                            have q635 := Oom.fuse_neg _ _ _ _ _ _ q629 rfl rfl rfl false false q634
                            let q637 := Oom.L l.d
                            let q638 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q637 q428)
                            let q640 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q637 Oom.dotZ)
                            let q641 := Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q637 (Oom.dot (Int.negSucc 0) q575 q375))
                            let q642 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q637 (Oom.dot (Int.ofNat 10000) q425 q375))
                            let q643 := Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q637 (Oom.dot (Int.negSucc 0) q575 q430))
                            have q657 := Oom.fuse_right _ _ _ _ _ _ q129 q425 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                            have q658 := Oom.fuse_cancel _ _ _ _ _ _ q657 q637 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q661 := Oom.fuse_left _ _ _ _ _ _ q129 q93 (Int.negSucc 103) (Int.negSucc 103) rfl
                            have q662 := Oom.fuse_right _ _ _ _ _ _ q661 q425 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                            have q663 := Oom.fuse_left _ _ _ _ _ _ q662 q575 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 q637 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.ofNat 9999999999999999999999999999999999999999996) rfl
                            have q668 := Oom.fuse_cancel _ _ _ _ _ _ q661 q425 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                            have q669 := Oom.fuse_cancel _ _ _ _ _ _ q668 q637 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q670 := Oom.fuse_both _ _ _ _ _ _ q669 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q672 := Oom.fuse_right _ _ _ _ _ _ q613 q425 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                            have q673 := Oom.fuse_left _ _ _ _ _ _ q672 q575 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q674 := Oom.fuse_cancel _ _ _ _ _ _ q673 q637 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q675 := Oom.fuse_both _ _ _ _ _ _ q674 Oom.dotU (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.ofNat 9999999999999999999999999999999999999999996) q472
                            have q680 := fun (q636 : Oom.Miss false q638 → False)
                              (q639 : Oom.Miss false q640 → Oom.Miss false q376 → Oom.Miss false q377 → Oom.Miss true q9 → Oom.Miss true q341 → Oom.Miss false q578 → Oom.Miss false q580 → Oom.Miss false q641 → Oom.Miss true q642 → Oom.Miss false q643 → Oom.Miss true q343 → Oom.Miss true q344 → False)
                              (q644 : Oom.Miss false q429) (q645 : Oom.Miss false q376) (q646 : Oom.Miss false q377) (q647 : Oom.Miss true q9) (q648 : Oom.Miss true q341) (q649 : Oom.Miss false q578) (q650 : Oom.Miss false q580)
                              (q651 : Oom.Miss false (Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q575 (Oom.dot (Int.negSucc 9999) q425 q375)))) (q652 : Oom.Miss false (Oom.dot
                              (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q575 q497))) (q653 : Oom.Miss true q343) (q654 : Oom.Miss true q344) => have q667 := (Oom.weaken true false
                              (Int.negSucc 0) (Int.negSucc 0) q375 rfl q645 :); have q678 := (fun (q656 : Oom.Holds false q638) => have q660 := (Oom.fuse_pos _ _ _ _ _ _ q659 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) false _ q644 q656 :); have q666 := (Oom.fuse_pos _ _ _ _ _ _ q665 rfl rfl rfl false _ q651 q656 :); have q671 := (Oom.fuse_pos _ _ _ _ _ _ q670 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) true _ q667 q656 :); have q676 := (Oom.fuse_pos _ _ _ _ _ _ q675 rfl rfl rfl false _ q652 q656 :); (q639 q660 q645 q646 q647 q648 q649 q650 q666 q671 q676 q653 q654 :) :);
                              (Oom.pivot _ _ (fun (q655 : Oom.Miss false q638) => q636 q655) q678 :)
                            let q682 := Oom.dot (Int.negSucc 0) (Oom.L c.h) Oom.dotZ
                            have q684 := fun (q681 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q637 q682))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ d)) (@Oom.Order.restore _ _ _ _
                              (@Oom.Order.step _ _ _ q637 _ q682 rfl) q681)
                            have q685 := Oom.fuse_right _ _ _ _ _ _ q112 q425 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                            have q686 := Oom.fuse_left _ _ _ _ _ _ q685 (Oom.L c.h) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q687 := Oom.fuse_cancel _ _ _ _ _ _ q686 q637 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q688 := Oom.fuse_both _ _ _ _ _ _ q687 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            let q690 := Oom.L (c.p ^ shield 10000)
                            let q691 := Oom.dot (Int.negSucc 0) q690 Oom.dotZ
                            have q693 := fun (q689 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.h) q691))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c)))
                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q690 _ _ q691 rfl) q689)
                            have q694 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                            have q695 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                            have q696 := Oom.fuse_right _ _ _ _ _ _ q695 q425 (Int.negSucc 9999) (Int.ofNat 1) rfl
                            have q697 := Oom.fuse_left _ _ _ _ _ _ q696 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                            have q698 := Oom.fuse_cancel _ _ _ _ _ _ q697 q690 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q699 := Oom.fuse_both _ _ _ _ _ _ q698 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q702 := fun (q700 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                              (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q700)
                            have q703 := Oom.fuse_right _ _ _ _ _ _ q112 q425 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q704 := Oom.fuse_left _ _ _ _ _ _ q703 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q705 := Oom.fuse_cancel _ _ _ _ _ _ q704 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q707 := Oom.fuse_cancel _ _ _ _ _ _ q129 q425 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q708 := Oom.fuse_cancel _ _ _ _ _ _ q707 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q709 := Oom.fuse_both _ _ _ _ _ _ q708 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q710 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                            have q711 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q425 Oom.dotZ)) :) q710
                            have q712 := Oom.fuse_pos _ _ _ _ _ _ q709 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q711
                            have q713 := Oom.fuse_neg _ _ _ _ _ _ q706 rfl rfl rfl false false q712
                            have q714 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q702 q713)
                            have q715 := Oom.fuse_cancel _ _ _ _ _ _ q707 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q717 := Oom.fuse_pos _ _ _ _ _ _ q716 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q714
                            have q718 := Oom.fuse_neg _ _ _ _ _ _ q699 rfl rfl rfl false false q717
                            have q719 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q690 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q694 q718
                            have q720 := Oom.fuse_cancel _ _ _ _ _ _ q129 q425 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                            have q721 := Oom.fuse_cancel _ _ _ _ _ _ q720 q690 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q722 := Oom.fuse_both _ _ _ _ _ _ q721 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q723 := Oom.fuse_pos _ _ _ _ _ _ q722 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q719)
                            have q724 := Oom.fuse_left _ _ _ _ _ _ q685 q690 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q725 := Oom.fuse_cancel _ _ _ _ _ _ q724 (Oom.L c.h) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q726 := Oom.fuse_both _ _ _ _ _ _ q725 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q727 := Oom.fuse_neg _ _ _ _ _ _ q726 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q723
                            have q728 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q693 q727)
                            have q729 := Oom.fuse_cancel _ _ _ _ _ _ q720 (Oom.L c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q730 := Oom.fuse_both _ _ _ _ _ _ q729 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q731 := Oom.fuse_pos _ _ _ _ _ _ q730 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q728
                            have q732 := Oom.fuse_neg _ _ _ _ _ _ q688 rfl rfl rfl false false q731
                            let q734 := Oom.L (c.s ^ shield 104)
                            let q735 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.ofNat 1) q734 q342)
                            let q736 := Oom.dot (Int.ofNat 1) q93 q8
                            let q737 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.ofNat 1) q734 q736)
                            let q739 := Oom.dot (Int.negSucc 0) q734 Oom.dotZ
                            let q740 := Oom.dot (Int.negSucc 0) Oom.dotU q739
                            have q754 := Oom.fuse_cancel _ _ _ _ _ _ q112 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q755 := Oom.fuse_both _ _ _ _ _ _ q754 q93 (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) rfl
                            have q756 := Oom.fuse_cancel _ _ _ _ _ _ q755 q734 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q757 := Oom.fuse_both _ _ _ _ _ _ q756 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999997) (Int.negSucc 9999999999999999999999999999999999999999996) (Int.negSucc 0) rfl
                            have q763 := Oom.fuse_right _ _ _ _ _ _ q129 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q764 := Oom.fuse_right _ _ _ _ _ _ q763 q93 (Int.ofNat 5) (Int.ofNat 5) rfl
                            have q765 := Oom.fuse_cancel _ _ _ _ _ _ q764 q734 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q766 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.negSucc 0) (Int.negSucc 9999999999999999999999999999999999999999996) (Int.negSucc 9999999999999999999999999999999999999999997) rfl
                            have q768 := Oom.fuse_both _ _ _ _ _ _ q763 q93 (Int.ofNat 104) (Int.ofNat 5) (Int.ofNat 109) rfl
                            have q769 := Oom.fuse_cancel _ _ _ _ _ _ q768 q734 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q770 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999996)
                            have q771 := Oom.fuse_both _ _ _ _ _ _ q769 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) (Int.negSucc 9999999999999999999999999999999999999999996) q770
                            have q774 := fun (q733 : Oom.Miss false q640 → Oom.Miss false q376 → Oom.Miss false q377 → Oom.Miss true q9 → Oom.Miss true q341 → Oom.Miss false q578 → Oom.Miss false q580 → Oom.Miss false q641 → Oom.Miss true q642 → Oom.Miss true q735 → Oom.Miss true q737 → Oom.Miss false q643 → False)
                              (q738 : Oom.Miss false q740 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q734 (Oom.dot (Int.ofNat 104) q93 Oom.dotZ))) → False) (q741 : Oom.Miss false q640)
                              (q742 : Oom.Miss false q376) (q743 : Oom.Miss false q377) (q744 : Oom.Miss true q9) (q745 : Oom.Miss true q341) (q746 : Oom.Miss false q578) (q747 : Oom.Miss false q580) (q748 : Oom.Miss false q641)
                              (q749 : Oom.Miss true q642) (q750 : Oom.Miss false q643) (q751 : Oom.Miss true q343) (q752 : Oom.Miss true q344) => have q758 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) (Oom.dot
                              (Int.negSucc 3) q93 Oom.dotZ) rfl q743 :); have q761 := (fun (q753 : Oom.Miss true q735) => have q759 := (Oom.fuse_neg _ _ _ _ _ _ q757 rfl rfl rfl true _ q758 q753 :);
                              (q733 q741 q742 q743 q744 q745 q746 q747 q748 q749 q753 q759 q750 :) :); have q773 := (fun (q762 : Oom.Holds true q735) => have q767 := (Oom.fuse_pos _ _ _ _ _ _ q766 rfl rfl rfl false _ q751 q762 :);
                              have q772 := (Oom.fuse_pos _ _ _ _ _ _ q771 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q752 q762 :); (q738 q767 q772 :) :); (Oom.pivot _ _ q761 q773 :)
                            let q776 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q734 q375)
                            let q778 := Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q734 (Oom.dot (Int.negSucc 0) q637 (Oom.dot (Int.negSucc 0) q575 Oom.dotZ)))
                            let q779 := Oom.dot (Int.ofNat 10000) q425 Oom.dotZ
                            let q780 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q734 (Oom.dot (Int.negSucc 0) q637 q779))
                            let q781 := Oom.dot (Int.negSucc 0) q575 q5
                            let q782 := Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q734 (Oom.dot (Int.negSucc 0) q637 q781))
                            have q797 := Oom.fuse_right _ _ _ _ _ _ q129 q93 (Int.negSucc 103) (Int.negSucc 103) rfl
                            have q798 := Oom.fuse_cancel _ _ _ _ _ _ q797 q734 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q799 := Oom.fuse_both _ _ _ _ _ _ q798 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q801 := Oom.fuse_left _ _ _ _ _ _ q797 q575 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q802 := Oom.fuse_left _ _ _ _ _ _ q801 q637 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q803 := Oom.fuse_cancel _ _ _ _ _ _ q802 q734 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q804 := Oom.fuse_both _ _ _ _ _ _ q803 Oom.dotU (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.ofNat 9999999999999999999999999999999999999999996) q472
                            have q806 := Oom.fuse_left _ _ _ _ _ _ q797 q425 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                            have q807 := Oom.fuse_left _ _ _ _ _ _ q806 q637 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q808 := Oom.fuse_cancel _ _ _ _ _ _ q807 q734 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q809 := Oom.fuse_both _ _ _ _ _ _ q808 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q811 := Oom.fuse_right _ _ _ _ _ _ q246 q93 (Int.negSucc 103) (Int.negSucc 103) rfl
                            have q812 := Oom.fuse_left _ _ _ _ _ _ q811 q575 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q813 := Oom.fuse_left _ _ _ _ _ _ q812 q637 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q814 := Oom.fuse_cancel _ _ _ _ _ _ q813 q734 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q815 := Oom.fuse_both _ _ _ _ _ _ q814 Oom.dotU (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.ofNat 9999999999999999999999999999999999999999996) rfl
                            have q820 := fun (q775 : Oom.Miss false q776 → False)
                              (q777 : Oom.Miss false q640 → Oom.Miss false q740 → Oom.Miss false q377 → Oom.Miss true q9 → Oom.Miss true q341 → Oom.Miss false q578 → Oom.Miss false q580 → Oom.Miss false q778 → Oom.Miss true q780 → Oom.Miss true q735 → Oom.Miss true q737 → Oom.Miss false q782 → False)
                              (q783 : Oom.Miss false q640) (q784 : Oom.Miss false q376) (q785 : Oom.Miss false q377) (q786 : Oom.Miss true q9) (q787 : Oom.Miss true q341) (q788 : Oom.Miss false q578) (q789 : Oom.Miss false q580)
                              (q790 : Oom.Miss false q641) (q791 : Oom.Miss true q642) (q792 : Oom.Miss true q735) (q793 : Oom.Miss true q737) (q794 : Oom.Miss false q643) => have q818 := (fun (q796 : Oom.Holds false q776) =>
                              have q800 := (Oom.fuse_pos _ _ _ _ _ _ q799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q784 q796 :); have q805 := (Oom.fuse_pos _ _ _ _ _ _ q804 rfl rfl rfl false _ q790 q796 :);
                              have q810 := (Oom.fuse_pos _ _ _ _ _ _ q809 rfl rfl rfl true _ q791 q796 :); have q816 := (Oom.fuse_pos _ _ _ _ _ _ q815 rfl rfl rfl false _ q794 q796 :);
                              (q777 q783 q800 q785 q786 q787 q788 q789 q805 q810 q792 q793 q816 :) :); (Oom.pivot _ _ (fun (q795 : Oom.Miss false q776) => q775 q795) q818 :)
                            let q823 := Oom.dot (Int.ofNat 1) q734 Oom.dotZ
                            have q827 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
                            have q828 := Oom.fuse_right _ _ _ _ _ _ q827 q93 (Int.negSucc 0) (Int.negSucc 103) rfl
                            have q829 := Oom.fuse_left _ _ _ _ _ _ q828 q734 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q830 := Oom.fuse_cancel _ _ _ _ _ _ q829 q208 (Int.negSucc 103) (Int.ofNat 1) rfl
                            have q831 := Oom.fuse_both _ _ _ _ _ _ q830 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q835 := fun (q821 : Oom.Miss false q209 → False) (q822 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 103) q208 q823)) → False) (q824 : Oom.Miss false q776) => have q833 := (fun
                              (q826 : Oom.Holds false q209) => have q832 := (Oom.fuse_pos _ _ _ _ _ _ q831 rfl rfl rfl false _ q824 q826 :); (q822 q832 :) :); (Oom.pivot _ _ (fun (q825 : Oom.Miss false q209) => q821 q825) q833 :)
                            have q841 := Oom.fuse_left _ _ _ _ _ _ q827 q734 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q842 := Oom.fuse_right _ _ _ _ _ _ q841 q208 (Int.negSucc 0) (Int.negSucc 103) rfl
                            have q843 := Oom.fuse_cancel _ _ _ _ _ _ q842 q223 (Int.negSucc 103) (Int.ofNat 1) rfl
                            have q844 := Oom.fuse_both _ _ _ _ _ _ q843 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q848 := fun (q836 : Oom.Miss false q224 → False) (q837 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 103) q223 q823)) → False) (q838 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                              (Oom.dot (Int.negSucc 103) q208 q823))) => have q846 := (fun (q840 : Oom.Holds false q224) => have q845 := (Oom.fuse_pos _ _ _ _ _ _ q844 rfl rfl rfl false _ q838 q840 :); (q837 q845 :) :);
                              (Oom.pivot _ _ (fun (q839 : Oom.Miss false q224) => q836 q839) q846 :)
                            have q851 := fun (q849 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 103) q223 q823))) => Oom.Laws.L_powRow_lo _ _ _ rfl _ (shield_eq 104) rfl (@Oom.Order.restore _ _ _ _
                              (@Oom.Order.step _ _ q734 q223 _ q823 rfl) q849)
                            have q852 := Oom.combine _ _ _ q835 q221 (Oom.combine _ _ _ q848 q238 q851)
                            let q854 := Oom.L (l.d * c.s ^ shield 104)
                            let q855 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q854 (Oom.dot (Int.ofNat 1) q734 q779))
                            let q857 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.ofNat 1) q854 (Oom.dot (Int.negSucc 9999) q425 q342))
                            let q858 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.ofNat 1) q854 (Oom.dot (Int.negSucc 9999) q425 q736))
                            have q873 := Oom.fuse_left _ _ _ _ _ _ q129 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q874 := Oom.fuse_left _ _ _ _ _ _ q873 q93 (Int.ofNat 5) (Int.ofNat 5) rfl
                            have q875 := Oom.fuse_cancel _ _ _ _ _ _ q874 q425 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                            have q876 := Oom.fuse_right _ _ _ _ _ _ q875 q734 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q877 := Oom.fuse_cancel _ _ _ _ _ _ q876 q854 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q878 := Oom.fuse_both _ _ _ _ _ _ q877 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) rfl
                            have q880 := Oom.fuse_left _ _ _ _ _ _ q873 q93 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q881 := Oom.fuse_cancel _ _ _ _ _ _ q880 q425 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                            have q882 := Oom.fuse_right _ _ _ _ _ _ q881 q734 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q883 := Oom.fuse_cancel _ _ _ _ _ _ q882 q854 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q884 := Oom.fuse_both _ _ _ _ _ _ q883 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999997) rfl
                            have q889 := fun (q853 : Oom.Miss false q855 → False)
                              (q856 : Oom.Miss false q640 → Oom.Miss false q740 → Oom.Miss false q377 → Oom.Miss true q9 → Oom.Miss true q341 → Oom.Miss false q578 → Oom.Miss false q580 → Oom.Miss false q778 → Oom.Miss true q780 → Oom.Miss true q857 → Oom.Miss true q858 → Oom.Miss false q782 → False)
                              (q859 : Oom.Miss false q640) (q860 : Oom.Miss false q740) (q861 : Oom.Miss false q377) (q862 : Oom.Miss true q9) (q863 : Oom.Miss true q341) (q864 : Oom.Miss false q578) (q865 : Oom.Miss false q580)
                              (q866 : Oom.Miss false q778) (q867 : Oom.Miss true q780) (q868 : Oom.Miss true q735) (q869 : Oom.Miss true q737) (q870 : Oom.Miss false q782) => have q887 := (fun (q872 : Oom.Holds false q855) =>
                              have q879 := (Oom.fuse_pos _ _ _ _ _ _ q878 rfl rfl rfl true _ q868 q872 :); have q885 := (Oom.fuse_pos _ _ _ _ _ _ q884 rfl rfl rfl true _ q869 q872 :);
                              (q856 q859 q860 q861 q862 q863 q864 q865 q866 q867 q879 q885 q870 :) :); (Oom.pivot _ _ (fun (q871 : Oom.Miss false q855) => q853 q871) q887 :)
                            have q893 := fun (q890 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q854 (Oom.dot (Int.ofNat 1) q734 (Oom.dot (Int.ofNat 1) q637 Oom.dotZ))))) (q891 : Oom.Miss false (Oom.dot
                              (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q854 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q854 _ _ _
                              (@Oom.Order.step _ _ q637 q734 _ _ rfl) rfl) q890) q891
                            have q894 := Oom.fuse_right _ _ _ _ _ _ q112 q425 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                            have q895 := Oom.fuse_left _ _ _ _ _ _ q894 q637 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q896 := Oom.fuse_cancel _ _ _ _ _ _ q895 q734 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q897 := Oom.fuse_cancel _ _ _ _ _ _ q896 q854 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q898 := Oom.fuse_both _ _ _ _ _ _ q897 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q899 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                            have q900 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                            have q901 := Oom.fuse_right _ _ _ _ _ _ q695 q425 (Int.ofNat 10000) (Int.negSucc 0) rfl
                            have q902 := Oom.fuse_left _ _ _ _ _ _ q901 (Oom.L c.p) (Int.ofNat 10000) (Int.ofNat 1) rfl
                            have q903 := Oom.fuse_cancel _ _ _ _ _ _ q902 q690 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q904 := Oom.fuse_both _ _ _ _ _ _ q903 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q905 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                            have q906 := Oom.fuse_right _ _ _ _ _ _ q112 q425 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q907 := Oom.fuse_left _ _ _ _ _ _ q906 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q908 := Oom.fuse_cancel _ _ _ _ _ _ q907 (Oom.L c.p) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q909 := Oom.fuse_both _ _ _ _ _ _ q908 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q910 := Oom.fuse_cancel _ _ _ _ _ _ q129 q425 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q911 := Oom.fuse_cancel _ _ _ _ _ _ q910 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q912 := Oom.fuse_both _ _ _ _ _ _ q911 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q913 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                            have q914 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q425 Oom.dotZ)) :) q913
                            have q915 := Oom.fuse_pos _ _ _ _ _ _ q912 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q914
                            have q916 := Oom.fuse_neg _ _ _ _ _ _ q909 rfl rfl rfl false false q915
                            have q917 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.p) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q905 q916
                            have q918 := Oom.fuse_cancel _ _ _ _ _ _ q910 (Oom.L c.p) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q919 := Oom.fuse_both _ _ _ _ _ _ q918 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q920 := Oom.fuse_pos _ _ _ _ _ _ q919 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q917)
                            have q921 := Oom.fuse_neg _ _ _ _ _ _ q904 rfl rfl rfl false false q920
                            have q922 := Oom.fuse_cancel _ _ _ _ _ _ q894 q690 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q923 := Oom.fuse_both _ _ _ _ _ _ q922 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q924 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q481 q491)
                            have q925 := Oom.fuse_pos _ _ _ _ _ _ q447 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q95 _ q388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl)
                              (@Oom.FM.Forward.toHolds _ q95 (Oom.FM.Forward.lift1 _ _ q111 q206))) q924
                            have q926 := Oom.fuse_neg _ _ _ _ _ _ q923 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q925
                            have q927 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q690 (Oom.dot (Int.ofNat 10000) (Oom.L c.p) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                              (Int.negSucc 0) Oom.dotU q691)) _ q900 q921 q926
                            have q928 := Oom.fuse_cancel _ _ _ _ _ _ q129 q425 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                            have q929 := Oom.fuse_cancel _ _ _ _ _ _ q928 q690 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q930 := Oom.fuse_both _ _ _ _ _ _ q929 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q931 := Oom.fuse_pos _ _ _ _ _ _ q930 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q927)
                            have q932 := Oom.fuse_left _ _ _ _ _ _ q894 q690 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q933 := Oom.fuse_cancel _ _ _ _ _ _ q932 (Oom.L c.h) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q934 := Oom.fuse_both _ _ _ _ _ _ q933 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q935 := Oom.fuse_neg _ _ _ _ _ _ q934 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q931
                            have q936 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.h) (Oom.dot (Int.ofNat 1) q690 Oom.dotZ)))) _ q899 q935
                            have q937 := Oom.fuse_cancel _ _ _ _ _ _ q928 (Oom.L c.h) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q938 := Oom.fuse_both _ _ _ _ _ _ q937 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q939 := Oom.fuse_pos _ _ _ _ _ _ q938 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q936)
                            have q940 := Oom.fuse_left _ _ _ _ _ _ q894 (Oom.L c.h) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q941 := Oom.fuse_cancel _ _ _ _ _ _ q940 q637 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q942 := Oom.fuse_both _ _ _ _ _ _ q941 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q943 := Oom.fuse_neg _ _ _ _ _ _ q942 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q939
                            have q944 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q637 (Oom.dot (Int.ofNat 1) (Oom.L c.h) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Level.d_top c l)) q943
                            have q945 := Oom.fuse_cancel _ _ _ _ _ _ q928 q637 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q946 := Oom.fuse_both _ _ _ _ _ _ q945 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q947 := Oom.fuse_pos _ _ _ _ _ _ q946 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q944)
                            have q948 := Oom.fuse_neg _ _ _ _ _ _ q898 rfl rfl rfl false false q947
                            have q949 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10000)
                            have q950 := Oom.fuse_left _ _ _ _ _ _ q949 q425 (Int.negSucc 9999) (Int.negSucc 0) rfl
                            have q951 := Oom.fuse_cancel _ _ _ _ _ _ q950 q734 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q952 := Oom.fuse_both _ _ _ _ _ _ q951 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                            have q953 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                            have q954 := Oom.fuse_right _ _ _ _ _ _ q953 q93 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                            have q955 := Oom.fuse_cancel _ _ _ _ _ _ q954 q425 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q956 := Oom.fuse_both _ _ _ _ _ _ q955 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q957 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q111 q206)
                            have q958 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q959 := Oom.fuse_cancel _ _ _ _ _ _ q958 q93 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q960 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                            have q961 := Oom.fuse_both _ _ _ _ _ _ q959 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q960
                            have q962 := Oom.fuse_pos _ _ _ _ _ _ q961 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q957
                            have q963 := Oom.fuse_pos _ _ _ _ _ _ q956 rfl rfl rfl true _ q962 q924
                            have q964 := Oom.fuse_pos _ _ _ _ _ _ q952 rfl rfl rfl true _ q963 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                            have q965 := Oom.fuse_right _ _ _ _ _ _ q894 q734 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q966 := Oom.fuse_cancel _ _ _ _ _ _ q965 q854 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q967 := Oom.fuse_both _ _ _ _ _ _ q966 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q968 := Oom.fuse_neg _ _ _ _ _ _ q967 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q964
                            let q970 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q854 (Oom.dot (Int.negSucc 0) q734 (Oom.dot (Int.negSucc 0) q637 Oom.dotZ)))
                            let q972 := Oom.dot (Int.negSucc 0) q854 (Oom.dot (Int.negSucc 0) q575 Oom.dotZ)
                            let q973 := Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU q972
                            let q974 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q854 q779)
                            let q975 := Oom.dot (Int.negSucc 0) q854 q781
                            let q976 := Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU q975
                            have q992 := Oom.fuse_left _ _ _ _ _ _ q129 q575 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q993 := Oom.fuse_right _ _ _ _ _ _ q992 q637 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q994 := Oom.fuse_right _ _ _ _ _ _ q993 q734 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q995 := Oom.fuse_cancel _ _ _ _ _ _ q994 q854 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q996 := Oom.fuse_both _ _ _ _ _ _ q995 Oom.dotU (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.ofNat 9999999999999999999999999999999999999999996) rfl
                            have q998 := Oom.fuse_left _ _ _ _ _ _ q129 q425 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                            have q999 := Oom.fuse_right _ _ _ _ _ _ q998 q637 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1000 := Oom.fuse_right _ _ _ _ _ _ q999 q734 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1001 := Oom.fuse_cancel _ _ _ _ _ _ q1000 q854 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1002 := Oom.fuse_both _ _ _ _ _ _ q1001 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1004 := Oom.fuse_left _ _ _ _ _ _ q246 q575 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1005 := Oom.fuse_right _ _ _ _ _ _ q1004 q637 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1006 := Oom.fuse_right _ _ _ _ _ _ q1005 q734 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1007 := Oom.fuse_cancel _ _ _ _ _ _ q1006 q854 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1008 := Oom.fuse_both _ _ _ _ _ _ q1007 Oom.dotU (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.ofNat 9999999999999999999999999999999999999999996) rfl
                            have q1012 := fun (q969 : Oom.Miss false q970 → Oom.Miss false q640 → Oom.Miss false q740 → False)
                              (q971 : Oom.Miss false q377 → Oom.Miss true q9 → Oom.Miss true q341 → Oom.Miss false q578 → Oom.Miss false q580 → Oom.Miss false q973 → Oom.Miss true q974 → Oom.Miss true q857 → Oom.Miss true q858 → Oom.Miss false q976 → False)
                              (q977 : Oom.Miss false q640) (q978 : Oom.Miss false q740) (q979 : Oom.Miss false q377) (q980 : Oom.Miss true q9) (q981 : Oom.Miss true q341) (q982 : Oom.Miss false q578) (q983 : Oom.Miss false q580)
                              (q984 : Oom.Miss false q778) (q985 : Oom.Miss true q780) (q986 : Oom.Miss true q857) (q987 : Oom.Miss true q858) (q988 : Oom.Miss false q782) => have q990 := (fun (q989 : Oom.Miss false q970) =>
                              q969 q989 q977 q978 :); have q1011 := (fun (q991 : Oom.Holds false q970) => have q997 := (Oom.fuse_pos _ _ _ _ _ _ q996 rfl rfl rfl false _ q984 q991 :);
                              have q1003 := (Oom.fuse_pos _ _ _ _ _ _ q1002 rfl rfl rfl true _ q985 q991 :); have q1009 := (Oom.fuse_pos _ _ _ _ _ _ q1008 rfl rfl rfl false _ q988 q991 :);
                              (q971 q979 q980 q981 q982 q983 q997 q1003 q986 q987 q1009 :) :); (Oom.pivot _ _ q990 q1011 :)
                            have q1017 := fun (q1013 : Oom.Miss false q970) (q1014 : Oom.Miss false q640) (q1015 : Oom.Miss false q740) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q854 _ _ _
                              (@Oom.Order.step _ _ q637 q734 _ _ rfl) rfl) q1013) q1014 q1015
                            let q1019 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L m) q94)
                            let q1021 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L m) (Oom.dot (Int.ofNat 1) q854 (Oom.dot (Int.negSucc 9999) q425 (Oom.dot
                              (Int.ofNat 4) q93 q8))))
                            let q1022 := Oom.dot (Int.ofNat 1) (Oom.L m) (Oom.dot (Int.ofNat 1) q854 (Oom.dot (Int.negSucc 9999) q425 q8))
                            let q1023 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU q1022
                            have q1037 := Oom.fuse_both _ _ _ _ _ _ q873 q93 (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 5) rfl
                            have q1038 := Oom.fuse_left _ _ _ _ _ _ q1037 q425 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                            have q1039 := Oom.fuse_left _ _ _ _ _ _ q1038 q854 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                            have q1040 := Oom.fuse_cancel _ _ _ _ _ _ q1039 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1041 := Oom.fuse_both _ _ _ _ _ _ q1040 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) rfl
                            have q1043 := Oom.fuse_right _ _ _ _ _ _ q873 q93 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1044 := Oom.fuse_left _ _ _ _ _ _ q1043 q425 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                            have q1045 := Oom.fuse_left _ _ _ _ _ _ q1044 q854 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1046 := Oom.fuse_cancel _ _ _ _ _ _ q1045 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1047 := Oom.fuse_both _ _ _ _ _ _ q1046 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999997) rfl
                            have q1051 := fun (q1018 : Oom.Miss false q1019 → False)
                              (q1020 : Oom.Miss false q377 → Oom.Miss true q9 → Oom.Miss true q341 → Oom.Miss false q578 → Oom.Miss false q580 → Oom.Miss false q973 → Oom.Miss true q974 → Oom.Miss true q1021 → Oom.Miss true q1023 → Oom.Miss false q976 → False)
                              (q1024 : Oom.Miss false q377) (q1025 : Oom.Miss true q9) (q1026 : Oom.Miss true q341) (q1027 : Oom.Miss false q578) (q1028 : Oom.Miss false q580) (q1029 : Oom.Miss false q973) (q1030 : Oom.Miss true q974)
                              (q1031 : Oom.Miss true q857) (q1032 : Oom.Miss true q858) (q1033 : Oom.Miss false q976) => have q1035 := (fun (q1034 : Oom.Miss false q1019) => q1018 q1034 :); have q1050 := (fun
                              (q1036 : Oom.Holds false q1019) => have q1042 := (Oom.fuse_pos _ _ _ _ _ _ q1041 rfl rfl rfl true _ q1031 q1036 :); have q1048 := (Oom.fuse_pos _ _ _ _ _ _ q1047 rfl rfl rfl true _ q1032 q1036 :);
                              (q1020 q1024 q1025 q1026 q1027 q1028 q1029 q1030 q1042 q1048 q1033 :) :); (Oom.pivot _ _ q1035 q1050 :)
                            let q1053 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q223 (Oom.dot (Int.negSucc 0) (Oom.L m) Oom.dotZ))
                            let q1055 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q223 q94)
                            have q1060 := Oom.fuse_left _ _ _ _ _ _ q129 q93 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1061 := Oom.fuse_right _ _ _ _ _ _ q1060 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q1061 q223 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1066 := fun (q1052 : Oom.Miss false q1053 → False) (q1054 : Oom.Miss false q1055 → False) (q1056 : Oom.Miss false q1019) => have q1058 := (fun (q1057 : Oom.Miss false q1053) => q1052 q1057 :);
                              have q1065 := (fun (q1059 : Oom.Holds false q1053) => have q1064 := (Oom.fuse_pos _ _ _ _ _ _ q1063 rfl rfl rfl false _ q1056 q1059 :); (q1054 q1064 :) :); (Oom.pivot _ _ q1058 q1065 :)
                            have q1069 := fun (q1067 : Oom.Miss false q1053) => Oom.Laws.L_leRow _ _ hm (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q223 _ _ rfl) q1067)
                            have q1070 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                            have q1071 := Oom.fuse_right _ _ _ _ _ _ q112 q93 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1072 := Oom.fuse_left _ _ _ _ _ _ q1071 q208 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1073 := Oom.fuse_cancel _ _ _ _ _ _ q1072 q223 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1074 := Oom.fuse_both _ _ _ _ _ _ q1073 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1075 := Oom.fuse_cancel _ _ _ _ _ _ q129 q93 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1076 := Oom.fuse_cancel _ _ _ _ _ _ q1075 q208 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1077 := Oom.fuse_both _ _ _ _ _ _ q1076 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1078 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                            have q1079 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q208 q94)) q1078
                            have q1080 := Oom.fuse_pos _ _ _ _ _ _ q1077 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1079
                            have q1081 := Oom.fuse_neg _ _ _ _ _ _ q1074 rfl rfl rfl false false q1080
                            have q1082 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q223 (Oom.dot (Int.ofNat 1) q208 Oom.dotZ)))) _ q1070 q1081
                            let q1084 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L m) Oom.dotZ)
                            let q1085 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q340
                            let q1087 := Oom.dot (Int.negSucc 0) Oom.dotU q8
                            let q1088 := Oom.dot (Int.negSucc 0) (Oom.L m) q972
                            let q1089 := Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU q1088
                            let q1090 := Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L m) q975)
                            have q1106 := Oom.fuse_left _ _ _ _ _ _ q992 q854 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1107 := Oom.fuse_cancel _ _ _ _ _ _ q1106 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1108 := Oom.fuse_both _ _ _ _ _ _ q1107 Oom.dotU (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.ofNat 9999999999999999999999999999999999999999996) rfl
                            have q1110 := Oom.fuse_left _ _ _ _ _ _ q1004 q854 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1111 := Oom.fuse_cancel _ _ _ _ _ _ q1110 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1112 := Oom.fuse_both _ _ _ _ _ _ q1111 Oom.dotU (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.ofNat 9999999999999999999999999999999999999999996) rfl
                            have q1116 := fun (q1083 : Oom.Miss false q377 → Oom.Miss true q9 → Oom.Miss false q1084 → Oom.Miss true q1085 → Oom.Miss false q578 → Oom.Miss false q580 → False)
                              (q1086 : Oom.Miss false q377 → Oom.Miss false q1087 → Oom.Miss false q1089 → Oom.Miss true q341 → Oom.Miss true q974 → Oom.Miss true q1021 → Oom.Miss true q1023 → Oom.Miss false q1090 → False)
                              (q1091 : Oom.Miss false q377) (q1092 : Oom.Miss true q9) (q1093 : Oom.Miss true q341) (q1094 : Oom.Miss false q578) (q1095 : Oom.Miss false q580) (q1096 : Oom.Miss false q973) (q1097 : Oom.Miss true q974)
                              (q1098 : Oom.Miss true q1021) (q1099 : Oom.Miss true q1023) (q1100 : Oom.Miss false q976) => have q1102 := (Oom.weaken true true (Int.negSucc 9999999999999999999999999999999999999999999)
                              (Int.negSucc 9999999999999999999999999999999999999999998) q340 rfl q1093 :); have q1103 := (fun (q1101 : Oom.Miss false q1084) => q1083 q1091 q1092 q1101 q1102 q1094 q1095 :);
                              have q1105 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0) q8 rfl q1092 :); have q1115 := (fun (q1104 : Oom.Holds false q1084) =>
                              have q1109 := (Oom.fuse_pos _ _ _ _ _ _ q1108 rfl rfl rfl false _ q1096 q1104 :); have q1113 := (Oom.fuse_pos _ _ _ _ _ _ q1112 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) false _ q1100 q1104 :); (q1086 q1091 q1105 q1109 q1093 q1097 q1098 q1099 q1113 :) :); (Oom.pivot _ _ q1103 q1115 :)
                            let q1119 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 3) q208 Oom.dotZ)
                            have q1128 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                            have q1129 := Oom.fuse_right _ _ _ _ _ _ q1128 q93 (Int.negSucc 0) (Int.negSucc 3) rfl
                            have q1130 := Oom.fuse_cancel _ _ _ _ _ _ q1129 q208 (Int.negSucc 3) (Int.ofNat 1) rfl
                            have q1131 := Oom.fuse_both _ _ _ _ _ _ q1130 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1135 := fun (q1117 : Oom.Miss false q209 → False) (q1118 : Oom.Miss false q1119 → Oom.Miss true q9 → Oom.Miss false q1084 → Oom.Miss true q1085 → Oom.Miss false q578 → Oom.Miss false q580 → False)
                              (q1120 : Oom.Miss false q377) (q1121 : Oom.Miss true q9) (q1122 : Oom.Miss false q1084) (q1123 : Oom.Miss true q1085) (q1124 : Oom.Miss false q578) (q1125 : Oom.Miss false q580) => have q1133 := (fun
                              (q1127 : Oom.Holds false q209) => have q1132 := (Oom.fuse_pos _ _ _ _ _ _ q1131 rfl rfl rfl false _ q1120 q1127 :); (q1118 q1132 q1121 q1122 q1123 q1124 q1125 :) :);
                              (Oom.pivot _ _ (fun (q1126 : Oom.Miss false q209) => q1117 q1126) q1133 :)
                            let q1138 := Oom.dot (Int.ofNat 128) q223 q8
                            let q1139 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1138
                            let q1140 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 4) q223 q579)
                            have q1150 := Oom.fuse_right _ _ _ _ _ _ q353 q93 (Int.ofNat 1) (Int.ofNat 128) rfl
                            have q1151 := Oom.fuse_cancel _ _ _ _ _ _ q1150 q223 (Int.ofNat 128) (Int.negSucc 0) rfl
                            have q1152 := Oom.fuse_both _ _ _ _ _ _ q1151 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999999) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999) rfl
                            have q1154 := Oom.fuse_right _ _ _ _ _ _ q1128 q93 (Int.ofNat 1) (Int.ofNat 4) rfl
                            have q1155 := Oom.fuse_left _ _ _ _ _ _ q1154 q425 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                            have q1156 := Oom.fuse_left _ _ _ _ _ _ q1155 q575 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1157 := Oom.fuse_cancel _ _ _ _ _ _ q1156 q223 (Int.ofNat 4) (Int.negSucc 0) rfl
                            have q1158 := Oom.fuse_both _ _ _ _ _ _ q1157 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1161 := fun (q1136 : Oom.Miss false q1055 → False) (q1137 : Oom.Miss false q1119 → Oom.Miss true q9 → Oom.Miss false q1084 → Oom.Miss true q1139 → Oom.Miss false q1140 → Oom.Miss false q580 → False)
                              (q1141 : Oom.Miss false q1119) (q1142 : Oom.Miss true q9) (q1143 : Oom.Miss false q1084) (q1144 : Oom.Miss true q1085) (q1145 : Oom.Miss false q578) (q1146 : Oom.Miss false q580) => have q1148 := (fun
                              (q1147 : Oom.Miss false q1055) => q1136 q1147 :); have q1160 := (fun (q1149 : Oom.Holds false q1055) => have q1153 := (Oom.fuse_pos _ _ _ _ _ _ q1152 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) true _ q1144 q1149 :); have q1159 := (Oom.fuse_pos _ _ _ _ _ _ q1158 rfl rfl rfl false _ q1145 q1149 :); (q1137 q1141 q1142 q1143 q1153 q1159 q1146 :) :); (Oom.pivot _ _ q1148 q1160 :)
                            let q1164 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 3) q223 Oom.dotZ)
                            have q1173 := Oom.fuse_right _ _ _ _ _ _ q1128 q208 (Int.negSucc 0) (Int.negSucc 3) rfl
                            have q1174 := Oom.fuse_cancel _ _ _ _ _ _ q1173 q223 (Int.negSucc 3) (Int.ofNat 1) rfl
                            have q1175 := Oom.fuse_both _ _ _ _ _ _ q1174 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q1179 := fun (q1162 : Oom.Miss false q224 → False) (q1163 : Oom.Miss false q1164 → Oom.Miss true q9 → Oom.Miss false q1084 → Oom.Miss true q1139 → Oom.Miss false q1140 → Oom.Miss false q580 → False)
                              (q1165 : Oom.Miss false q1119) (q1166 : Oom.Miss true q9) (q1167 : Oom.Miss false q1084) (q1168 : Oom.Miss true q1139) (q1169 : Oom.Miss false q1140) (q1170 : Oom.Miss false q580) => have q1177 := (fun
                              (q1172 : Oom.Holds false q224) => have q1176 := (Oom.fuse_pos _ _ _ _ _ _ q1175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1165 q1172 :);
                              (q1163 q1176 q1166 q1167 q1168 q1169 q1170 :) :); (Oom.pivot _ _ (fun (q1171 : Oom.Miss false q224) => q1162 q1171) q1177 :)
                            let q1181 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q256 q8)
                            let q1183 := Oom.dot (Int.negSucc 0) q256 Oom.dotZ
                            let q1184 := Oom.dot (Int.negSucc 0) q256 (Oom.dot (Int.ofNat 128) q223 Oom.dotZ)
                            have q1194 := Oom.fuse_left _ _ _ _ _ _ q763 q223 (Int.ofNat 128) (Int.ofNat 128) rfl
                            have q1195 := Oom.fuse_cancel _ _ _ _ _ _ q1194 q256 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1196 := Oom.fuse_both _ _ _ _ _ _ q1195 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999999) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999) rfl
                            have q1200 := fun (q1180 : Oom.Miss false q1181 → False) (q1182 : Oom.Miss false q1164 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1183) → Oom.Miss false q1084 → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1184) → Oom.Miss false q1140 → Oom.Miss false q580 → False) (q1185 : Oom.Miss false q1164) (q1186 : Oom.Miss true q9)
                              (q1187 : Oom.Miss false q1084) (q1188 : Oom.Miss true q1139) (q1189 : Oom.Miss false q1140) (q1190 : Oom.Miss false q580) => have q1192 := (fun (q1191 : Oom.Miss false q1181) => q1180 q1191 :);
                              have q1199 := (fun (q1193 : Oom.Holds false q1181) => have q1197 := (Oom.fuse_pos _ _ _ _ _ _ q1196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1188 q1193 :); (q1182 q1185
                              (@Oom.fuse_pos _ _ _ _ q1181 q9 (@Oom.fuse_both _ _ _ q1183 _ q8 (@Oom.fuse_cancel _ _ _ _ q8 q8 q763 q256 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1186 q1193) q1187 q1197 q1189 q1190 :) :); (Oom.pivot _ _ q1192 q1199 :)
                            have q1202 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Level.G_pow c l))
                            have q1204 := fun (q1201 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q256 (Oom.dot (Int.negSucc 0) q274 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1202 (@Oom.Order.restore _ _ _ _
                              (@Oom.Order.step _ _ q274 q256 _ _ rfl) q1201)
                            have q1205 := Oom.fuse_right _ _ _ _ _ _ q112 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1206 := Oom.fuse_left _ _ _ _ _ _ q1205 q274 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1207 := Oom.fuse_cancel _ _ _ _ _ _ q1206 q256 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1208 := Oom.fuse_both _ _ _ _ _ _ q1207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1209 := Oom.fuse_cancel _ _ _ _ _ _ q129 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1210 := Oom.fuse_cancel _ _ _ _ _ _ q1209 q274 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1211 := Oom.fuse_both _ _ _ _ _ _ q1210 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1212 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ l.GBits :))
                            have q1213 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q274 q8)) q1212
                            have q1214 := Oom.fuse_pos _ _ _ _ _ _ q1211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1213
                            have q1215 := Oom.fuse_neg _ _ _ _ _ _ q1208 rfl rfl rfl false false q1214
                            let q1217 := Oom.V l.tBits
                            let q1218 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1217 Oom.dotZ)
                            let q1220 := Oom.dot (Int.negSucc 0) q1217 Oom.dotZ
                            let q1221 := Oom.dot (Int.negSucc 0) Oom.dotU q1183
                            let q1222 := Oom.dot (Int.negSucc 0) q1217 q1183
                            let q1223 := Oom.dot (Int.negSucc 0) q1217 q1184
                            have q1234 := Oom.fuse_left _ _ _ _ _ _ q129 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1235 := Oom.fuse_cancel _ _ _ _ _ _ q1234 q1217 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1236 := Oom.fuse_both _ _ _ _ _ _ q1235 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1238 := Oom.fuse_left _ _ _ _ _ _ q129 q223 (Int.ofNat 128) (Int.ofNat 128) rfl
                            have q1239 := Oom.fuse_left _ _ _ _ _ _ q1238 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1240 := Oom.fuse_cancel _ _ _ _ _ _ q1239 q1217 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1241 := Oom.fuse_both _ _ _ _ _ _ q1240 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999999) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999) rfl
                            have q1245 := fun (q1216 : Oom.Miss false q1218 → False) (q1219 : Oom.Miss false q1164 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1220) → Oom.Miss false q1221 → Oom.Miss true (Oom.dot
                              (Int.ofNat 0) Oom.dotU q1222) → Oom.Miss false q1084 → Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1223) → Oom.Miss false q1140 → Oom.Miss false q580 → False)
                              (q1224 : Oom.Miss false q1164) (q1225 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1183)) (q1226 : Oom.Miss false q1084) (q1227 : Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1184)) (q1228 : Oom.Miss false q1140) (q1229 : Oom.Miss false q580) => have q1231 := (fun (q1230 : Oom.Miss false q1218) => q1216 q1230 :);
                              have q1233 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0) q1183 rfl q1225 :); have q1244 := (fun (q1232 : Oom.Holds false q1218) =>
                              have q1237 := (Oom.fuse_pos _ _ _ _ _ _ q1236 rfl rfl rfl true _ q1225 q1232 :); have q1242 := (Oom.fuse_pos _ _ _ _ _ _ q1241 rfl rfl rfl true _ q1227 q1232 :); (q1219 q1224 (@Oom.fuse_pos _ _ _ _ q1218 _
                              (@Oom.fuse_both _ _ _ q1220 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q129 q1217 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) _ _ Oom.miss_zero q1232) q1233 q1237 q1226 q1242 q1228 q1229 :) :); (Oom.pivot _ _ q1231 q1244 :)
                            let q1247 := Oom.L l.t
                            let q1248 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1247 q1220)
                            let q1250 := Oom.dot (Int.negSucc 0) q1247 Oom.dotZ
                            let q1251 := Oom.dot (Int.ofNat 0) Oom.dotU q1250
                            let q1252 := Oom.dot (Int.negSucc 0) q1247 q1183
                            let q1253 := Oom.dot (Int.ofNat 0) Oom.dotU q1252
                            let q1254 := Oom.dot (Int.negSucc 0) q1247 q1184
                            let q1255 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1254
                            have q1267 := Oom.fuse_right _ _ _ _ _ _ q129 q1217 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1268 := Oom.fuse_cancel _ _ _ _ _ _ q1267 q1247 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1269 := Oom.fuse_both _ _ _ _ _ _ q1268 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1271 := Oom.fuse_right _ _ _ _ _ _ q1234 q1217 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1272 := Oom.fuse_cancel _ _ _ _ _ _ q1271 q1247 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1273 := Oom.fuse_both _ _ _ _ _ _ q1272 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1275 := Oom.fuse_right _ _ _ _ _ _ q1239 q1217 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1276 := Oom.fuse_cancel _ _ _ _ _ _ q1275 q1247 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1277 := Oom.fuse_both _ _ _ _ _ _ q1276 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999999) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999) rfl
                            have q1281 := fun (q1246 : Oom.Miss false q1248 → False)
                              (q1249 : Oom.Miss false q1164 → Oom.Miss true q1251 → Oom.Miss false q1221 → Oom.Miss true q1253 → Oom.Miss false q1084 → Oom.Miss true q1255 → Oom.Miss false q1140 → Oom.Miss false q580 → False)
                              (q1256 : Oom.Miss false q1164) (q1257 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1220)) (q1258 : Oom.Miss false q1221) (q1259 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1222))
                              (q1260 : Oom.Miss false q1084) (q1261 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1223)) (q1262 : Oom.Miss false q1140) (q1263 : Oom.Miss false q580) =>
                              have q1265 := (fun (q1264 : Oom.Miss false q1248) => q1246 q1264 :); have q1280 := (fun (q1266 : Oom.Holds false q1248) => have q1270 := (Oom.fuse_pos _ _ _ _ _ _ q1269 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) true _ q1257 q1266 :); have q1274 := (Oom.fuse_pos _ _ _ _ _ _ q1273 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1259 q1266 :);
                              have q1278 := (Oom.fuse_pos _ _ _ _ _ _ q1277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1261 q1266 :); (q1249 q1256 q1270 q1258 q1274 q1260 q1278 q1262 q1263 :) :);
                              (Oom.pivot _ _ q1265 q1280 :)
                            have q1283 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Level.t_pow c l))
                            have q1285 := fun (q1282 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1247 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ l.tBits)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q1283
                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q1247 _ _ rfl) q1282)
                            have q1286 := Oom.fuse_right _ _ _ _ _ _ q112 q1217 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1287 := Oom.fuse_left _ _ _ _ _ _ q1286 (Oom.L (2 ^ l.tBits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1288 := Oom.fuse_cancel _ _ _ _ _ _ q1287 q1247 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1289 := Oom.fuse_both _ _ _ _ _ _ q1288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1290 := Oom.fuse_cancel _ _ _ _ _ _ q129 q1217 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1291 := Oom.fuse_cancel _ _ _ _ _ _ q1290 (Oom.L (2 ^ l.tBits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1292 := Oom.fuse_both _ _ _ _ _ _ q1291 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1293 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ l.tBits :))
                            have q1294 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ l.tBits)) q1220) :) q1293
                            have q1295 := Oom.fuse_pos _ _ _ _ _ _ q1292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1294
                            have q1296 := Oom.fuse_neg _ _ _ _ _ _ q1289 rfl rfl rfl false false q1295
                            let q1298 := Oom.L (2 ^ c.h * c.h)
                            let q1299 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1298 q579)
                            let q1301 := Oom.dot (Int.negSucc 0) q1298 Oom.dotZ
                            have q1313 := Oom.fuse_right _ _ _ _ _ _ q657 q575 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1314 := Oom.fuse_left _ _ _ _ _ _ q1313 q223 (Int.ofNat 4) (Int.ofNat 4) rfl
                            have q1315 := Oom.fuse_cancel _ _ _ _ _ _ q1314 q1298 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1316 := Oom.fuse_both _ _ _ _ _ _ q1315 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q1320 := fun (q1297 : Oom.Miss false q1299 → False)
                              (q1300 : Oom.Miss false q1164 → Oom.Miss true q1251 → Oom.Miss false q1221 → Oom.Miss true q1253 → Oom.Miss false q1084 → Oom.Miss true q1255 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                              (Int.negSucc 0) q1298 (Oom.dot (Int.ofNat 4) q223 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.negSucc 1) Oom.dotU q1301) → False) (q1302 : Oom.Miss false q1164) (q1303 : Oom.Miss true q1251)
                              (q1304 : Oom.Miss false q1221) (q1305 : Oom.Miss true q1253) (q1306 : Oom.Miss false q1084) (q1307 : Oom.Miss true q1255) (q1308 : Oom.Miss false q1140) (q1309 : Oom.Miss false q580) => have q1311 := (fun
                              (q1310 : Oom.Miss false q1299) => q1297 q1310 :); have q1319 := (fun (q1312 : Oom.Holds false q1299) => have q1317 := (Oom.fuse_pos _ _ _ _ _ _ q1316 rfl rfl rfl false _ q1308 q1312 :);
                              (q1300 q1302 q1303 q1304 q1305 q1306 q1307 q1317 (@Oom.fuse_pos _ _ _ _ q1299 q580 (@Oom.fuse_both _ _ _ q1301 _ q579 (@Oom.fuse_cancel _ _ _ _ q579 q579 q1313 q1298 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1309 q1312) :) :); (Oom.pivot _ _ q1311 q1319 :)
                            have q1321 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (2 ^ c.h * c.h :))
                            let q1322 := Oom.L (2 ^ c.h)
                            have q1323 := Oom.fuse_right _ _ _ _ _ _ q685 q575 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1324 := Oom.fuse_left _ _ _ _ _ _ q1323 (Oom.L c.h) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1325 := Oom.fuse_left _ _ _ _ _ _ q1324 q1322 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q1326 := Oom.fuse_cancel _ _ _ _ _ _ q1325 q1298 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1327 := Oom.fuse_both _ _ _ _ _ _ q1326 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1328 := Oom.fuse_cancel _ _ _ _ _ _ q998 q575 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1329 := Oom.fuse_left _ _ _ _ _ _ q1328 (Oom.L c.h) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1330 := Oom.fuse_cancel _ _ _ _ _ _ q1329 q1322 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1331 := Oom.fuse_both _ _ _ _ _ _ q1330 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1332 := Oom.fuse_pos _ _ _ _ _ _ q1331 rfl rfl rfl true _ q731 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powTwo_lo _ _ rfl))
                            have q1333 := Oom.fuse_neg _ _ _ _ _ _ q1327 rfl rfl rfl false false q1332
                            have q1334 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                            have q1335 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                            have q1336 := Oom.fuse_right _ _ _ _ _ _ q1334 q93 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q1335
                            have q1337 := Oom.fuse_cancel _ _ _ _ _ _ q1336 q425 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1338 := Oom.fuse_both _ _ _ _ _ _ q1337 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q1339 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                            have q1340 := Oom.fuse_cancel _ _ _ _ _ _ q1339 q93 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1341 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q1342 := Oom.fuse_both _ _ _ _ _ _ q1340 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q1341
                            have q1343 := Oom.fuse_pos _ _ _ _ _ _ q1342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q957
                            have q1344 := Oom.fuse_pos _ _ _ _ _ _ q1338 rfl rfl rfl false _ q1343 q924
                            have q1345 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q541 q573)
                            have q1346 := Oom.fuse_right _ _ _ _ _ _ q511 q425 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                            have q1347 := Oom.fuse_cancel _ _ _ _ _ _ q1346 q493 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1348 := Oom.fuse_both _ _ _ _ _ _ q1347 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q1349 := Oom.fuse_pos _ _ _ _ _ _ q1348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1344 q1345
                            have q1350 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q625 q635)
                            have q1351 := Oom.fuse_right _ _ _ _ _ _ q129 q493 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                            have q1352 := Oom.fuse_cancel _ _ _ _ _ _ q1351 q575 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1353 := Oom.fuse_both _ _ _ _ _ _ q1352 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q1354 := Oom.fuse_pos _ _ _ _ _ _ q1353 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1349 q1350
                            have q1355 := Oom.fuse_right _ _ _ _ _ _ q129 q575 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1356 := Oom.fuse_cancel _ _ _ _ _ _ q1355 q1322 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1357 := Oom.fuse_both _ _ _ _ _ _ q1356 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1358 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.h :))
                            have q1359 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1322 (Oom.dot (Int.negSucc 0) q575 Oom.dotZ))) q1358
                            have q1360 := Oom.fuse_pos _ _ _ _ _ _ q1357 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1354 q1359
                            have q1361 := Oom.FM.Forward.constImp (Oom.Miss false q1299) _ q1360
                            have q1362 := Oom.fuse_cancel _ _ _ _ _ _ q657 (Oom.L c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1363 := Oom.fuse_both _ _ _ _ _ _ q1362 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1364 := Oom.fuse_pos _ _ _ _ _ _ q388 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q957
                            have q1365 := Oom.fuse_pos _ _ _ _ _ _ q447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1364 q924
                            have q1366 := Oom.fuse_pos _ _ _ _ _ _ q1363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1365 q728
                            have q1367 := Oom.FM.Forward.constImp (Oom.Miss false q1299) _ q1366
                            have q1368 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1298 (Oom.dot (Int.negSucc 0) q1322 q682)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                              (Int.negSucc 0) q1322 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q682)) _ q1321 q1333 q1361 q1367
                            let q1370 := Oom.dot (Int.negSucc 0) Oom.dotU q1250
                            let q1371 := Oom.L (c.s ^ 4)
                            let q1372 := Oom.dot (Int.ofNat 1) q1371 q1301
                            let q1373 := Oom.dot (Int.negSucc 0) Oom.dotU q1372
                            let q1374 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1371 (Oom.dot (Int.negSucc 0) q1298 q1250))
                            let q1375 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1371 (Oom.dot (Int.negSucc 0) q1298 q1252))
                            let q1376 := Oom.dot (Int.negSucc 10000000000000000000000000000000000000000000) Oom.dotU q1252
                            let q1378 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1371 Oom.dotZ)
                            have q1389 := Oom.fuse_left _ _ _ _ _ _ q112 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1390 := Oom.fuse_cancel _ _ _ _ _ _ q1389 q1298 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1391 := Oom.fuse_cancel _ _ _ _ _ _ q1390 q1371 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1392 := Oom.fuse_both _ _ _ _ _ _ q1391 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1394 := Oom.fuse_left _ _ _ _ _ _ q112 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1395 := Oom.fuse_left _ _ _ _ _ _ q1394 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1396 := Oom.fuse_cancel _ _ _ _ _ _ q1395 q1298 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1397 := Oom.fuse_cancel _ _ _ _ _ _ q1396 q1371 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1398 := Oom.fuse_both _ _ _ _ _ _ q1397 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) rfl
                            have q1404 := Oom.fuse_left _ _ _ _ _ _ q129 q223 (Int.ofNat 4) (Int.ofNat 4) rfl
                            have q1405 := Oom.fuse_right _ _ _ _ _ _ q1404 q1298 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1406 := Oom.fuse_cancel _ _ _ _ _ _ q1405 q1371 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1407 := Oom.fuse_both _ _ _ _ _ _ q1406 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q1409 := Oom.fuse_right _ _ _ _ _ _ q129 q1298 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1410 := Oom.fuse_cancel _ _ _ _ _ _ q1409 q1371 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1411 := Oom.fuse_both _ _ _ _ _ _ q1410 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
                            have q1414 := fun (q1369 : Oom.Miss false q1164 → Oom.Miss false q1370 → Oom.Miss false q1373 → Oom.Miss false q1221 → Oom.Miss false q1374 → Oom.Miss false q1375 → Oom.Miss false q1084 → Oom.Miss true q1255 → Oom.Miss true q1376 → False)
                              (q1377 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1371 (Oom.dot (Int.ofNat 4) q223 Oom.dotZ))) → Oom.Miss false q1378 → False) (q1379 : Oom.Miss false q1164)
                              (q1380 : Oom.Miss true q1251) (q1381 : Oom.Miss false q1221) (q1382 : Oom.Miss true q1253) (q1383 : Oom.Miss false q1084) (q1384 : Oom.Miss true q1255) (q1385 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                              (Oom.dot (Int.negSucc 0) q1298 (Oom.dot (Int.ofNat 4) q223 Oom.dotZ)))) (q1386 : Oom.Miss false (Oom.dot (Int.negSucc 1) Oom.dotU q1301)) => have q1388 := (Oom.weaken false true (Int.negSucc 0)
                              (Int.ofNat 0) q1250 rfl q1380 :); have q1400 := (Oom.weaken true true (Int.negSucc 10000000000000000000000000000000000000000000) (Int.ofNat 0) q1252 rfl q1382 :); have q1402 := (fun
                              (q1387 : Oom.Miss false q1373) => have q1393 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) q1374 q1373 q1251 q1392 rfl rfl rfl false false q1380 q1387 :); have q1399 := (Oom.fuse_neg
                              (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) q1375 q1373 q1253 q1398 rfl rfl rfl false false q1382 q1387 :); (q1369 q1379 q1388 q1387 q1381 q1393 q1399 q1383 q1384 q1400 :) :); have q1413 := (fun
                              (q1403 : Oom.Holds false q1373) => have q1408 := (Oom.fuse_pos _ _ _ _ _ _ q1407 rfl rfl rfl false _ q1385 q1403 :); have q1412 := (Oom.fuse_pos _ _ _ _ _ _ q1411 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) false _ q1386 q1403 :); (q1377 q1408 q1412 :) :); (Oom.pivot _ _ q1402 q1413 :)
                            let q1416 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1371 (Oom.dot (Int.negSucc 3) q223 Oom.dotZ))
                            have q1430 := Oom.fuse_right _ _ _ _ _ _ q129 q223 (Int.negSucc 3) (Int.negSucc 3) rfl
                            have q1431 := Oom.fuse_cancel _ _ _ _ _ _ q1430 q1371 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1432 := Oom.fuse_both _ _ _ _ _ _ q1431 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1436 := fun (q1415 : Oom.Miss false q1416 → False)
                              (q1417 : Oom.Miss false q1378 → Oom.Miss false q1370 → Oom.Miss false q1373 → Oom.Miss false q1221 → Oom.Miss false q1374 → Oom.Miss false q1375 → Oom.Miss false q1084 → Oom.Miss true q1255 → Oom.Miss true q1376 → False)
                              (q1418 : Oom.Miss false q1164) (q1419 : Oom.Miss false q1370) (q1420 : Oom.Miss false q1373) (q1421 : Oom.Miss false q1221) (q1422 : Oom.Miss false q1374) (q1423 : Oom.Miss false q1375)
                              (q1424 : Oom.Miss false q1084) (q1425 : Oom.Miss true q1255) (q1426 : Oom.Miss true q1376) => have q1428 := (fun (q1427 : Oom.Miss false q1416) => q1415 q1427 :); have q1435 := (fun
                              (q1429 : Oom.Holds false q1416) => have q1433 := (Oom.fuse_pos _ _ _ _ _ _ q1432 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1418 q1429 :);
                              (q1417 q1433 q1419 q1420 q1421 q1422 q1423 q1424 q1425 q1426 :) :); (Oom.pivot _ _ q1428 q1435 :)
                            have q1437 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                            let q1439 := Oom.L (2 ^ c.h * c.h / c.s ^ 4)
                            let q1440 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1439 q1372)
                            let q1442 := Oom.dot (Int.negSucc 0) q1439 Oom.dotZ
                            let q1443 := Oom.dot (Int.negSucc 0) Oom.dotU q1442
                            let q1444 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1439 q1250)
                            let q1445 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1439 q1252)
                            have q1458 := Oom.fuse_right _ _ _ _ _ _ q1409 q1371 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1459 := Oom.fuse_cancel _ _ _ _ _ _ q1458 q1439 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1460 := Oom.fuse_both _ _ _ _ _ _ q1459 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1462 := Oom.fuse_left _ _ _ _ _ _ q129 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1463 := Oom.fuse_right _ _ _ _ _ _ q1462 q1298 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1464 := Oom.fuse_right _ _ _ _ _ _ q1463 q1371 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1465 := Oom.fuse_cancel _ _ _ _ _ _ q1464 q1439 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1466 := Oom.fuse_both _ _ _ _ _ _ q1465 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1468 := Oom.fuse_left _ _ _ _ _ _ q1234 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1469 := Oom.fuse_right _ _ _ _ _ _ q1468 q1298 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1470 := Oom.fuse_right _ _ _ _ _ _ q1469 q1371 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1471 := Oom.fuse_cancel _ _ _ _ _ _ q1470 q1439 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1472 := Oom.fuse_both _ _ _ _ _ _ q1471 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1476 := fun (q1438 : Oom.Miss false q1440 → Oom.Miss false q1378 → False)
                              (q1441 : Oom.Miss false q1370 → Oom.Miss false q1443 → Oom.Miss false q1221 → Oom.Miss false q1444 → Oom.Miss false q1445 → Oom.Miss false q1084 → Oom.Miss true q1255 → Oom.Miss true q1376 → False)
                              (q1446 : Oom.Miss false q1378) (q1447 : Oom.Miss false q1370) (q1448 : Oom.Miss false q1373) (q1449 : Oom.Miss false q1221) (q1450 : Oom.Miss false q1374) (q1451 : Oom.Miss false q1375)
                              (q1452 : Oom.Miss false q1084) (q1453 : Oom.Miss true q1255) (q1454 : Oom.Miss true q1376) => have q1456 := (fun (q1455 : Oom.Miss false q1440) => q1438 q1455 q1446 :); have q1475 := (fun
                              (q1457 : Oom.Holds false q1440) => have q1461 := (Oom.fuse_pos _ _ _ _ _ _ q1460 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1448 q1457 :);
                              have q1467 := (Oom.fuse_pos _ _ _ _ _ _ q1466 rfl rfl rfl false _ q1450 q1457 :); have q1473 := (Oom.fuse_pos _ _ _ _ _ _ q1472 rfl rfl rfl false _ q1451 q1457 :);
                              (q1441 q1447 q1461 q1449 q1467 q1473 q1452 q1453 q1454 :) :); (Oom.pivot _ _ q1456 q1475 :)
                            have q1479 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                            have q1480 := Oom.binary_eq _ _ (@Level.d_pow c l) (Binary.pow l.dBits q1479)
                            have q1481 := Binary.mul (Binary.pow c.h q1479) (Oom.binary_eq _ _ (Oom.eq_bwd _ _ d) q1480)
                            have q1482 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q1479)
                            have q1484 := fun (q1477 : Oom.Miss false q1440) (q1478 : Oom.Miss false q1378) => Oom.Laws.L_div_exact _ _ _ rfl q1481 (Binary.pow 4 q1482) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1439 _ q1372 _
                              (@Oom.Order.step _ _ q1298 q1371 _ q1301 rfl) rfl) q1477) q1478
                            let q1486 := Oom.L c.P
                            let q1487 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1486 q1442)
                            let q1489 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1486 Oom.dotZ)
                            let q1490 := Oom.dot (Int.negSucc 0) q1486 q1250
                            let q1491 := Oom.dot (Int.negSucc 0) Oom.dotU q1490
                            let q1492 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1486 q1252)
                            have q1504 := Oom.fuse_right _ _ _ _ _ _ q129 q1439 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1505 := Oom.fuse_cancel _ _ _ _ _ _ q1504 q1486 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1506 := Oom.fuse_both _ _ _ _ _ _ q1505 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1508 := Oom.fuse_right _ _ _ _ _ _ q1462 q1439 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1509 := Oom.fuse_cancel _ _ _ _ _ _ q1508 q1486 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1510 := Oom.fuse_both _ _ _ _ _ _ q1509 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q1512 := Oom.fuse_right _ _ _ _ _ _ q1468 q1439 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1513 := Oom.fuse_cancel _ _ _ _ _ _ q1512 q1486 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1514 := Oom.fuse_both _ _ _ _ _ _ q1513 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q1518 := fun (q1485 : Oom.Miss false q1487 → False)
                              (q1488 : Oom.Miss false q1370 → Oom.Miss false q1489 → Oom.Miss false q1221 → Oom.Miss false q1491 → Oom.Miss false q1492 → Oom.Miss false q1084 → Oom.Miss true q1255 → Oom.Miss true q1376 → False)
                              (q1493 : Oom.Miss false q1370) (q1494 : Oom.Miss false q1443) (q1495 : Oom.Miss false q1221) (q1496 : Oom.Miss false q1444) (q1497 : Oom.Miss false q1445) (q1498 : Oom.Miss false q1084)
                              (q1499 : Oom.Miss true q1255) (q1500 : Oom.Miss true q1376) => have q1502 := (fun (q1501 : Oom.Miss false q1487) => q1485 q1501 :); have q1517 := (fun (q1503 : Oom.Holds false q1487) =>
                              have q1507 := (Oom.fuse_pos _ _ _ _ _ _ q1506 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1494 q1503 :); have q1511 := (Oom.fuse_pos _ _ _ _ _ _ q1510 (@Eq.refl Bool true)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1496 q1503 :); have q1515 := (Oom.fuse_pos _ _ _ _ _ _ q1514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1497 q1503 :);
                              (q1488 q1493 q1507 q1495 q1511 q1515 q1498 q1499 q1500 :) :); (Oom.pivot _ _ q1502 q1517 :)
                            have q1521 := fun (q1519 : Oom.Miss false q1487) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Scale.P_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1439 q1486 _ q1442 rfl) q1519)
                            let q1523 := Oom.L (l.t * c.P)
                            let q1524 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1523 q1490)
                            let q1526 := Oom.dot (Int.negSucc 0) q1523 Oom.dotZ
                            let q1527 := Oom.dot (Int.negSucc 0) Oom.dotU q1526
                            let q1528 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1523 q1183)
                            let q1529 := Oom.dot (Int.ofNat 1) q1486 q1184
                            let q1530 := Oom.dot (Int.negSucc 0) q1523 q1529
                            let q1531 := Oom.dot (Int.ofNat 1) q1486 q1183
                            let q1532 := Oom.dot (Int.negSucc 0) q1523 q1531
                            have q1544 := Oom.fuse_right _ _ _ _ _ _ q129 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1545 := Oom.fuse_right _ _ _ _ _ _ q1544 q1486 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1546 := Oom.fuse_cancel _ _ _ _ _ _ q1545 q1523 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1547 := Oom.fuse_both _ _ _ _ _ _ q1546 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1549 := Oom.fuse_right _ _ _ _ _ _ q1234 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1550 := Oom.fuse_right _ _ _ _ _ _ q1549 q1486 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1551 := Oom.fuse_cancel _ _ _ _ _ _ q1550 q1523 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1552 := Oom.fuse_both _ _ _ _ _ _ q1551 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q1554 := Oom.fuse_right _ _ _ _ _ _ q1239 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1555 := Oom.fuse_cancel _ _ _ _ _ _ q1554 q1486 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1556 := Oom.fuse_cancel _ _ _ _ _ _ q1555 q1523 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1557 := Oom.fuse_both _ _ _ _ _ _ q1556 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999999) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999) rfl
                            have q1559 := Oom.fuse_cancel _ _ _ _ _ _ q1549 q1486 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1560 := Oom.fuse_cancel _ _ _ _ _ _ q1559 q1523 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1561 := Oom.fuse_both _ _ _ _ _ _ q1560 Oom.dotU (Int.negSucc 10000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 10000000000000000000000000000000000000000000) rfl
                            have q1564 := fun (q1522 : Oom.Miss false q1524 → Oom.Miss false q1370 → Oom.Miss false q1489 → False)
                              (q1525 : Oom.Miss false q1221 → Oom.Miss false q1527 → Oom.Miss false q1528 → Oom.Miss false q1084 → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1530) → Oom.Miss true (Oom.dot (Int.negSucc 10000000000000000000000000000000000000000000) Oom.dotU q1532) → False)
                              (q1533 : Oom.Miss false q1370) (q1534 : Oom.Miss false q1489) (q1535 : Oom.Miss false q1221) (q1536 : Oom.Miss false q1491) (q1537 : Oom.Miss false q1492) (q1538 : Oom.Miss false q1084)
                              (q1539 : Oom.Miss true q1255) (q1540 : Oom.Miss true q1376) => have q1542 := (fun (q1541 : Oom.Miss false q1524) => q1522 q1541 q1533 q1534 :); have q1563 := (fun (q1543 : Oom.Holds false q1524) =>
                              have q1548 := (Oom.fuse_pos _ _ _ _ _ _ q1547 rfl rfl rfl false _ q1536 q1543 :); have q1553 := (Oom.fuse_pos _ _ _ _ _ _ q1552 rfl rfl rfl false _ q1537 q1543 :);
                              have q1558 := (Oom.fuse_pos _ _ _ _ _ _ q1557 rfl rfl rfl true _ q1539 q1543 :); have q1562 := (Oom.fuse_pos _ _ _ _ _ _ q1561 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) true _ q1540 q1543 :); (q1525 q1535 q1548 q1553 q1538 q1558 q1562 :) :); (Oom.pivot _ _ q1542 q1563 :)
                            have q1569 := fun (q1565 : Oom.Miss false q1524) (q1566 : Oom.Miss false q1370) (q1567 : Oom.Miss false q1489) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1523 _ q1490 _
                              (@Oom.Order.step _ _ q1247 q1486 _ q1250 rfl) rfl) q1565) q1566 q1567
                            let q1571 := Oom.L (Level.B l)
                            let q1572 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1571 q1526)
                            let q1574 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1571 Oom.dotZ)
                            let q1575 := Oom.dot (Int.negSucc 0) q1571 q1183
                            let q1576 := Oom.dot (Int.negSucc 0) Oom.dotU q1575
                            let q1577 := Oom.dot (Int.negSucc 0) q1571 q1529
                            let q1578 := Oom.dot (Int.negSucc 0) q1571 q1531
                            have q1588 := Oom.fuse_right _ _ _ _ _ _ q129 q1523 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1589 := Oom.fuse_cancel _ _ _ _ _ _ q1588 q1571 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1590 := Oom.fuse_both _ _ _ _ _ _ q1589 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1592 := Oom.fuse_right _ _ _ _ _ _ q1234 q1523 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1593 := Oom.fuse_cancel _ _ _ _ _ _ q1592 q1571 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1594 := Oom.fuse_both _ _ _ _ _ _ q1593 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q1596 := Oom.fuse_left _ _ _ _ _ _ q1239 q1486 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1597 := Oom.fuse_right _ _ _ _ _ _ q1596 q1523 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1598 := Oom.fuse_cancel _ _ _ _ _ _ q1597 q1571 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1599 := Oom.fuse_both _ _ _ _ _ _ q1598 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999999) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999) rfl
                            have q1601 := Oom.fuse_left _ _ _ _ _ _ q1234 q1486 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1602 := Oom.fuse_right _ _ _ _ _ _ q1601 q1523 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1603 := Oom.fuse_cancel _ _ _ _ _ _ q1602 q1571 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1604 := Oom.fuse_both _ _ _ _ _ _ q1603 Oom.dotU (Int.negSucc 10000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 10000000000000000000000000000000000000000000) rfl
                            have q1607 := fun (q1570 : Oom.Miss false q1572 → False) (q1573 : Oom.Miss false q1221 → Oom.Miss false q1574 → Oom.Miss false q1576 → Oom.Miss false q1084 → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1577) → Oom.Miss true (Oom.dot (Int.negSucc 10000000000000000000000000000000000000000000) Oom.dotU q1578) → False)
                              (q1579 : Oom.Miss false q1221) (q1580 : Oom.Miss false q1527) (q1581 : Oom.Miss false q1528) (q1582 : Oom.Miss false q1084) (q1583 : Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1530)) (q1584 : Oom.Miss true (Oom.dot (Int.negSucc 10000000000000000000000000000000000000000000) Oom.dotU q1532)) => have q1586 := (fun
                              (q1585 : Oom.Miss false q1572) => q1570 q1585 :); have q1606 := (fun (q1587 : Oom.Holds false q1572) => have q1591 := (Oom.fuse_pos _ _ _ _ _ _ q1590 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) false _ q1580 q1587 :); have q1595 := (Oom.fuse_pos _ _ _ _ _ _ q1594 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1581 q1587 :);
                              have q1600 := (Oom.fuse_pos _ _ _ _ _ _ q1599 rfl rfl rfl true _ q1583 q1587 :); have q1605 := (Oom.fuse_pos _ _ _ _ _ _ q1604 rfl rfl rfl true _ q1584 q1587 :);
                              (q1573 q1579 q1591 q1595 q1582 q1600 q1605 :) :); (Oom.pivot _ _ q1586 q1606 :)
                            have q1610 := fun (q1608 : Oom.Miss false q1572) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ (Level.B l) (@Eq.refl ℕ (l.t * c.P))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1523 q1571 _ q1526 rfl) q1608)
                            let q1612 := Oom.L (l.G * Level.B l)
                            let q1613 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1612 q1575)
                            let q1615 := Oom.dot (Int.negSucc 0) q1612 Oom.dotZ
                            let q1616 := Oom.dot (Int.negSucc 0) Oom.dotU q1615
                            let q1617 := Oom.dot (Int.ofNat 1) q1486 (Oom.dot (Int.ofNat 128) q223 Oom.dotZ)
                            let q1618 := Oom.dot (Int.negSucc 0) q1612 q1617
                            let q1619 := Oom.dot (Int.ofNat 1) q1486 Oom.dotZ
                            let q1620 := Oom.dot (Int.negSucc 0) q1612 q1619
                            have q1630 := Oom.fuse_right _ _ _ _ _ _ q129 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1631 := Oom.fuse_right _ _ _ _ _ _ q1630 q1571 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1632 := Oom.fuse_cancel _ _ _ _ _ _ q1631 q1612 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1633 := Oom.fuse_both _ _ _ _ _ _ q1632 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1635 := Oom.fuse_right _ _ _ _ _ _ q1238 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1636 := Oom.fuse_left _ _ _ _ _ _ q1635 q1486 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1637 := Oom.fuse_right _ _ _ _ _ _ q1636 q1571 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1638 := Oom.fuse_cancel _ _ _ _ _ _ q1637 q1612 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1639 := Oom.fuse_both _ _ _ _ _ _ q1638 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999999) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999) rfl
                            have q1641 := Oom.fuse_left _ _ _ _ _ _ q1630 q1486 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1642 := Oom.fuse_right _ _ _ _ _ _ q1641 q1571 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1643 := Oom.fuse_cancel _ _ _ _ _ _ q1642 q1612 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1644 := Oom.fuse_both _ _ _ _ _ _ q1643 Oom.dotU (Int.negSucc 10000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 10000000000000000000000000000000000000000000) rfl
                            have q1647 := fun (q1611 : Oom.Miss false q1613 → Oom.Miss false q1221 → Oom.Miss false q1574 → False) (q1614 : Oom.Miss false q1616 → Oom.Miss false q1084 → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1618) → Oom.Miss true (Oom.dot (Int.negSucc 10000000000000000000000000000000000000000000) Oom.dotU q1620) → False)
                              (q1621 : Oom.Miss false q1221) (q1622 : Oom.Miss false q1574) (q1623 : Oom.Miss false q1576) (q1624 : Oom.Miss false q1084) (q1625 : Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1577)) (q1626 : Oom.Miss true (Oom.dot (Int.negSucc 10000000000000000000000000000000000000000000) Oom.dotU q1578)) => have q1628 := (fun
                              (q1627 : Oom.Miss false q1613) => q1611 q1627 q1621 q1622 :); have q1646 := (fun (q1629 : Oom.Holds false q1613) => have q1634 := (Oom.fuse_pos _ _ _ _ _ _ q1633 rfl rfl rfl false _ q1623 q1629 :);
                              have q1640 := (Oom.fuse_pos _ _ _ _ _ _ q1639 rfl rfl rfl true _ q1625 q1629 :); have q1645 := (Oom.fuse_pos _ _ _ _ _ _ q1644 rfl rfl rfl true _ q1626 q1629 :); (q1614 q1634 q1624 q1640 q1645 :) :);
                              (Oom.pivot _ _ q1628 q1646 :)
                            have q1652 := fun (q1648 : Oom.Miss false q1613) (q1649 : Oom.Miss false q1221) (q1650 : Oom.Miss false q1574) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1612 _ q1575 _
                              (@Oom.Order.step _ _ q256 q1571 _ q1183 rfl) rfl) q1648) q1649 q1650
                            let q1654 := Oom.L (Level.volume l)
                            let q1655 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1654 q1615)
                            let q1657 := Oom.dot (Int.negSucc 0) q1654 Oom.dotZ
                            let q1658 := Oom.dot (Int.negSucc 0) Oom.dotU q1657
                            let q1659 := Oom.dot (Int.negSucc 0) q1654 q1617
                            let q1660 := Oom.dot (Int.negSucc 0) q1654 q1619
                            have q1668 := Oom.fuse_right _ _ _ _ _ _ q129 q1612 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1669 := Oom.fuse_cancel _ _ _ _ _ _ q1668 q1654 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1670 := Oom.fuse_both _ _ _ _ _ _ q1669 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1672 := Oom.fuse_left _ _ _ _ _ _ q1238 q1486 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1673 := Oom.fuse_right _ _ _ _ _ _ q1672 q1612 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1674 := Oom.fuse_cancel _ _ _ _ _ _ q1673 q1654 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1675 := Oom.fuse_both _ _ _ _ _ _ q1674 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999999) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999) rfl
                            have q1677 := Oom.fuse_left _ _ _ _ _ _ q129 q1486 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1678 := Oom.fuse_right _ _ _ _ _ _ q1677 q1612 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1679 := Oom.fuse_cancel _ _ _ _ _ _ q1678 q1654 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1680 := Oom.fuse_both _ _ _ _ _ _ q1679 Oom.dotU (Int.negSucc 10000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 10000000000000000000000000000000000000000000) rfl
                            have q1683 := fun (q1653 : Oom.Miss false q1655 → False) (q1656 : Oom.Miss false q1658 → Oom.Miss false q1084 → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1659) → Oom.Miss true (Oom.dot (Int.negSucc 10000000000000000000000000000000000000000000) Oom.dotU q1660) → False)
                              (q1661 : Oom.Miss false q1616) (q1662 : Oom.Miss false q1084) (q1663 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1618)) (q1664 : Oom.Miss true (Oom.dot
                              (Int.negSucc 10000000000000000000000000000000000000000000) Oom.dotU q1620)) => have q1666 := (fun (q1665 : Oom.Miss false q1655) => q1653 q1665 :); have q1682 := (fun (q1667 : Oom.Holds false q1655) =>
                              have q1671 := (Oom.fuse_pos _ _ _ _ _ _ q1670 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1661 q1667 :);
                              have q1676 := (Oom.fuse_pos _ _ _ _ _ _ q1675 rfl rfl rfl true _ q1663 q1667 :); have q1681 := (Oom.fuse_pos _ _ _ _ _ _ q1680 rfl rfl rfl true _ q1664 q1667 :); (q1656 q1671 q1662 q1676 q1681 :) :);
                              (Oom.pivot _ _ q1666 q1682 :)
                            have q1685 := Oom.eq_le _ (Level.volume l) (@Eq.refl ℕ (l.G * Level.B l))
                            have q1687 := fun (q1684 : Oom.Miss false q1655) => Oom.Laws.L_leRow _ _ q1685 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1612 q1654 _ q1615 rfl) q1684)
                            let q1689 := Oom.L (c.r0 ^ shield 10000000)
                            let q1690 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q1689 Oom.dotZ)
                            let q1692 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1689 Oom.dotZ)
                            let q1693 := Oom.dot (Int.negSucc 0) q1689 q1657
                            let q1694 := Oom.dot (Int.negSucc 0) q1689 q1659
                            let q1695 := Oom.dot (Int.negSucc 0) q1689 q1660
                            have q1703 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000001)
                            have q1704 := Oom.fuse_cancel _ _ _ _ _ _ q1703 q1689 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1705 := Oom.fuse_both _ _ _ _ _ _ q1704 Oom.dotU (Int.negSucc 0) (Int.negSucc 9999999999999999999999999999999999999999999) (Int.negSucc 0) rfl
                            have q1708 := Oom.fuse_left _ _ _ _ _ _ q129 q1654 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1709 := Oom.fuse_cancel _ _ _ _ _ _ q1708 q1689 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1710 := Oom.fuse_both _ _ _ _ _ _ q1709 Oom.dotU (Int.negSucc 0) (Int.negSucc 9999999999999999999999999999999999999999999) (Int.negSucc 10000000000000000000000000000000000000000000) rfl
                            have q1712 := Oom.fuse_left _ _ _ _ _ _ q1672 q1654 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1713 := Oom.fuse_cancel _ _ _ _ _ _ q1712 q1689 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1714 := Oom.fuse_both _ _ _ _ _ _ q1713 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999) rfl
                            have q1716 := Oom.fuse_left _ _ _ _ _ _ q1677 q1654 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1717 := Oom.fuse_cancel _ _ _ _ _ _ q1716 q1689 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1718 := Oom.fuse_both _ _ _ _ _ _ q1717 Oom.dotU (Int.negSucc 0) (Int.negSucc 9999999999999999999999999999999999999999999) (Int.negSucc 10000000000000000000000000000000000000000000) rfl
                            have q1721 := fun (q1688 : Oom.Miss false q1690 → False) (q1691 : Oom.Miss false q1658 → Oom.Miss false q1692 → Oom.Miss false q1084 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q1693) → Oom.Miss true
                              (Oom.dot (Int.ofNat 0) Oom.dotU q1694) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q1695) → False) (q1696 : Oom.Miss false q1658) (q1697 : Oom.Miss false q1084) (q1698 : Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1659)) (q1699 : Oom.Miss true (Oom.dot (Int.negSucc 10000000000000000000000000000000000000000000) Oom.dotU q1660)) => have q1701 := (fun
                              (q1700 : Oom.Miss false q1690) => q1688 q1700 :); have q1707 := (Oom.weaken true false (Int.negSucc 10000000000000000000000000000000000000000000) (Int.negSucc 0) q1657 rfl q1696 :); have q1720 := (fun
                              (q1702 : Oom.Holds false q1690) => have q1706 := (Oom.fuse_pos _ _ _ _ _ _ q1705 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1702 :);
                              have q1711 := (Oom.fuse_pos _ _ _ _ _ _ q1710 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1707 q1702 :); have q1715 := (Oom.fuse_pos _ _ _ _ _ _ q1714 (@Eq.refl Bool true)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1698 q1702 :); have q1719 := (Oom.fuse_pos _ _ _ _ _ _ q1718 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1699 q1702 :);
                              (q1691 q1696 q1706 q1697 q1711 q1715 q1719 :) :); (Oom.pivot _ _ q1701 q1720 :)
                            have q1722 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 10000000 :)) _ (shield_eq 10000000) (@Eq.refl Bool true)
                            have q1723 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000000)
                            have q1724 := Oom.fuse_left _ _ _ _ _ _ q1723 (Oom.L c.r0) (Int.negSucc 9999999) (Int.negSucc 0) rfl
                            have q1725 := Oom.fuse_cancel _ _ _ _ _ _ q1724 q1689 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1726 := Oom.fuse_both _ _ _ _ _ _ q1725 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                            have q1727 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.L c.r0) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1728 := Oom.fuse_both _ _ _ _ _ _ q1727 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            have q1731 := fun (q1729 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r0) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                              (Oom.eq_bwd _ _ (Scale.r0_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1729)
                            have q1732 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
                            have q1733 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.V c.R0) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1734 := Oom.fuse_cancel _ _ _ _ _ _ q1733 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1735 := Oom.fuse_both _ _ _ _ _ _ q1734 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                            have q1736 := Oom.fuse_neg _ _ _ _ _ _ q1735 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q166
                            have q1737 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R0)) (Oom.dot (Int.negSucc 0) (Oom.V c.R0) Oom.dotZ))) :) _ q1732 q1736
                            have q1738 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.L (2 ^ c.R0) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1739 := Oom.fuse_both _ _ _ _ _ _ q1738 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            have q1740 := Oom.fuse_pos _ _ _ _ _ _ q1739 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1737)
                            have q1741 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L (2 ^ c.R0) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1742 := Oom.fuse_cancel _ _ _ _ _ _ q1741 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1743 := Oom.fuse_both _ _ _ _ _ _ q1742 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q154
                            have q1744 := Oom.fuse_neg _ _ _ _ _ _ q1743 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1740
                            have q1745 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1731 q1744)
                            have q1746 := Oom.fuse_pos _ _ _ _ _ _ q1728 rfl rfl rfl true _ Oom.miss_zero q1745
                            have q1747 := Oom.fuse_neg _ _ _ _ _ _ q1726 rfl rfl rfl false false q1746
                            have q1748 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1689 (Oom.dot (Int.negSucc 9999999) (Oom.L c.r0) Oom.dotZ)))) _ q1722 q1747
                            let q1750 := Oom.L (Level.volume l * c.r0 ^ shield 10000000)
                            let q1751 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1750 q1693)
                            let q1753 := Oom.dot (Int.negSucc 0) q1750 Oom.dotZ
                            let q1754 := Oom.dot (Int.negSucc 0) q1750 q1617
                            let q1755 := Oom.dot (Int.negSucc 0) q1750 q1619
                            have q1765 := Oom.fuse_right _ _ _ _ _ _ q129 q1654 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1766 := Oom.fuse_right _ _ _ _ _ _ q1765 q1689 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1767 := Oom.fuse_cancel _ _ _ _ _ _ q1766 q1750 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1768 := Oom.fuse_both _ _ _ _ _ _ q1767 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1770 := Oom.fuse_right _ _ _ _ _ _ q1672 q1654 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1771 := Oom.fuse_right _ _ _ _ _ _ q1770 q1689 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1772 := Oom.fuse_cancel _ _ _ _ _ _ q1771 q1750 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1773 := Oom.fuse_both _ _ _ _ _ _ q1772 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1775 := Oom.fuse_right _ _ _ _ _ _ q1677 q1654 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1776 := Oom.fuse_right _ _ _ _ _ _ q1775 q1689 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1777 := Oom.fuse_cancel _ _ _ _ _ _ q1776 q1750 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1778 := Oom.fuse_both _ _ _ _ _ _ q1777 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1781 := fun (q1749 : Oom.Miss false q1751 → Oom.Miss false q1658 → Oom.Miss false q1692 → False) (q1752 : Oom.Miss false q1084 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q1753) → Oom.Miss true
                              (Oom.dot (Int.ofNat 0) Oom.dotU q1754) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q1755) → False) (q1756 : Oom.Miss false q1658) (q1757 : Oom.Miss false q1692) (q1758 : Oom.Miss false q1084)
                              (q1759 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q1693)) (q1760 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1694)) (q1761 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q1695)) =>
                              have q1763 := (fun (q1762 : Oom.Miss false q1751) => q1749 q1762 q1756 q1757 :); have q1780 := (fun (q1764 : Oom.Holds false q1751) =>
                              have q1769 := (Oom.fuse_pos _ _ _ _ _ _ q1768 rfl rfl rfl true _ q1759 q1764 :); have q1774 := (Oom.fuse_pos _ _ _ _ _ _ q1773 rfl rfl rfl true _ q1760 q1764 :);
                              have q1779 := (Oom.fuse_pos _ _ _ _ _ _ q1778 rfl rfl rfl true _ q1761 q1764 :); (q1752 q1758 q1769 q1774 q1779 :) :); (Oom.pivot _ _ q1763 q1780 :)
                            have q1786 := fun (q1782 : Oom.Miss false q1751) (q1783 : Oom.Miss false q1658) (q1784 : Oom.Miss false q1692) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1750 _ q1693 _
                              (@Oom.Order.step _ _ q1654 q1689 _ q1657 rfl) rfl) q1782) q1783 q1784
                            let q1788 := Oom.L (Level.mass l)
                            let q1789 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1788 q1753)
                            let q1791 := Oom.dot (Int.negSucc 0) q1788 Oom.dotZ
                            let q1792 := Oom.dot (Int.negSucc 0) Oom.dotU q1791
                            let q1793 := Oom.dot (Int.negSucc 0) q1788 q1617
                            let q1794 := Oom.dot (Int.ofNat 0) Oom.dotU q1793
                            let q1795 := Oom.dot (Int.negSucc 0) q1788 q1619
                            let q1796 := Oom.dot (Int.negSucc 0) Oom.dotU q1795
                            have q1804 := Oom.fuse_right _ _ _ _ _ _ q129 q1750 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1805 := Oom.fuse_cancel _ _ _ _ _ _ q1804 q1788 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1806 := Oom.fuse_both _ _ _ _ _ _ q1805 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1808 := Oom.fuse_right _ _ _ _ _ _ q1672 q1750 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1809 := Oom.fuse_cancel _ _ _ _ _ _ q1808 q1788 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1810 := Oom.fuse_both _ _ _ _ _ _ q1809 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1812 := Oom.fuse_right _ _ _ _ _ _ q1677 q1750 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1813 := Oom.fuse_cancel _ _ _ _ _ _ q1812 q1788 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1814 := Oom.fuse_both _ _ _ _ _ _ q1813 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1817 := fun (q1787 : Oom.Miss false q1789 → False) (q1790 : Oom.Miss false q1084 → Oom.Miss true q1792 → Oom.Miss true q1794 → Oom.Miss true q1796 → False) (q1797 : Oom.Miss false q1084)
                              (q1798 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q1753)) (q1799 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1754)) (q1800 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q1755)) =>
                              have q1802 := (fun (q1801 : Oom.Miss false q1789) => q1787 q1801 :); have q1816 := (fun (q1803 : Oom.Holds false q1789) => have q1807 := (Oom.fuse_pos _ _ _ _ _ _ q1806 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) true _ q1798 q1803 :); have q1811 := (Oom.fuse_pos _ _ _ _ _ _ q1810 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1799 q1803 :);
                              have q1815 := (Oom.fuse_pos _ _ _ _ _ _ q1814 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1800 q1803 :); (q1790 q1797 q1807 q1811 q1815 :) :); (Oom.pivot _ _ q1802 q1816 :)
                            have q1820 := fun (q1818 : Oom.Miss false q1789) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1750 q1788 _ q1753 rfl) q1818)
                            let q1822 := Oom.L (Nat.card (Fin m))
                            let q1823 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1822 (Oom.dot (Int.ofNat 1) (Oom.L m) Oom.dotZ))
                            let q1825 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1822 Oom.dotZ)
                            have q1833 := Oom.fuse_right _ _ _ _ _ _ q129 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1834 := Oom.fuse_cancel _ _ _ _ _ _ q1833 q1822 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1835 := Oom.fuse_both _ _ _ _ _ _ q1834 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1838 := fun (q1821 : Oom.Miss false q1823 → False) (q1824 : Oom.Miss false q1825 → Oom.Miss true q1792 → Oom.Miss true q1794 → Oom.Miss true q1796 → False) (q1826 : Oom.Miss false q1084)
                              (q1827 : Oom.Miss true q1792) (q1828 : Oom.Miss true q1794) (q1829 : Oom.Miss true q1796) => have q1831 := (fun (q1830 : Oom.Miss false q1823) => q1821 q1830 :); have q1837 := (fun
                              (q1832 : Oom.Holds false q1823) => have q1836 := (Oom.fuse_pos _ _ _ _ _ _ q1835 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1826 q1832 :); (q1824 q1836 q1827 q1828 q1829 :) :);
                              (Oom.pivot _ _ q1831 q1837 :)
                            have q1839 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin m))
                            let q1842 := Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) q1791
                            let q1843 := Oom.dot (Int.negSucc 0) Oom.dotU q1842
                            let q1844 := Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) q1793
                            let q1845 := Oom.dot (Int.ofNat 0) Oom.dotU q1844
                            let q1846 := Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) q1795
                            let q1847 := Oom.dot (Int.negSucc 0) Oom.dotU q1846
                            have q1855 := Oom.fuse_left _ _ _ _ _ _ q129 q1788 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1856 := Oom.fuse_cancel _ _ _ _ _ _ q1855 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1857 := Oom.fuse_both _ _ _ _ _ _ q1856 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1859 := Oom.fuse_left _ _ _ _ _ _ q1672 q1788 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1860 := Oom.fuse_cancel _ _ _ _ _ _ q1859 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1861 := Oom.fuse_both _ _ _ _ _ _ q1860 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1863 := Oom.fuse_left _ _ _ _ _ _ q1677 q1788 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1864 := Oom.fuse_cancel _ _ _ _ _ _ q1863 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1865 := Oom.fuse_both _ _ _ _ _ _ q1864 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1868 := fun (q1840 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) Oom.dotZ)) → False)
                              (q1841 : Oom.Miss false q1825 → Oom.Miss true q1792 → Oom.Miss true q1843 → Oom.Miss true q1845 → Oom.Miss true q1847 → False) (q1848 : Oom.Miss false q1825) (q1849 : Oom.Miss true q1792)
                              (q1850 : Oom.Miss true q1794) (q1851 : Oom.Miss true q1796) => have q1853 := (fun (q1852 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) Oom.dotZ))) =>
                              q1840 q1852 :); have q1867 := (fun (q1854 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) Oom.dotZ))) =>
                              have q1858 := (Oom.fuse_pos _ _ _ _ _ _ q1857 rfl rfl rfl true _ q1849 q1854 :); have q1862 := (Oom.fuse_pos _ _ _ _ _ _ q1861 rfl rfl rfl true _ q1850 q1854 :);
                              have q1866 := (Oom.fuse_pos _ _ _ _ _ _ q1865 rfl rfl rfl true _ q1851 q1854 :); (q1841 q1848 q1849 q1858 q1862 q1866 :) :); (Oom.pivot _ _ q1853 q1867 :)
                            have q1869 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1870 := Oom.fuse_cancel _ _ _ _ _ _ q1869 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1871 := Oom.fuse_both _ _ _ _ _ _ q1870 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1872 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1873 := Oom.fuse_both _ _ _ _ _ _ q1872 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1874 := Oom.fuse_pos _ _ _ _ _ _ q1873 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                            have q1875 := Oom.fuse_neg _ _ _ _ _ _ q1871 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1874
                            have q1876 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                              (Oom.eq_le _ _ width_bool)) q1875
                            let q1878 := Oom.L (Nat.card (Fin m) * width (Call (Level.n l) (Level.w l)))
                            let q1879 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1878 Oom.dotZ)
                            let q1881 := Oom.dot (Int.ofNat 1) q1878 Oom.dotZ
                            have q1892 := fun (q1877 : Oom.Miss false q1879 → Oom.Miss false q1825 → False) (q1880 : Oom.Miss false (Oom.dot
                              (Int.ofNat 0) Oom.dotU q1881) → Oom.Miss true q1792 → Oom.Miss true q1843 → Oom.Miss true q1845 → Oom.Miss true q1847 → False) (q1882 : Oom.Miss false q1825) (q1883 : Oom.Miss true q1792)
                              (q1884 : Oom.Miss true q1843) (q1885 : Oom.Miss true q1845) (q1886 : Oom.Miss true q1847) => have q1888 := (fun (q1887 : Oom.Miss false q1879) => q1877 q1887 q1882 :); have q1891 := (fun
                              (q1889 : Oom.Holds false q1879) => q1880 (@Oom.fuse_pos _ _ _ _ q1879 _ (@Oom.fuse_both _ _ _ q1881 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q129 q1878 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                              (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1889) q1883 q1884 q1885 q1886 :); (Oom.pivot _ _ q1888 q1891 :)
                            have q1893 := @Eq.refl ℕ (Nat.card (Fin m) * width (Call (Level.n l) (Level.w l)))
                            have q1894 := And.left (And.right (Oom.Laws.L_mulRow_up _ _ _ q1893))
                            let q1896 := Oom.L (width (Fin m → Call (Level.n l) (Level.w l)))
                            let q1897 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1896 q1881)
                            let q1899 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1896 Oom.dotZ)
                            have q1908 := Oom.fuse_right _ _ _ _ _ _ q129 q1878 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1909 := Oom.fuse_cancel _ _ _ _ _ _ q1908 q1896 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1910 := Oom.fuse_both _ _ _ _ _ _ q1909 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1913 := fun (q1895 : Oom.Miss false q1897 → False) (q1898 : Oom.Miss false q1899 → Oom.Miss true q1792 → Oom.Miss true q1843 → Oom.Miss true q1845 → Oom.Miss true q1847 → False) (q1900 : Oom.Miss false
                              (Oom.dot (Int.ofNat 0) Oom.dotU q1881)) (q1901 : Oom.Miss true q1792) (q1902 : Oom.Miss true q1843) (q1903 : Oom.Miss true q1845) (q1904 : Oom.Miss true q1847) => have q1906 := (fun
                              (q1905 : Oom.Miss false q1897) => q1895 q1905 :); have q1912 := (fun (q1907 : Oom.Holds false q1897) => have q1911 := (Oom.fuse_pos _ _ _ _ _ _ q1910 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) false _ q1900 q1907 :); (q1898 q1911 q1901 q1902 q1903 q1904 :) :); (Oom.pivot _ _ q1906 q1912 :)
                            have q1914 := @width_fun _ _ _ (@Finite.of_fintype (Fin m) (Fin.fintype m)) (@Call.bus_pin (Level.n l) (Level.w l))
                            let q1916 := Oom.L (c.s ^ shield 128)
                            let q1917 := Oom.dot (Int.ofNat 1) q1916 q1846
                            let q1918 := Oom.dot (Int.ofNat 0) Oom.dotU q1917
                            have q1928 := Oom.fuse_right _ _ _ _ _ _ q1238 q1486 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1929 := Oom.fuse_right _ _ _ _ _ _ q1928 q1788 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1930 := Oom.fuse_right _ _ _ _ _ _ q1929 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1931 := Oom.fuse_cancel _ _ _ _ _ _ q1930 q1916 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1932 := Oom.fuse_both _ _ _ _ _ _ q1931 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1934 := Oom.fuse_right _ _ _ _ _ _ q129 q1486 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1935 := Oom.fuse_right _ _ _ _ _ _ q1934 q1788 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1936 := Oom.fuse_right _ _ _ _ _ _ q1935 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1937 := Oom.fuse_cancel _ _ _ _ _ _ q1936 q1916 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1938 := Oom.fuse_both _ _ _ _ _ _ q1937 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1941 := fun (q1915 : Oom.Miss false q1899 → Oom.Miss true q1792 → Oom.Miss true q1918 → Oom.Miss true q1843 → False) (q1919 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1916
                              (Oom.dot (Int.ofNat 128) q223 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1916 Oom.dotZ)) → False) (q1920 : Oom.Miss false q1899) (q1921 : Oom.Miss true q1792)
                              (q1922 : Oom.Miss true q1843) (q1923 : Oom.Miss true q1845) (q1924 : Oom.Miss true q1847) => have q1926 := (fun (q1925 : Oom.Miss true q1918) => q1915 q1920 q1921 q1925 q1922 :); have q1940 := (fun
                              (q1927 : Oom.Holds true q1918) => have q1933 := (Oom.fuse_pos _ _ _ _ _ _ q1932 rfl rfl rfl false _ q1923 q1927 :); have q1939 := (Oom.fuse_pos _ _ _ _ _ _ q1938 rfl rfl rfl false _ q1924 q1927 :);
                              (q1919 q1933 q1939 :) :); (Oom.pivot _ _ q1926 q1940 :)
                            let q1943 := Oom.L (c.P * c.s ^ shield 128)
                            let q1944 := Oom.dot (Int.ofNat 1) q1943 q1842
                            let q1945 := Oom.dot (Int.ofNat 0) Oom.dotU q1944
                            have q1954 := Oom.fuse_right _ _ _ _ _ _ q1677 q1788 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1955 := Oom.fuse_right _ _ _ _ _ _ q1954 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1956 := Oom.fuse_left _ _ _ _ _ _ q1955 q1916 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1957 := Oom.fuse_cancel _ _ _ _ _ _ q1956 q1943 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1958 := Oom.fuse_both _ _ _ _ _ _ q1957 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q1960 := Oom.fuse_right _ _ _ _ _ _ q129 q1788 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q1961 := Oom.fuse_right _ _ _ _ _ _ q1960 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1962 := Oom.fuse_cancel _ _ _ _ _ _ q1961 q1943 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1963 := Oom.fuse_both _ _ _ _ _ _ q1962 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q1966 := fun (q1942 : Oom.Miss false q1899 → Oom.Miss true q1945 → Oom.Miss true q1792 → False) (q1946 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1943 (Oom.dot
                              (Int.ofNat 1) q1916 q1619))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1943 Oom.dotZ)) → False) (q1947 : Oom.Miss false q1899) (q1948 : Oom.Miss true q1792)
                              (q1949 : Oom.Miss true q1918) (q1950 : Oom.Miss true q1843) => have q1952 := (fun (q1951 : Oom.Miss true q1945) => q1942 q1947 q1951 q1948 :); have q1965 := (fun (q1953 : Oom.Holds true q1945) =>
                              have q1959 := (Oom.fuse_pos _ _ _ _ _ _ q1958 rfl rfl rfl false _ q1949 q1953 :); have q1964 := (Oom.fuse_pos _ _ _ _ _ _ q1963 rfl rfl rfl false _ q1950 q1953 :); (q1946 q1959 q1964 :) :);
                              (Oom.pivot _ _ q1952 q1965 :)
                            let q1968 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin g))) (Oom.dot (Int.ofNat 1) q1943 Oom.dotZ))
                            let q1970 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin g))) q1842
                            have q1977 := Oom.fuse_left _ _ _ _ _ _ q1855 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1978 := Oom.fuse_right _ _ _ _ _ _ q1977 q1943 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1979 := Oom.fuse_cancel _ _ _ _ _ _ q1978 (Oom.L (Nat.card (Fin g))) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1980 := Oom.fuse_both _ _ _ _ _ _ q1979 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1983 := fun (q1967 : Oom.Miss false q1968 → False) (q1969 : Oom.Miss false q1899 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1970) → Oom.Miss true q1792 → False) (q1971 : Oom.Miss false q1899)
                              (q1972 : Oom.Miss true q1945) (q1973 : Oom.Miss true q1792) => have q1975 := (fun (q1974 : Oom.Miss false q1968) => q1967 q1974 :); have q1982 := (fun (q1976 : Oom.Holds false q1968) =>
                              have q1981 := (Oom.fuse_pos _ _ _ _ _ _ q1980 rfl rfl rfl true _ q1972 q1976 :); (q1969 q1971 q1981 q1973 :) :); (Oom.pivot _ _ q1975 q1982 :)
                            have q1984 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin g))
                            have q1985 := Oom.fuse_right _ _ _ _ _ _ q112 q1943 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1986 := Oom.fuse_left _ _ _ _ _ _ q1985 (Oom.L g) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1987 := Oom.fuse_cancel _ _ _ _ _ _ q1986 (Oom.L (Nat.card (Fin g))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1988 := Oom.fuse_both _ _ _ _ _ _ q1987 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1989 := Oom.fuse_cancel _ _ _ _ _ _ q129 q1943 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q1990 := Oom.fuse_cancel _ _ _ _ _ _ q1989 (Oom.L (Scale.workerCost c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q1991 := Oom.fuse_both _ _ _ _ _ _ q1990 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1992 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Scale.workerCost c)) (Oom.dot (Int.ofNat 1) q1943 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl))
                            have q1993 := Oom.fuse_pos _ _ _ _ _ _ q1991 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1992
                            have q1994 := Oom.fuse_left _ _ _ _ _ _ q1985 (Oom.L (Scale.workerCost c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q1995 := Oom.fuse_cancel _ _ _ _ _ _ q1994 (Oom.L g) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1996 := Oom.fuse_both _ _ _ _ _ _ q1995 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q1997 := Oom.fuse_neg _ _ _ _ _ _ q1996 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1993
                            have q1998 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L g) (Oom.dot (Int.ofNat 1) (Oom.L (Scale.workerCost c)) Oom.dotZ)))) _
                              (Oom.Laws.L_leRow _ _ hg) q1997
                            have q1999 := Oom.fuse_cancel _ _ _ _ _ _ q1989 (Oom.L g) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2000 := Oom.fuse_both _ _ _ _ _ _ q1999 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2001 := Oom.fuse_pos _ _ _ _ _ _ q2000 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1998)
                            have q2002 := Oom.fuse_neg _ _ _ _ _ _ q1988 rfl rfl rfl false false q2001
                            have q2003 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin g))) (Oom.dot (Int.ofNat 1) (Oom.L g) Oom.dotZ)))) _ q1984 q2002
                            let q2005 := Oom.L (Nat.card (Fin g) * width Bool)
                            let q2006 := Oom.dot (Int.ofNat 1) q2005 q1791
                            let q2007 := Oom.dot (Int.ofNat 0) Oom.dotU q2006
                            have q2015 := Oom.fuse_left _ _ _ _ _ _ q1960 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2016 := Oom.fuse_left _ _ _ _ _ _ q2015 (Oom.L (Nat.card (Fin g))) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2017 := Oom.fuse_cancel _ _ _ _ _ _ q2016 q2005 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2018 := Oom.fuse_both _ _ _ _ _ _ q2017 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2022 := fun (q2004 : Oom.Miss false q1899 → Oom.Miss true q2007 → False) (q2008 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2005 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card
                              (Fin g))) (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2005 Oom.dotZ)) → False) (q2009 : Oom.Miss false q1899)
                              (q2010 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1970)) (q2011 : Oom.Miss true q1792) => have q2013 := (fun (q2012 : Oom.Miss true q2007) => q2004 q2009 q2012 :); have q2021 := (fun
                              (q2014 : Oom.Holds true q2007) => have q2019 := (Oom.fuse_pos _ _ _ _ _ _ q2018 rfl rfl rfl false _ q2010 q2014 :); (q2008 q2019 (@Oom.fuse_pos _ _ _ _ q2007 q1792 (@Oom.fuse_both _ _ _ _ q2006 q1791
                              (@Oom.fuse_cancel _ _ _ _ q1791 q1791 q1960 q2005 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2011 q2014) :) :);
                              (Oom.pivot _ _ q2013 q2021 :)
                            let q2024 := width (Fin g → Bool)
                            let q2025 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2024) (Oom.dot (Int.ofNat 1) q2005 Oom.dotZ))
                            let q2027 := Oom.dot (Int.ofNat 1) (Oom.L q2024) q1791
                            have q2033 := Oom.fuse_right _ _ _ _ _ _ q1855 q2005 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2034 := Oom.fuse_cancel _ _ _ _ _ _ q2033 (Oom.L q2024) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2035 := Oom.fuse_both _ _ _ _ _ _ q2034 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2038 := fun (q2023 : Oom.Miss false q2025 → False) (q2026 : Oom.Miss false q1899 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q2027) → False) (q2028 : Oom.Miss false q1899)
                              (q2029 : Oom.Miss true q2007) => have q2031 := (fun (q2030 : Oom.Miss false q2025) => q2023 q2030 :); have q2037 := (fun (q2032 : Oom.Holds false q2025) => have q2036 := (Oom.fuse_pos _ _ _ _ _ _ q2035
                              (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2029 q2032 :); (q2026 q2028 q2036 :) :); (Oom.pivot _ _ q2031 q2037 :)
                            have q2039 := @width_fun _ _ _ (@Finite.of_fintype (Fin g) (Fin.fintype g)) instFinitePinBool
                            let q2041 := Oom.L (width (Fin m → Call (Level.n l) (Level.w l)) + q2024)
                            let q2042 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2041 (Oom.dot (Int.ofNat 1) (Oom.L q2024) Oom.dotZ))
                            let q2044 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2041 q1791)
                            have q2050 := Oom.fuse_right _ _ _ _ _ _ q1855 (Oom.L q2024) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2051 := Oom.fuse_cancel _ _ _ _ _ _ q2050 q2041 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2052 := Oom.fuse_both _ _ _ _ _ _ q2051 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2055 := fun (q2040 : Oom.Miss false q2042 → Oom.Miss false q1899 → False) (q2043 : Oom.Miss true q2044 → False) (q2045 : Oom.Miss false q1899) (q2046 : Oom.Miss true (Oom.dot
                              (Int.ofNat 0) Oom.dotU q2027)) => have q2048 := (fun (q2047 : Oom.Miss false q2042) => q2040 q2047 q2045 :); have q2054 := (fun (q2049 : Oom.Holds false q2042) => have q2053 := (Oom.fuse_pos _ _ _ _ _ _ q2052
                              (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2046 q2049 :); (q2043 q2053 :) :); (Oom.pivot _ _ q2048 q2054 :)
                            have q2056 := @Eq.refl ℕ (width (Fin m → Call (Level.n l) (Level.w l)) + q2024)
                            have q2057 := And.right (And.right (Oom.Laws.L_add_up _ _ _ q2056))
                            let q2059 := Oom.L q2
                            let q2060 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2059 (Oom.dot (Int.ofNat 1) q2041 Oom.dotZ))
                            have q2066 := Oom.fuse_right _ _ _ _ _ _ q1855 q2041 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2067 := Oom.fuse_cancel _ _ _ _ _ _ q2066 q2059 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2068 := Oom.fuse_both _ _ _ _ _ _ q2067 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2071 := fun (q2058 : Oom.Miss false q2060 → False) (q2061 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2059 q1791)) → False) (q2062 : Oom.Miss true q2044) => have q2064 := (fun
                              (q2063 : Oom.Miss false q2060) => q2058 q2063 :); have q2070 := (fun (q2065 : Oom.Holds false q2060) => have q2069 := (Oom.fuse_pos _ _ _ _ _ _ q2068 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) true _ q2062 q2065 :); (q2061 q2069 :) :); (Oom.pivot _ _ q2064 q2070 :)
                            have q2073 := fun (q2072 : Fin m) => @Call.bus_pin (Level.n l) (Level.w l)
                            have q2074 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin m) (Fin.fintype m)) q2073
                            have q2076 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin g) (Fin.fintype g)) (fun (q2075 : Fin g) => instFinitePinBool)
                            have q2077 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_prod _ _ _ _ q2074 q2076))
                            have q2083 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin g) * width Bool))
                            have q2088 := fun (q2085 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1943 (Oom.dot (Int.ofNat 1) q1916 q1619)))) (q2086 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                              (Int.negSucc 0) q1943 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1943 _ _ _ (@Oom.Order.step _ _ q1486 q1916 _ q1619 rfl) rfl) q2085) q2086
                            have q2089 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ shield 128 :)) _ (shield_eq 128) (@Eq.refl Bool true)
                            have q2098 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                            have q2120 := fun (q2104 : Oom.Miss false q209 → False)
                              (q2105 : Oom.Miss false q1119 → Oom.Miss false q1087 → Oom.Miss false q1089 → Oom.Miss true q341 → Oom.Miss true q974 → Oom.Miss true q1021 → Oom.Miss true q1023 → Oom.Miss false q1090 → False)
                              (q2106 : Oom.Miss false q377) (q2107 : Oom.Miss false q1087) (q2108 : Oom.Miss false q1089) (q2109 : Oom.Miss true q341) (q2110 : Oom.Miss true q974) (q2111 : Oom.Miss true q1021) (q2112 : Oom.Miss true q1023)
                              (q2113 : Oom.Miss false q1090) => have q2118 := (fun (q2115 : Oom.Holds false q209) => have q2116 := (Oom.fuse_pos _ _ _ _ _ _ q1131 rfl rfl rfl false _ q2106 q2115 :);
                              (q2105 q2116 q2107 q2108 q2109 q2110 q2111 q2112 q2113 :) :); (Oom.pivot _ _ (fun (q2114 : Oom.Miss false q209) => q2104 q2114) q2118 :)
                            let q2123 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999998) Oom.dotU q1138
                            let q2124 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.ofNat 4) q223 q1022)
                            have q2136 := Oom.fuse_both _ _ _ _ _ _ q1151 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999998) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999998) rfl
                            have q2138 := Oom.fuse_left _ _ _ _ _ _ q1128 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2139 := Oom.fuse_right _ _ _ _ _ _ q2138 q93 (Int.ofNat 1) (Int.ofNat 4) rfl
                            have q2140 := Oom.fuse_left _ _ _ _ _ _ q2139 q425 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                            have q2141 := Oom.fuse_left _ _ _ _ _ _ q2140 q854 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                            have q2142 := Oom.fuse_left _ _ _ _ _ _ q2141 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2143 := Oom.fuse_cancel _ _ _ _ _ _ q2142 q223 (Int.ofNat 4) (Int.negSucc 0) rfl
                            have q2144 := Oom.fuse_both _ _ _ _ _ _ q2143 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) rfl
                            have q2148 := fun (q2121 : Oom.Miss false q1055 → False)
                              (q2122 : Oom.Miss false q1119 → Oom.Miss false q1087 → Oom.Miss false q1089 → Oom.Miss true q2123 → Oom.Miss true q974 → Oom.Miss true q2124 → Oom.Miss true q1023 → Oom.Miss false q1090 → False)
                              (q2125 : Oom.Miss false q1119) (q2126 : Oom.Miss false q1087) (q2127 : Oom.Miss false q1089) (q2128 : Oom.Miss true q341) (q2129 : Oom.Miss true q974) (q2130 : Oom.Miss true q1021) (q2131 : Oom.Miss true q1023)
                              (q2132 : Oom.Miss false q1090) => have q2134 := (fun (q2133 : Oom.Miss false q1055) => q2121 q2133 :); have q2147 := (fun (q2135 : Oom.Holds false q1055) => have q2137 := (Oom.fuse_pos _ _ _ _ _ _ q2136
                              (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2128 q2135 :); have q2145 := (Oom.fuse_pos _ _ _ _ _ _ q2144 rfl rfl rfl true _ q2130 q2135 :);
                              (q2122 q2125 q2126 q2127 q2137 q2129 q2145 q2131 q2132 :) :); (Oom.pivot _ _ q2134 q2147 :)
                            have q2165 := fun (q2149 : Oom.Miss false q224 → False)
                              (q2150 : Oom.Miss false q1164 → Oom.Miss false q1087 → Oom.Miss false q1089 → Oom.Miss true q2123 → Oom.Miss true q974 → Oom.Miss true q2124 → Oom.Miss true q1023 → Oom.Miss false q1090 → False)
                              (q2151 : Oom.Miss false q1119) (q2152 : Oom.Miss false q1087) (q2153 : Oom.Miss false q1089) (q2154 : Oom.Miss true q2123) (q2155 : Oom.Miss true q974) (q2156 : Oom.Miss true q2124)
                              (q2157 : Oom.Miss true q1023) (q2158 : Oom.Miss false q1090) => have q2163 := (fun (q2160 : Oom.Holds false q224) => have q2161 := (Oom.fuse_pos _ _ _ _ _ _ q1175 rfl rfl rfl false _ q2151 q2160 :);
                              (q2150 q2161 q2152 q2153 q2154 q2155 q2156 q2157 q2158 :) :); (Oom.pivot _ _ (fun (q2159 : Oom.Miss false q224) => q2149 q2159) q2163 :)
                            let q2167 := Oom.dot (Int.ofNat 1) q256 q1088
                            let q2168 := Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU q2167
                            have q2182 := Oom.fuse_right _ _ _ _ _ _ q246 q575 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2183 := Oom.fuse_right _ _ _ _ _ _ q2182 q854 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2184 := Oom.fuse_right _ _ _ _ _ _ q2183 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2185 := Oom.fuse_cancel _ _ _ _ _ _ q2184 q256 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2186 := Oom.fuse_both _ _ _ _ _ _ q2185 Oom.dotU (Int.ofNat 0) (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 9999999999999999999999999999999999999999996) rfl
                            have q2189 := fun (q2166 : Oom.Miss false q1164 → Oom.Miss false q1087 → Oom.Miss false q2168 → Oom.Miss false q1089 → Oom.Miss true q2123 → Oom.Miss true q974 → Oom.Miss true q2124 → Oom.Miss true q1023 → False)
                              (q2169 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q256 q5)) → False) (q2170 : Oom.Miss false q1164) (q2171 : Oom.Miss false q1087) (q2172 : Oom.Miss false q1089)
                              (q2173 : Oom.Miss true q2123) (q2174 : Oom.Miss true q974) (q2175 : Oom.Miss true q2124) (q2176 : Oom.Miss true q1023) (q2177 : Oom.Miss false q1090) => have q2180 := (fun (q2178 : Oom.Miss false q2168) =>
                              q2166 q2170 q2171 q2178 q2172 q2173 q2174 q2175 q2176 :); have q2188 := (fun (q2181 : Oom.Holds false q2168) => have q2187 := (Oom.fuse_pos _ _ _ _ _ _ q2186 rfl rfl rfl false _ q2177 q2181 :);
                              (q2169 q2187 :) :); (Oom.pivot _ _ q2180 q2188 :)
                            let q2192 := Oom.dot (Int.ofNat 1) (Oom.L m) (Oom.dot (Int.ofNat 1) q854 q428)
                            let q2193 := Oom.dot (Int.negSucc 0) q256 (Oom.dot (Int.ofNat 4) q223 q2192)
                            let q2194 := Oom.dot (Int.negSucc 0) q256 q2192
                            have q2206 := Oom.fuse_cancel _ _ _ _ _ _ q763 q256 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2207 := Oom.fuse_both _ _ _ _ _ _ q2206 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q2209 := Oom.fuse_left _ _ _ _ _ _ q763 q425 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                            have q2210 := Oom.fuse_left _ _ _ _ _ _ q2209 q854 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2211 := Oom.fuse_left _ _ _ _ _ _ q2210 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                            have q2212 := Oom.fuse_left _ _ _ _ _ _ q2211 q223 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                            have q2213 := Oom.fuse_cancel _ _ _ _ _ _ q2212 q256 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2214 := Oom.fuse_both _ _ _ _ _ _ q2213 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) rfl
                            have q2218 := fun (q2190 : Oom.Miss false q1181 → False) (q2191 : Oom.Miss false q1164 → Oom.Miss false q1221 → Oom.Miss false q2168 → Oom.Miss false q1089 → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999998) Oom.dotU q1184) → Oom.Miss true q974 → Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU q2193) → Oom.Miss true
                              (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU q2194) → False) (q2195 : Oom.Miss false q1164) (q2196 : Oom.Miss false q1087) (q2197 : Oom.Miss false q2168)
                              (q2198 : Oom.Miss false q1089) (q2199 : Oom.Miss true q2123) (q2200 : Oom.Miss true q974) (q2201 : Oom.Miss true q2124) (q2202 : Oom.Miss true q1023) => have q2204 := (fun (q2203 : Oom.Miss false q1181) =>
                              q2190 q2203 :); have q2217 := (fun (q2205 : Oom.Holds false q1181) => have q2208 := (Oom.fuse_pos _ _ _ _ _ _ q2207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2196 q2205 :);
                              have q2215 := (Oom.fuse_pos _ _ _ _ _ _ q2214 rfl rfl rfl true _ q2201 q2205 :); (q2191 q2195 q2208 q2197 q2198 (@Oom.fuse_pos _ _ _ _ q1181 q2123 (@Oom.fuse_both _ _ _ q1184 _ q1138 q1195 _ _ _ _ rfl)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2199 q2205) q2200 q2215 (@Oom.fuse_pos _ _ _ _ q1181 q1023 (@Oom.fuse_both _ _ _ q2194 _ q1022
                              (@Oom.fuse_cancel _ _ _ q2192 q8 q1022 q2211 q256 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2202 q2205) :) :);
                              (Oom.pivot _ _ q2204 q2217 :)
                            let q2221 := Oom.dot (Int.negSucc 0) Oom.dotU q1220
                            let q2222 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999998) Oom.dotU q1223
                            let q2223 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1222
                            let q2224 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q1217 q2193)
                            let q2225 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.negSucc 0) q1217 q2194)
                            have q2237 := Oom.fuse_cancel _ _ _ _ _ _ q129 q1217 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2238 := Oom.fuse_both _ _ _ _ _ _ q2237 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q2240 := Oom.fuse_left _ _ _ _ _ _ q129 q425 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                            have q2241 := Oom.fuse_left _ _ _ _ _ _ q2240 q854 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2242 := Oom.fuse_left _ _ _ _ _ _ q2241 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2243 := Oom.fuse_left _ _ _ _ _ _ q2242 q223 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                            have q2244 := Oom.fuse_left _ _ _ _ _ _ q2243 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2245 := Oom.fuse_cancel _ _ _ _ _ _ q2244 q1217 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2246 := Oom.fuse_both _ _ _ _ _ _ q2245 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) rfl
                            have q2248 := Oom.fuse_left _ _ _ _ _ _ q2242 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2249 := Oom.fuse_cancel _ _ _ _ _ _ q2248 q1217 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2250 := Oom.fuse_both _ _ _ _ _ _ q2249 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999997) rfl
                            have q2252 := Oom.fuse_both _ _ _ _ _ _ q1240 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999998) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999998) rfl
                            have q2254 := Oom.fuse_both _ _ _ _ _ _ q1235 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999999) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999) rfl
                            have q2259 := fun (q2219 : Oom.Miss false q1218 → False)
                              (q2220 : Oom.Miss false q1164 → Oom.Miss false q2221 → Oom.Miss false q1221 → Oom.Miss false q2168 → Oom.Miss false q1089 → Oom.Miss true q2222 → Oom.Miss true q2223 → Oom.Miss true q974 → Oom.Miss true q2224 → Oom.Miss true q2225 → False)
                              (q2226 : Oom.Miss false q1164) (q2227 : Oom.Miss false q1221) (q2228 : Oom.Miss false q2168) (q2229 : Oom.Miss false q1089) (q2230 : Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999998) Oom.dotU q1184)) (q2231 : Oom.Miss true q974) (q2232 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU q2193))
                              (q2233 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU q2194)) => have q2235 := (fun (q2234 : Oom.Miss false q1218) => q2219 q2234 :);
                              have q2255 := (Oom.weaken true false (Int.negSucc 9999999999999999999999999999999999999999999) (Int.negSucc 0) q1183 rfl q2227 :); have q2258 := (fun (q2236 : Oom.Holds false q1218) =>
                              have q2239 := (Oom.fuse_pos _ _ _ _ _ _ q2238 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2236 :); have q2247 := (Oom.fuse_pos _ _ _ _ _ _ q2246 rfl rfl rfl true _ q2232 q2236 :);
                              have q2251 := (Oom.fuse_pos _ _ _ _ _ _ q2250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2233 q2236 :);
                              have q2253 := (Oom.fuse_pos _ _ _ _ _ _ q2252 rfl rfl rfl true _ q2230 q2236 :); have q2256 := (Oom.fuse_pos _ _ _ _ _ _ q2254 rfl rfl rfl true _ q2255 q2236 :);
                              (q2220 q2226 q2239 q2227 q2228 q2229 q2253 q2256 q2231 q2247 q2251 :) :); (Oom.pivot _ _ q2235 q2258 :)
                            let q2261 := Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.ofNat 1) q1247 q2167)
                            have q2277 := Oom.fuse_right _ _ _ _ _ _ q1355 q854 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2278 := Oom.fuse_right _ _ _ _ _ _ q2277 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2279 := Oom.fuse_right _ _ _ _ _ _ q2278 q256 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2280 := Oom.fuse_cancel _ _ _ _ _ _ q2279 q1247 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2281 := Oom.fuse_both _ _ _ _ _ _ q2280 Oom.dotU (Int.ofNat 0) (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 9999999999999999999999999999999999999999996) rfl
                            have q2284 := fun (q2260 : Oom.Miss false q1164 → Oom.Miss false q2221 → Oom.Miss false q2261 → Oom.Miss false q1221 → Oom.Miss false q2168 → Oom.Miss false q1089 → Oom.Miss true q2222 → Oom.Miss true q2223 → Oom.Miss true q974 → Oom.Miss true q2224 → Oom.Miss true q2225 → False)
                              (q2262 : Oom.Miss false q1251 → False) (q2263 : Oom.Miss false q1164) (q2264 : Oom.Miss false q2221) (q2265 : Oom.Miss false q1221) (q2266 : Oom.Miss false q2168) (q2267 : Oom.Miss false q1089)
                              (q2268 : Oom.Miss true q2222) (q2269 : Oom.Miss true q2223) (q2270 : Oom.Miss true q974) (q2271 : Oom.Miss true q2224) (q2272 : Oom.Miss true q2225) => have q2275 := (fun (q2273 : Oom.Miss false q2261) =>
                              q2260 q2263 q2264 q2273 q2265 q2266 q2267 q2268 q2269 q2270 q2271 q2272 :); have q2283 := (fun (q2276 : Oom.Holds false q2261) =>
                              have q2282 := (Oom.fuse_pos _ _ _ _ _ _ q2281 rfl rfl rfl false _ q2266 q2276 :); (q2262 q2282 :) :); (Oom.pivot _ _ q2275 q2283 :)
                            let q2287 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999998) Oom.dotU q1254
                            let q2288 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1252
                            have q2303 := Oom.fuse_both _ _ _ _ _ _ q1268 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q2305 := Oom.fuse_both _ _ _ _ _ _ q1276 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999998) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999998) rfl
                            have q2307 := Oom.fuse_both _ _ _ _ _ _ q1272 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999999) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999) rfl
                            have q2309 := Oom.fuse_right _ _ _ _ _ _ q2244 q1217 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2310 := Oom.fuse_cancel _ _ _ _ _ _ q2309 q1247 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2311 := Oom.fuse_both _ _ _ _ _ _ q2310 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) q770
                            have q2313 := Oom.fuse_right _ _ _ _ _ _ q2248 q1217 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2314 := Oom.fuse_cancel _ _ _ _ _ _ q2313 q1247 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2315 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999997)
                            have q2316 := Oom.fuse_both _ _ _ _ _ _ q2314 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999997) q2315
                            have q2320 := fun (q2285 : Oom.Miss false q1248 → False)
                              (q2286 : Oom.Miss false q1164 → Oom.Miss false q1370 → Oom.Miss false q2261 → Oom.Miss false q1221 → Oom.Miss false q2168 → Oom.Miss false q1089 → Oom.Miss true q2287 → Oom.Miss true q2288 → Oom.Miss true q974 → Oom.Miss true
                              (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q1247 q2193)) → Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU
                              (Oom.dot (Int.negSucc 0) q1247 q2194)) → False) (q2289 : Oom.Miss false q1164) (q2290 : Oom.Miss false q2221) (q2291 : Oom.Miss false q2261) (q2292 : Oom.Miss false q1221) (q2293 : Oom.Miss false q2168)
                              (q2294 : Oom.Miss false q1089) (q2295 : Oom.Miss true q2222) (q2296 : Oom.Miss true q2223) (q2297 : Oom.Miss true q974) (q2298 : Oom.Miss true q2224) (q2299 : Oom.Miss true q2225) => have q2301 := (fun
                              (q2300 : Oom.Miss false q1248) => q2285 q2300 :); have q2319 := (fun (q2302 : Oom.Holds false q1248) => have q2304 := (Oom.fuse_pos _ _ _ _ _ _ q2303 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) false _ q2290 q2302 :); have q2306 := (Oom.fuse_pos _ _ _ _ _ _ q2305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2295 q2302 :);
                              have q2308 := (Oom.fuse_pos _ _ _ _ _ _ q2307 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2296 q2302 :); have q2312 := (Oom.fuse_pos _ _ _ _ _ _ q2311 (@Eq.refl Bool true)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2298 q2302 :); have q2317 := (Oom.fuse_pos _ _ _ _ _ _ q2316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2299 q2302 :);
                              (q2286 q2289 q2304 q2291 q2292 q2293 q2294 q2306 q2308 q2297 q2312 q2317 :) :); (Oom.pivot _ _ q2301 q2319 :)
                            let q2323 := Oom.dot (Int.ofNat 1) q854 (Oom.dot (Int.ofNat 1) q575 Oom.dotZ)
                            let q2324 := Oom.dot (Int.ofNat 1) (Oom.L m) q2323
                            let q2325 := Oom.dot (Int.negSucc 0) q256 q2324
                            let q2326 := Oom.dot (Int.negSucc 0) q1247 q2325
                            let q2327 := Oom.dot (Int.negSucc 0) q1298 q2326
                            have q2342 := Oom.fuse_cancel _ _ _ _ _ _ q657 q575 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2343 := Oom.fuse_left _ _ _ _ _ _ q2342 q854 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2344 := Oom.fuse_left _ _ _ _ _ _ q2343 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2345 := Oom.fuse_left _ _ _ _ _ _ q2344 q223 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                            have q2346 := Oom.fuse_left _ _ _ _ _ _ q2345 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2347 := Oom.fuse_left _ _ _ _ _ _ q2346 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2348 := Oom.fuse_cancel _ _ _ _ _ _ q2347 q1298 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2349 := Oom.fuse_both _ _ _ _ _ _ q2348 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) rfl
                            have q2351 := Oom.fuse_left _ _ _ _ _ _ q2344 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2352 := Oom.fuse_left _ _ _ _ _ _ q2351 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2353 := Oom.fuse_cancel _ _ _ _ _ _ q2352 q1298 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2354 := Oom.fuse_both _ _ _ _ _ _ q2353 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999997) q2315
                            have q2358 := fun (q2321 : Oom.Miss false q1299 → False)
                              (q2322 : Oom.Miss false q1164 → Oom.Miss false q1370 → Oom.Miss false q2261 → Oom.Miss false q1221 → Oom.Miss false q2168 → Oom.Miss false q1089 → Oom.Miss true q2287 → Oom.Miss true q2288 → Oom.Miss true q974 → Oom.Miss true
                              (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q1298 (Oom.dot (Int.negSucc 0) q1247 (Oom.dot (Int.negSucc 0) q256 (Oom.dot
                              (Int.ofNat 4) q223 q2324))))) → Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU q2327) → False) (q2328 : Oom.Miss false q1164) (q2329 : Oom.Miss false q1370)
                              (q2330 : Oom.Miss false q2261) (q2331 : Oom.Miss false q1221) (q2332 : Oom.Miss false q2168) (q2333 : Oom.Miss false q1089) (q2334 : Oom.Miss true q2287) (q2335 : Oom.Miss true q2288)
                              (q2336 : Oom.Miss true q974) (q2337 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q1247 q2193))) (q2338 : Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.negSucc 0) q1247 q2194))) => have q2340 := (fun (q2339 : Oom.Miss false q1299) => q2321 q2339 :); have q2357 := (fun
                              (q2341 : Oom.Holds false q1299) => have q2350 := (Oom.fuse_pos _ _ _ _ _ _ q2349 rfl rfl rfl true _ q2337 q2341 :); have q2355 := (Oom.fuse_pos _ _ _ _ _ _ q2354 rfl rfl rfl true _ q2338 q2341 :);
                              (q2322 q2328 q2329 q2330 q2331 q2332 q2333 q2334 q2335 q2336 q2350 q2355 :) :); (Oom.pivot _ _ q2340 q2357 :)
                            let q2360 := Oom.dot (Int.ofNat 1) q575 q779
                            let q2361 := Oom.dot (Int.ofNat 1) (Oom.L m) q2360
                            let q2362 := Oom.dot (Int.negSucc 0) q256 q2361
                            let q2363 := Oom.dot (Int.negSucc 0) q1247 q2362
                            let q2364 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.ofNat 1) q1371 (Oom.dot (Int.negSucc 0) q1298 q2363))
                            let q2365 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.ofNat 1) q1371 q2327)
                            have q2379 := Oom.fuse_right _ _ _ _ _ _ q112 q575 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2380 := Oom.fuse_right _ _ _ _ _ _ q2379 q854 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2381 := Oom.fuse_right _ _ _ _ _ _ q2380 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2382 := Oom.fuse_right _ _ _ _ _ _ q2381 q256 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2383 := Oom.fuse_right _ _ _ _ _ _ q2382 q1247 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2384 := Oom.fuse_cancel _ _ _ _ _ _ q2383 q1298 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2385 := Oom.fuse_cancel _ _ _ _ _ _ q2384 q1371 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2386 := Oom.fuse_both _ _ _ _ _ _ q2385 Oom.dotU (Int.negSucc 0) (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 9999999999999999999999999999999999999999996) rfl
                            have q2388 := Oom.fuse_cancel _ _ _ _ _ _ q2382 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2389 := Oom.fuse_cancel _ _ _ _ _ _ q2388 q1298 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2390 := Oom.fuse_cancel _ _ _ _ _ _ q2389 q1371 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2391 := Oom.fuse_both _ _ _ _ _ _ q2390 Oom.dotU (Int.negSucc 0) (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 9999999999999999999999999999999999999999996) q472
                            have q2393 := Oom.fuse_cancel _ _ _ _ _ _ q2381 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2394 := Oom.fuse_cancel _ _ _ _ _ _ q2393 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2395 := Oom.fuse_cancel _ _ _ _ _ _ q2394 q1298 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2396 := Oom.fuse_cancel _ _ _ _ _ _ q2395 q1371 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2397 := Oom.fuse_both _ _ _ _ _ _ q2396 Oom.dotU (Int.negSucc 0) (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 9999999999999999999999999999999999999999996) rfl
                            have q2399 := Oom.fuse_left _ _ _ _ _ _ q112 q425 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                            have q2400 := Oom.fuse_cancel _ _ _ _ _ _ q2399 q575 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2401 := Oom.fuse_right _ _ _ _ _ _ q2400 q854 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2402 := Oom.fuse_cancel _ _ _ _ _ _ q2401 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2403 := Oom.fuse_cancel _ _ _ _ _ _ q2402 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2404 := Oom.fuse_cancel _ _ _ _ _ _ q2403 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2405 := Oom.fuse_cancel _ _ _ _ _ _ q2404 q1298 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2406 := Oom.fuse_cancel _ _ _ _ _ _ q2405 q1371 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2407 := Oom.fuse_both _ _ _ _ _ _ q2406 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999997) (Int.negSucc 9999999999999999999999999999999999999999996) (Int.negSucc 0) rfl
                            have q2412 := Oom.fuse_right _ _ _ _ _ _ q129 q575 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2413 := Oom.fuse_right _ _ _ _ _ _ q2412 q854 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2414 := Oom.fuse_right _ _ _ _ _ _ q2413 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2415 := Oom.fuse_left _ _ _ _ _ _ q2414 q223 (Int.ofNat 4) (Int.ofNat 4) rfl
                            have q2416 := Oom.fuse_right _ _ _ _ _ _ q2415 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2417 := Oom.fuse_right _ _ _ _ _ _ q2416 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2418 := Oom.fuse_right _ _ _ _ _ _ q2417 q1298 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2419 := Oom.fuse_cancel _ _ _ _ _ _ q2418 q1371 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2420 := Oom.fuse_both _ _ _ _ _ _ q2419 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) (Int.negSucc 9999999999999999999999999999999999999999996) rfl
                            have q2422 := Oom.fuse_right _ _ _ _ _ _ q2414 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2423 := Oom.fuse_right _ _ _ _ _ _ q2422 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2424 := Oom.fuse_right _ _ _ _ _ _ q2423 q1298 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2425 := Oom.fuse_cancel _ _ _ _ _ _ q2424 q1371 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2426 := Oom.fuse_both _ _ _ _ _ _ q2425 Oom.dotU (Int.negSucc 0) (Int.negSucc 9999999999999999999999999999999999999999996) (Int.negSucc 9999999999999999999999999999999999999999997) rfl
                            have q2429 := fun (q2359 : Oom.Miss false q1164 → Oom.Miss false q1370 → Oom.Miss false q1373 → Oom.Miss false q1221 → Oom.Miss false q1374 → Oom.Miss false q1375 → Oom.Miss true q2287 → Oom.Miss true q2288 → Oom.Miss true q2364 → Oom.Miss true q2365 → False)
                              (q2366 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1371 (Oom.dot (Int.ofNat 4) q223 Oom.dotZ))) → Oom.Miss false q1378 → False) (q2367 : Oom.Miss false q1164)
                              (q2368 : Oom.Miss false q1370) (q2369 : Oom.Miss false q2261) (q2370 : Oom.Miss false q1221) (q2371 : Oom.Miss false q2168) (q2372 : Oom.Miss false q1089) (q2373 : Oom.Miss true q2287)
                              (q2374 : Oom.Miss true q2288) (q2375 : Oom.Miss true q974) (q2376 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q1298 (Oom.dot
                              (Int.negSucc 0) q1247 (Oom.dot (Int.negSucc 0) q256 (Oom.dot (Int.ofNat 4) q223 q2324)))))) (q2377 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU q2327)) =>
                              have q2410 := (fun (q2378 : Oom.Miss true q2365) => have q2387 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) q1373 q2365 q2261 q2386 rfl rfl rfl false true q2369 q2378 :);
                              have q2392 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) q1374 q2365 q2168 q2391 rfl rfl rfl false true q2371 q2378 :); have q2398 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0)
                              (Int.ofNat 1) q1375 q2365 q1089 q2397 rfl rfl rfl false true q2372 q2378 :); have q2408 := (Oom.fuse_neg _ _ _ _ _ _ q2407 rfl rfl rfl true _ q2375 q2378 :);
                              (q2359 q2367 q2368 q2387 q2370 q2392 q2398 q2373 q2374 q2408 q2378 :) :); have q2428 := (fun (q2411 : Oom.Holds true q2365) => have q2421 := (Oom.fuse_pos _ _ _ _ _ _ q2420 rfl rfl rfl false _ q2376 q2411 :);
                              have q2427 := (Oom.fuse_pos _ _ _ _ _ _ q2426 rfl rfl rfl false _ q2377 q2411 :); (q2366 q2421 q2427 :) :); (Oom.pivot _ _ q2410 q2428 :)
                            have q2448 := fun (q2430 : Oom.Miss false q1416 → False)
                              (q2431 : Oom.Miss false q1378 → Oom.Miss false q1370 → Oom.Miss false q1373 → Oom.Miss false q1221 → Oom.Miss false q1374 → Oom.Miss false q1375 → Oom.Miss true q2287 → Oom.Miss true q2288 → Oom.Miss true q2364 → Oom.Miss true q2365 → False)
                              (q2432 : Oom.Miss false q1164) (q2433 : Oom.Miss false q1370) (q2434 : Oom.Miss false q1373) (q2435 : Oom.Miss false q1221) (q2436 : Oom.Miss false q1374) (q2437 : Oom.Miss false q1375)
                              (q2438 : Oom.Miss true q2287) (q2439 : Oom.Miss true q2288) (q2440 : Oom.Miss true q2364) (q2441 : Oom.Miss true q2365) => have q2443 := (fun (q2442 : Oom.Miss false q1416) => q2430 q2442 :); have q2447 := (fun
                              (q2444 : Oom.Holds false q1416) => have q2445 := (Oom.fuse_pos _ _ _ _ _ _ q1432 rfl rfl rfl false _ q2432 q2444 :); (q2431 q2445 q2433 q2434 q2435 q2436 q2437 q2438 q2439 q2440 q2441 :) :);
                              (Oom.pivot _ _ q2443 q2447 :)
                            have q2467 := Oom.fuse_left _ _ _ _ _ _ q998 q575 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2468 := Oom.fuse_left _ _ _ _ _ _ q2467 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2469 := Oom.fuse_left _ _ _ _ _ _ q2468 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2470 := Oom.fuse_left _ _ _ _ _ _ q2469 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2471 := Oom.fuse_right _ _ _ _ _ _ q2470 q1298 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2472 := Oom.fuse_right _ _ _ _ _ _ q2471 q1371 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2473 := Oom.fuse_cancel _ _ _ _ _ _ q2472 q1439 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2474 := Oom.fuse_both _ _ _ _ _ _ q2473 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999997) rfl
                            have q2476 := Oom.fuse_left _ _ _ _ _ _ q129 q575 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2477 := Oom.fuse_left _ _ _ _ _ _ q2476 q854 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2478 := Oom.fuse_left _ _ _ _ _ _ q2477 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2479 := Oom.fuse_left _ _ _ _ _ _ q2478 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2480 := Oom.fuse_left _ _ _ _ _ _ q2479 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2481 := Oom.fuse_right _ _ _ _ _ _ q2480 q1298 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2482 := Oom.fuse_right _ _ _ _ _ _ q2481 q1371 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2483 := Oom.fuse_cancel _ _ _ _ _ _ q2482 q1439 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2484 := Oom.fuse_both _ _ _ _ _ _ q2483 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) rfl
                            have q2488 := fun (q2449 : Oom.Miss false q1440 → Oom.Miss false q1378 → False)
                              (q2450 : Oom.Miss false q1370 → Oom.Miss false q1443 → Oom.Miss false q1221 → Oom.Miss false q1444 → Oom.Miss false q1445 → Oom.Miss true q2287 → Oom.Miss true q2288 → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.negSucc 0) q1439 q2363)) → Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot
                              (Int.negSucc 0) q1439 q2326)) → False) (q2451 : Oom.Miss false q1378) (q2452 : Oom.Miss false q1370) (q2453 : Oom.Miss false q1373) (q2454 : Oom.Miss false q1221) (q2455 : Oom.Miss false q1374)
                              (q2456 : Oom.Miss false q1375) (q2457 : Oom.Miss true q2287) (q2458 : Oom.Miss true q2288) (q2459 : Oom.Miss true q2364) (q2460 : Oom.Miss true q2365) => have q2462 := (fun (q2461 : Oom.Miss false q1440) =>
                              q2449 q2461 q2451 :); have q2487 := (fun (q2463 : Oom.Holds false q1440) => have q2464 := (Oom.fuse_pos _ _ _ _ _ _ q1460 rfl rfl rfl false _ q2453 q2463 :);
                              have q2465 := (Oom.fuse_pos _ _ _ _ _ _ q1466 rfl rfl rfl false _ q2455 q2463 :); have q2466 := (Oom.fuse_pos _ _ _ _ _ _ q1472 rfl rfl rfl false _ q2456 q2463 :);
                              have q2475 := (Oom.fuse_pos _ _ _ _ _ _ q2474 rfl rfl rfl true _ q2459 q2463 :); have q2485 := (Oom.fuse_pos _ _ _ _ _ _ q2484 rfl rfl rfl true _ q2460 q2463 :);
                              (q2450 q2452 q2464 q2454 q2465 q2466 q2457 q2458 q2475 q2485 :) :); (Oom.pivot _ _ q2462 q2487 :)
                            have q2506 := Oom.fuse_right _ _ _ _ _ _ q2470 q1439 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2507 := Oom.fuse_cancel _ _ _ _ _ _ q2506 q1486 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2508 := Oom.fuse_both _ _ _ _ _ _ q2507 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999997) q2315
                            have q2510 := Oom.fuse_right _ _ _ _ _ _ q2480 q1439 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2511 := Oom.fuse_cancel _ _ _ _ _ _ q2510 q1486 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2512 := Oom.fuse_both _ _ _ _ _ _ q2511 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) q770
                            have q2516 := fun (q2489 : Oom.Miss false q1487 → False)
                              (q2490 : Oom.Miss false q1370 → Oom.Miss false q1489 → Oom.Miss false q1221 → Oom.Miss false q1491 → Oom.Miss false q1492 → Oom.Miss true q2287 → Oom.Miss true q2288 → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.negSucc 0) q1486 q2363)) → Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot
                              (Int.negSucc 0) q1486 q2326)) → False) (q2491 : Oom.Miss false q1370) (q2492 : Oom.Miss false q1443) (q2493 : Oom.Miss false q1221) (q2494 : Oom.Miss false q1444) (q2495 : Oom.Miss false q1445)
                              (q2496 : Oom.Miss true q2287) (q2497 : Oom.Miss true q2288) (q2498 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.negSucc 0) q1439 q2363)))
                              (q2499 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q1439 q2326))) => have q2501 := (fun (q2500 : Oom.Miss false q1487) => q2489 q2500 :);
                              have q2515 := (fun (q2502 : Oom.Holds false q1487) => have q2503 := (Oom.fuse_pos _ _ _ _ _ _ q1506 rfl rfl rfl false _ q2492 q2502 :);
                              have q2504 := (Oom.fuse_pos _ _ _ _ _ _ q1510 rfl rfl rfl false _ q2494 q2502 :); have q2505 := (Oom.fuse_pos _ _ _ _ _ _ q1514 rfl rfl rfl false _ q2495 q2502 :); have q2509 := (Oom.fuse_pos _ _ _ _ _ _ q2508
                              (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2498 q2502 :); have q2513 := (Oom.fuse_pos _ _ _ _ _ _ q2512 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) true _ q2499 q2502 :); (q2490 q2491 q2503 q2493 q2504 q2505 q2496 q2497 q2509 q2513 :) :); (Oom.pivot _ _ q2501 q2515 :)
                            have q2533 := Oom.fuse_right _ _ _ _ _ _ q2469 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2534 := Oom.fuse_right _ _ _ _ _ _ q2533 q1486 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2535 := Oom.fuse_cancel _ _ _ _ _ _ q2534 q1523 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2536 := Oom.fuse_both _ _ _ _ _ _ q2535 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999997) q2315
                            have q2538 := Oom.fuse_right _ _ _ _ _ _ q2479 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2539 := Oom.fuse_right _ _ _ _ _ _ q2538 q1486 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2540 := Oom.fuse_cancel _ _ _ _ _ _ q2539 q1523 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2541 := Oom.fuse_both _ _ _ _ _ _ q2540 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) q770
                            have q2545 := fun (q2517 : Oom.Miss false q1524 → Oom.Miss false q1370 → Oom.Miss false q1489 → False) (q2518 : Oom.Miss false q1221 → Oom.Miss false q1527 → Oom.Miss false q1528 → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999998) Oom.dotU q1530) → Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1532) → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.negSucc 0) q1523 q2362)) → Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot
                              (Int.negSucc 0) q1523 q2325)) → False) (q2519 : Oom.Miss false q1370) (q2520 : Oom.Miss false q1489) (q2521 : Oom.Miss false q1221) (q2522 : Oom.Miss false q1491) (q2523 : Oom.Miss false q1492)
                              (q2524 : Oom.Miss true q2287) (q2525 : Oom.Miss true q2288) (q2526 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.negSucc 0) q1486 q2363)))
                              (q2527 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q1486 q2326))) => have q2529 := (fun (q2528 : Oom.Miss false q1524) =>
                              q2517 q2528 q2519 q2520 :); have q2544 := (fun (q2530 : Oom.Holds false q1524) => have q2531 := (Oom.fuse_pos _ _ _ _ _ _ q1547 rfl rfl rfl false _ q2522 q2530 :);
                              have q2532 := (Oom.fuse_pos _ _ _ _ _ _ q1552 rfl rfl rfl false _ q2523 q2530 :); have q2537 := (Oom.fuse_pos _ _ _ _ _ _ q2536 rfl rfl rfl true _ q2526 q2530 :);
                              have q2542 := (Oom.fuse_pos _ _ _ _ _ _ q2541 rfl rfl rfl true _ q2527 q2530 :); (q2518 q2521 q2531 q2532 (@Oom.fuse_pos _ _ _ _ q1524 q2287 (@Oom.fuse_both _ _ _ q1530 _ q1254 q1556 _ _ _ _ rfl)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2524 q2530) (@Oom.fuse_pos _ _ _ _ q1524 q2288 (@Oom.fuse_both _ _ _ q1532 _ q1252 q1560 _ _ _ _ rfl) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2525 q2530) q2537 q2542 :) :); (Oom.pivot _ _ q2529 q2544 :)
                            have q2560 := Oom.fuse_right _ _ _ _ _ _ q2469 q1523 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2561 := Oom.fuse_cancel _ _ _ _ _ _ q2560 q1571 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2562 := Oom.fuse_both _ _ _ _ _ _ q2561 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999997) q2315
                            have q2564 := Oom.fuse_right _ _ _ _ _ _ q2479 q1523 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2565 := Oom.fuse_cancel _ _ _ _ _ _ q2564 q1571 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2566 := Oom.fuse_both _ _ _ _ _ _ q2565 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) q770
                            have q2570 := fun (q2546 : Oom.Miss false q1572 → False) (q2547 : Oom.Miss false q1221 → Oom.Miss false q1574 → Oom.Miss false q1576 → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999998) Oom.dotU q1577) → Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1578) → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.negSucc 0) q1571 q2362)) → Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot
                              (Int.negSucc 0) q1571 q2325)) → False) (q2548 : Oom.Miss false q1221) (q2549 : Oom.Miss false q1527) (q2550 : Oom.Miss false q1528) (q2551 : Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999998) Oom.dotU q1530)) (q2552 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1532)) (q2553 : Oom.Miss true
                              (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.negSucc 0) q1523 q2362))) (q2554 : Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q1523 q2325))) => have q2556 := (fun (q2555 : Oom.Miss false q1572) => q2546 q2555 :); have q2569 := (fun
                              (q2557 : Oom.Holds false q1572) => have q2558 := (Oom.fuse_pos _ _ _ _ _ _ q1590 rfl rfl rfl false _ q2549 q2557 :); have q2559 := (Oom.fuse_pos _ _ _ _ _ _ q1594 rfl rfl rfl false _ q2550 q2557 :);
                              have q2563 := (Oom.fuse_pos _ _ _ _ _ _ q2562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2553 q2557 :); have q2567 := (Oom.fuse_pos _ _ _ _ _ _ q2566 (@Eq.refl Bool true)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2554 q2557 :); (q2547 q2548 q2558 q2559 (@Oom.fuse_pos _ _ _ _ q1572 _ (@Oom.fuse_both _ _ _ q1577 _ q1530 q1598 _ _ _ _ rfl) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2551 q2557) (@Oom.fuse_pos _ _ _ _ q1572 _ (@Oom.fuse_both _ _ _ q1578 _ q1532 q1603 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) _ _ q2552 q2557) q2563 q2567 :) :); (Oom.pivot _ _ q2556 q2569 :)
                            have q2584 := Oom.fuse_right _ _ _ _ _ _ q2468 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2585 := Oom.fuse_right _ _ _ _ _ _ q2584 q1571 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2586 := Oom.fuse_cancel _ _ _ _ _ _ q2585 q1612 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2587 := Oom.fuse_both _ _ _ _ _ _ q2586 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999997) q2315
                            have q2589 := Oom.fuse_right _ _ _ _ _ _ q2478 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2590 := Oom.fuse_right _ _ _ _ _ _ q2589 q1571 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2591 := Oom.fuse_cancel _ _ _ _ _ _ q2590 q1612 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2592 := Oom.fuse_both _ _ _ _ _ _ q2591 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) q770
                            have q2596 := fun (q2571 : Oom.Miss false q1613 → Oom.Miss false q1221 → Oom.Miss false q1574 → False) (q2572 : Oom.Miss false q1616 → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999998) Oom.dotU q1618) → Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1620) → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.negSucc 0) q1612 q2361)) → Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot
                              (Int.negSucc 0) q1612 q2324)) → False) (q2573 : Oom.Miss false q1221) (q2574 : Oom.Miss false q1574) (q2575 : Oom.Miss false q1576) (q2576 : Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999998) Oom.dotU q1577)) (q2577 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1578)) (q2578 : Oom.Miss true
                              (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.negSucc 0) q1571 q2362))) (q2579 : Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q1571 q2325))) => have q2581 := (fun (q2580 : Oom.Miss false q1613) => q2571 q2580 q2573 q2574 :); have q2595 := (fun
                              (q2582 : Oom.Holds false q1613) => have q2583 := (Oom.fuse_pos _ _ _ _ _ _ q1633 rfl rfl rfl false _ q2575 q2582 :); have q2588 := (Oom.fuse_pos _ _ _ _ _ _ q2587 rfl rfl rfl true _ q2578 q2582 :);
                              have q2593 := (Oom.fuse_pos _ _ _ _ _ _ q2592 rfl rfl rfl true _ q2579 q2582 :); (q2572 q2583 (@Oom.fuse_pos _ _ _ _ q1613 _ (@Oom.fuse_both _ _ _ q1618 _ q1577 q1638 _ _ _ _ rfl) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2576 q2582) (@Oom.fuse_pos _ _ _ _ q1613 _ (@Oom.fuse_both _ _ _ q1620 _ q1578 q1643 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) _ _ q2577 q2582) q2588 q2593 :) :); (Oom.pivot _ _ q2581 q2595 :)
                            let q2599 := Oom.dot (Int.negSucc 0) q1654 q2361
                            let q2600 := Oom.dot (Int.negSucc 0) q1654 q2324
                            have q2610 := Oom.fuse_right _ _ _ _ _ _ q2468 q1612 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2611 := Oom.fuse_cancel _ _ _ _ _ _ q2610 q1654 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2612 := Oom.fuse_both _ _ _ _ _ _ q2611 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999997) q2315
                            have q2614 := Oom.fuse_right _ _ _ _ _ _ q2478 q1612 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2615 := Oom.fuse_cancel _ _ _ _ _ _ q2614 q1654 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2616 := Oom.fuse_both _ _ _ _ _ _ q2615 Oom.dotU (Int.negSucc 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999996) q770
                            have q2620 := fun (q2597 : Oom.Miss false q1655 → False) (q2598 : Oom.Miss false q1658 → Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999998) Oom.dotU q1659) → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1660) → Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU q2599) → Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU q2600) → False) (q2601 : Oom.Miss false q1616) (q2602 : Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999998) Oom.dotU q1618)) (q2603 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1620)) (q2604 : Oom.Miss true
                              (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU (Oom.dot (Int.negSucc 0) q1612 q2361))) (q2605 : Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 0) q1612 q2324))) => have q2607 := (fun (q2606 : Oom.Miss false q1655) => q2597 q2606 :); have q2619 := (fun
                              (q2608 : Oom.Holds false q1655) => have q2609 := (Oom.fuse_pos _ _ _ _ _ _ q1670 rfl rfl rfl false _ q2601 q2608 :); have q2613 := (Oom.fuse_pos _ _ _ _ _ _ q2612 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) true _ q2604 q2608 :); have q2617 := (Oom.fuse_pos _ _ _ _ _ _ q2616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2605 q2608 :); (q2598 q2609
                              (@Oom.fuse_pos _ _ _ _ q1655 _ (@Oom.fuse_both _ _ _ q1659 _ q1618 q1674 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2602 q2608) (@Oom.fuse_pos _ _ _ _ q1655 _
                              (@Oom.fuse_both _ _ _ q1660 _ q1620 q1679 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2603 q2608) q2613 q2617 :) :); (Oom.pivot _ _ q2607 q2619 :)
                            have q2632 := Oom.fuse_left _ _ _ _ _ _ q2468 q1654 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2633 := Oom.fuse_cancel _ _ _ _ _ _ q2632 q1689 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2634 := Oom.fuse_both _ _ _ _ _ _ q2633 Oom.dotU (Int.ofNat 2) (Int.negSucc 9999999999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999997) rfl
                            have q2636 := Oom.fuse_left _ _ _ _ _ _ q2478 q1654 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2637 := Oom.fuse_cancel _ _ _ _ _ _ q2636 q1689 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2638 := Oom.fuse_both _ _ _ _ _ _ q2637 Oom.dotU (Int.ofNat 3) (Int.negSucc 9999999999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999996) rfl
                            have q2641 := Oom.fuse_both _ _ _ _ _ _ q1709 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999) rfl
                            have q2643 := Oom.fuse_both _ _ _ _ _ _ q1713 Oom.dotU (Int.ofNat 1) (Int.negSucc 9999999999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999998) rfl
                            have q2645 := Oom.fuse_both _ _ _ _ _ _ q1717 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999) rfl
                            have q2648 := fun (q2621 : Oom.Miss false q1690 → False) (q2622 : Oom.Miss false q1658 → Oom.Miss false q1692 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1693) → Oom.Miss true (Oom.dot
                              (Int.ofNat 1) Oom.dotU q1694) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1695) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q1689 q2599)) → Oom.Miss true (Oom.dot
                              (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q1689 q2600)) → False) (q2623 : Oom.Miss false q1658) (q2624 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999998) Oom.dotU q1659))
                              (q2625 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999999) Oom.dotU q1660)) (q2626 : Oom.Miss true (Oom.dot
                              (Int.negSucc 9999999999999999999999999999999999999999997) Oom.dotU q2599)) (q2627 : Oom.Miss true (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999996) Oom.dotU q2600)) => have q2629 := (fun
                              (q2628 : Oom.Miss false q1690) => q2621 q2628 :); have q2640 := (Oom.weaken true false (Int.negSucc 9999999999999999999999999999999999999999999) (Int.negSucc 0) q1657 rfl q2623 :); have q2647 := (fun
                              (q2630 : Oom.Holds false q1690) => have q2631 := (Oom.fuse_pos _ _ _ _ _ _ q1705 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2630 :); have q2635 := (Oom.fuse_pos _ _ _ _ _ _ q2634
                              (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2626 q2630 :); have q2639 := (Oom.fuse_pos _ _ _ _ _ _ q2638 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) true _ q2627 q2630 :); have q2642 := (Oom.fuse_pos _ _ _ _ _ _ q2641 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2640 q2630 :);
                              have q2644 := (Oom.fuse_pos _ _ _ _ _ _ q2643 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2624 q2630 :); have q2646 := (Oom.fuse_pos _ _ _ _ _ _ q2645 (@Eq.refl Bool true)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2625 q2630 :); (q2622 q2623 q2631 q2642 q2644 q2646 q2635 q2639 :) :); (Oom.pivot _ _ q2629 q2647 :)
                            have q2661 := Oom.fuse_right _ _ _ _ _ _ q2468 q1654 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2662 := Oom.fuse_right _ _ _ _ _ _ q2661 q1689 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2663 := Oom.fuse_cancel _ _ _ _ _ _ q2662 q1750 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2664 := Oom.fuse_both _ _ _ _ _ _ q2663 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                            have q2666 := Oom.fuse_right _ _ _ _ _ _ q2478 q1654 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2667 := Oom.fuse_right _ _ _ _ _ _ q2666 q1689 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2668 := Oom.fuse_cancel _ _ _ _ _ _ q2667 q1750 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2669 := Oom.fuse_both _ _ _ _ _ _ q2668 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                            have q2673 := fun (q2649 : Oom.Miss false q1751 → Oom.Miss false q1658 → Oom.Miss false q1692 → False) (q2650 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1753) → Oom.Miss true (Oom.dot
                              (Int.ofNat 1) Oom.dotU q1754) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1755) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q1750 q2361)) → Oom.Miss true (Oom.dot
                              (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q1750 q2324)) → False) (q2651 : Oom.Miss false q1658) (q2652 : Oom.Miss false q1692) (q2653 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1693))
                              (q2654 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1694)) (q2655 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1695)) (q2656 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                              (Int.negSucc 0) q1689 q2599))) (q2657 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q1689 q2600))) => have q2659 := (fun (q2658 : Oom.Miss false q1751) => q2649 q2658 q2651 q2652 :);
                              have q2672 := (fun (q2660 : Oom.Holds false q1751) => have q2665 := (Oom.fuse_pos _ _ _ _ _ _ q2664 rfl rfl rfl true _ q2656 q2660 :);
                              have q2670 := (Oom.fuse_pos _ _ _ _ _ _ q2669 rfl rfl rfl true _ q2657 q2660 :); (q2650 (@Oom.fuse_pos _ _ _ _ q1751 _ (@Oom.fuse_both _ _ _ q1753 _ q1693 q1767 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
                              (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2653 q2660) (@Oom.fuse_pos _ _ _ _ q1751 _ (@Oom.fuse_both _ _ _ q1754 _ q1694 q1772 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2654 q2660) (@Oom.fuse_pos _ _ _ _ q1751 _ (@Oom.fuse_both _ _ _ q1755 _ q1695 q1777 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) _ _ q2655 q2660) q2665 q2670 :) :); (Oom.pivot _ _ q2659 q2672 :)
                            let q2676 := Oom.dot (Int.ofNat 0) Oom.dotU q1791
                            let q2677 := Oom.dot (Int.ofNat 1) Oom.dotU q1793
                            let q2678 := Oom.dot (Int.ofNat 0) Oom.dotU q1795
                            have q2687 := Oom.fuse_right _ _ _ _ _ _ q2468 q1750 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2688 := Oom.fuse_cancel _ _ _ _ _ _ q2687 q1788 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2689 := Oom.fuse_both _ _ _ _ _ _ q2688 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                            have q2691 := Oom.fuse_right _ _ _ _ _ _ q2478 q1750 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2692 := Oom.fuse_cancel _ _ _ _ _ _ q2691 q1788 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2693 := Oom.fuse_both _ _ _ _ _ _ q2692 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                            have q2695 := Oom.fuse_both _ _ _ _ _ _ q1805 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q2697 := Oom.fuse_both _ _ _ _ _ _ q1809 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                            have q2699 := Oom.fuse_both _ _ _ _ _ _ q1813 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q2702 := fun (q2674 : Oom.Miss false q1789 → False) (q2675 : Oom.Miss true q2676 → Oom.Miss true q2677 → Oom.Miss true q2678 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                              (Int.negSucc 0) q1788 q2361)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q1788 q2324)) → False) (q2679 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1753))
                              (q2680 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1754)) (q2681 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1755)) (q2682 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                              (Int.negSucc 0) q1750 q2361))) (q2683 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q1750 q2324))) => have q2685 := (fun (q2684 : Oom.Miss false q1789) => q2674 q2684 :);
                              have q2701 := (fun (q2686 : Oom.Holds false q1789) => have q2690 := (Oom.fuse_pos _ _ _ _ _ _ q2689 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2682 q2686 :);
                              have q2694 := (Oom.fuse_pos _ _ _ _ _ _ q2693 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2683 q2686 :); have q2696 := (Oom.fuse_pos _ _ _ _ _ _ q2695 (@Eq.refl Bool true)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2679 q2686 :); have q2698 := (Oom.fuse_pos _ _ _ _ _ _ q2697 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2680 q2686 :);
                              have q2700 := (Oom.fuse_pos _ _ _ _ _ _ q2699 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2681 q2686 :); (q2675 q2696 q2698 q2700 q2690 q2694 :) :); (Oom.pivot _ _ q2685 q2701 :)
                            let q2705 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1822 (Oom.dot (Int.negSucc 0) q1788 q2323))
                            have q2714 := Oom.fuse_right _ _ _ _ _ _ q2467 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2715 := Oom.fuse_left _ _ _ _ _ _ q2714 q1788 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2716 := Oom.fuse_cancel _ _ _ _ _ _ q2715 q1822 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2717 := Oom.fuse_both _ _ _ _ _ _ q2716 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                            have q2719 := Oom.fuse_right _ _ _ _ _ _ q2477 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2720 := Oom.fuse_left _ _ _ _ _ _ q2719 q1788 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2721 := Oom.fuse_cancel _ _ _ _ _ _ q2720 q1822 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2722 := Oom.fuse_both _ _ _ _ _ _ q2721 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                            have q2725 := fun (q2703 : Oom.Miss false q1823 → False) (q2704 : Oom.Miss true q2676 → Oom.Miss true q2677 → Oom.Miss true q2678 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1822
                              (Oom.dot (Int.negSucc 0) q1788 q2360))) → Oom.Miss true q2705 → False) (q2706 : Oom.Miss true q2676) (q2707 : Oom.Miss true q2677) (q2708 : Oom.Miss true q2678) (q2709 : Oom.Miss true (Oom.dot
                              (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q1788 q2361))) (q2710 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q1788 q2324))) => have q2712 := (fun
                              (q2711 : Oom.Miss false q1823) => q2703 q2711 :); have q2724 := (fun (q2713 : Oom.Holds false q1823) => have q2718 := (Oom.fuse_pos _ _ _ _ _ _ q2717 rfl rfl rfl true _ q2709 q2713 :);
                              have q2723 := (Oom.fuse_pos _ _ _ _ _ _ q2722 rfl rfl rfl true _ q2710 q2713 :); (q2704 q2706 q2707 q2708 q2718 q2723 :) :); (Oom.pivot _ _ q2712 q2724 :)
                            let q2727 := Oom.L (width (Fin (Level.n l) → Fin (Level.n l)))
                            let q2728 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2727 q2360)
                            let q2730 := Oom.dot (Int.ofNat 1) q1822 q1791
                            let q2731 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2727 q2730)
                            have q2740 := Oom.fuse_right _ _ _ _ _ _ q129 q425 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                            have q2741 := Oom.fuse_right _ _ _ _ _ _ q2740 q575 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2742 := Oom.fuse_left _ _ _ _ _ _ q2741 q1788 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2743 := Oom.fuse_left _ _ _ _ _ _ q2742 q1822 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2744 := Oom.fuse_cancel _ _ _ _ _ _ q2743 q2727 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2745 := Oom.fuse_both _ _ _ _ _ _ q2744 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                            have q2748 := fun (q2726 : Oom.Miss false q2728 → False) (q2729 : Oom.Miss true q2676 → Oom.Miss true q2677 → Oom.Miss true q2678 → Oom.Miss true q2731 → Oom.Miss true q2705 → False) (q2732 : Oom.Miss true q2676)
                              (q2733 : Oom.Miss true q2677) (q2734 : Oom.Miss true q2678) (q2735 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1822 (Oom.dot (Int.negSucc 0) q1788 q2360))))
                              (q2736 : Oom.Miss true q2705) => have q2738 := (fun (q2737 : Oom.Miss false q2728) => q2726 q2737 :); have q2747 := (fun (q2739 : Oom.Holds false q2728) =>
                              have q2746 := (Oom.fuse_pos _ _ _ _ _ _ q2745 rfl rfl rfl true _ q2735 q2739 :); (q2729 q2732 q2733 q2734 q2746 q2736 :) :); (Oom.pivot _ _ q2738 q2747 :)
                            have q2749 := @Finite.of_fintype (Fin (Level.n l)) (Fin.fintype (Level.n l))
                            have q2751 := fun (q2750 : Fin (Level.n l)) => @instFinitePinFin (Level.n l)
                            have q2752 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_pi _ _ _ q2749 q2751))
                            have q2753 := Oom.fuse_right _ _ _ _ _ _ q894 q575 (Int.ofNat 1) (Int.negSucc 0) rfl
                            let q2754 := Oom.L (tally fun (i : Fin (Level.n l)) => width (Fin (Level.n l)))
                            have q2755 := Oom.fuse_left _ _ _ _ _ _ q2753 q2754 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2756 := Oom.fuse_cancel _ _ _ _ _ _ q2755 q2727 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2757 := Oom.fuse_both _ _ _ _ _ _ q2756 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2758 := @Eq.refl ℕ (@Finset.sum (Fin (Level.n l)) ℕ _ (@Finset.univ (Fin (Level.n l)) (Fintype.ofFinite (Fin (Level.n l)))) (fun i => width (Fin (Level.n l))))
                            have q2759 := Oom.eq_le (tally fun (i : Fin (Level.n l)) => width (Fin (Level.n l))) _ q2758
                            let q2761 := Nat.card (Fin (Level.n l))
                            let q2762 := Oom.L (q2761 * peak fun (i : Fin (Level.n l)) => width (Fin (Level.n l)))
                            let q2763 := Oom.L (peak fun (i : Fin (Level.n l)) => width (Fin (Level.n l)))
                            have q2766 := fun (q2760 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2762 (Oom.dot (Int.ofNat 1) q2763 (Oom.dot (Int.ofNat 1) (Oom.L q2761) Oom.dotZ))))) (q2764 : Oom.Miss false
                              (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2762 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q2761 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2762 _ _ _
                              (@Oom.Order.step _ _ _ q2763 _ _ rfl) rfl) q2760) q2764
                            have q2767 := Oom.fuse_left _ _ _ _ _ _ q2753 (Oom.L q2761) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2768 := Oom.fuse_left _ _ _ _ _ _ q2767 q2763 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2769 := Oom.fuse_cancel _ _ _ _ _ _ q2768 q2762 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2770 := Oom.fuse_both _ _ _ _ _ _ q2769 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2771 := Oom.fuse_left _ _ _ _ _ _ q928 q575 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2772 := Oom.fuse_left _ _ _ _ _ _ q2771 (Oom.L q2761) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2773 := Oom.fuse_cancel _ _ _ _ _ _ q2772 q2763 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2774 := Oom.fuse_both _ _ _ _ _ _ q2773 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2775 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin (Level.n l)))
                            let q2776 := 2 ^ l.d
                            have q2777 := Oom.Laws.L_leRow _ _ (Oom.eq_le (Level.n l) _ (@Eq.refl ℕ q2776))
                            have q2778 := Oom.fuse_cancel _ _ _ _ _ _ q129 q575 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2779 := Oom.fuse_cancel _ _ _ _ _ _ q2778 (Oom.V l.d) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2780 := Oom.fuse_both _ _ _ _ _ _ q2779 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q2781 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V l.d) (Oom.dot (Int.ofNat 1) q575 Oom.dotZ))) (Oom.Laws.V_le _ _ (@Level.d_top c l))
                            have q2782 := Oom.fuse_pos _ _ _ _ _ _ q2780 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2781
                            have q2783 := Oom.fuse_left _ _ _ _ _ _ q2379 (Oom.V l.d) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2784 := Oom.fuse_cancel _ _ _ _ _ _ q2783 (Oom.L q2776) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2785 := Oom.fuse_both _ _ _ _ _ _ q2784 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2786 := Oom.fuse_neg _ _ _ _ _ _ q2785 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2782
                            have q2787 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2776) (Oom.dot (Int.ofNat 1) (Oom.V l.d) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _
                              (@Eq.refl ℕ q2776)) q2786
                            have q2788 := Oom.fuse_cancel _ _ _ _ _ _ q2778 (Oom.L q2776) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2789 := Oom.fuse_both _ _ _ _ _ _ q2788 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q2790 := Oom.fuse_pos _ _ _ _ _ _ q2789 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2787)
                            have q2791 := Oom.fuse_left _ _ _ _ _ _ q2379 (Oom.L q2776) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2792 := Oom.fuse_cancel _ _ _ _ _ _ q2791 (Oom.L (Level.n l)) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2793 := Oom.fuse_both _ _ _ _ _ _ q2792 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2794 := Oom.fuse_neg _ _ _ _ _ _ q2793 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2790
                            have q2795 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Level.n l)) (Oom.dot (Int.ofNat 1) (Oom.L q2776) Oom.dotZ)))) _ q2777 q2794
                            have q2796 := Oom.fuse_cancel _ _ _ _ _ _ q2778 (Oom.L (Level.n l)) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2797 := Oom.fuse_both _ _ _ _ _ _ q2796 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q2798 := Oom.fuse_pos _ _ _ _ _ _ q2797 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2795)
                            have q2799 := Oom.fuse_left _ _ _ _ _ _ q2379 (Oom.L (Level.n l)) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2800 := Oom.fuse_cancel _ _ _ _ _ _ q2799 (Oom.L q2761) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2801 := Oom.fuse_both _ _ _ _ _ _ q2800 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2802 := Oom.fuse_neg _ _ _ _ _ _ q2801 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2798
                            have q2803 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2761) (Oom.dot (Int.ofNat 1) (Oom.L (Level.n l)) Oom.dotZ)))) _ q2775 q2802
                            have q2804 := Oom.fuse_cancel _ _ _ _ _ _ q2778 (Oom.L q2761) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2805 := Oom.fuse_both _ _ _ _ _ _ q2804 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q2806 := Oom.fuse_pos _ _ _ _ _ _ q2805 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2803)
                            have q2808 := fun (q2807 : Fin (Level.n l)) => Nat.le_refl (width (Fin (Level.n l)))
                            have q2809 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin (Level.n l)))
                            have q2810 := Oom.Push.cLog _ _ (Oom.eq_le (Level.n l) _ (@Eq.refl ℕ q2776))
                            have q2811 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two l.d))
                            have q2812 := Oom.fuse_cancel _ _ _ _ _ _ q895 (Oom.L (Nat.clog 2 q2776)) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2813 := Oom.fuse_both _ _ _ _ _ _ q2812 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2814 := Oom.fuse_neg _ _ _ _ _ _ q2813 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q947
                            have q2815 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q2776)) (Oom.dot (Int.ofNat 1) q637 Oom.dotZ)))) _ q2811 q2814
                            have q2816 := Oom.fuse_cancel _ _ _ _ _ _ q928 (Oom.L (Nat.clog 2 q2776)) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2817 := Oom.fuse_both _ _ _ _ _ _ q2816 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2818 := Oom.fuse_pos _ _ _ _ _ _ q2817 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2815)
                            have q2819 := Oom.fuse_left _ _ _ _ _ _ q894 (Oom.L (Nat.clog 2 q2776)) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2820 := Oom.fuse_cancel _ _ _ _ _ _ q2819 (Oom.L (Nat.clog 2 (Level.n l))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2821 := Oom.fuse_both _ _ _ _ _ _ q2820 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2822 := Oom.fuse_neg _ _ _ _ _ _ q2821 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2818
                            have q2823 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Level.n l))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q2776)) Oom.dotZ)))) _
                              (Oom.Laws.L_leRow _ _ q2810) q2822
                            have q2824 := Oom.fuse_cancel _ _ _ _ _ _ q928 (Oom.L (Nat.clog 2 (Level.n l))) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2825 := Oom.fuse_both _ _ _ _ _ _ q2824 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q2826 := Oom.fuse_pos _ _ _ _ _ _ q2825 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2823)
                            have q2827 := Oom.fuse_left _ _ _ _ _ _ q894 (Oom.L (Nat.clog 2 (Level.n l))) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2828 := Oom.fuse_cancel _ _ _ _ _ _ q2827 (Oom.L (width (Fin (Level.n l)))) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2829 := Oom.fuse_both _ _ _ _ _ _ q2828 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2830 := Oom.fuse_neg _ _ _ _ _ _ q2829 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2826
                            have q2831 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (Fin (Level.n l)))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2
                              (Level.n l))) Oom.dotZ)))) _ q2809 q2830
                            have q2832 := Oom.fuse_cancel _ _ _ _ _ _ q928 (Oom.L (width (Fin (Level.n l)))) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2833 := Oom.fuse_both _ _ _ _ _ _ q2832 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q2834 := Oom.fuse_pos _ _ _ _ _ _ q2833 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2831)
                            have q2835 := Oom.fuse_left _ _ _ _ _ _ q894 (Oom.L (width (Fin (Level.n l)))) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2836 := Oom.fuse_cancel _ _ _ _ _ _ q2835 q2763 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2837 := Oom.fuse_both _ _ _ _ _ _ q2836 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2838 := Oom.fuse_neg _ _ _ _ _ _ q2837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2834
                            have q2839 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2763 (Oom.dot (Int.ofNat 1) (Oom.L (width (Fin (Level.n l)))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                              (peak_le q2808)) q2838
                            have q2840 := Oom.fuse_pos _ _ _ _ _ _ q2774 rfl rfl rfl true _ q2806 (Oom.FM.Forward.toHolds _ _ q2839)
                            have q2841 := Oom.fuse_neg _ _ _ _ _ _ q2770 rfl rfl rfl false false q2840
                            have q2842 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                            have q2843 := Oom.fuse_cancel _ _ _ _ _ _ q2842 q93 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2844 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q2845 := Oom.fuse_both _ _ _ _ _ _ q2843 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q2844
                            have q2846 := Oom.fuse_pos _ _ _ _ _ _ q2845 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q957
                            have q2847 := Oom.fuse_right _ _ _ _ _ _ q449 q93 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) rfl
                            have q2848 := Oom.fuse_cancel _ _ _ _ _ _ q2847 q425 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2849 := Oom.fuse_both _ _ _ _ _ _ q2848 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q2850 := Oom.fuse_pos _ _ _ _ _ _ q2849 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2846 q924
                            have q2851 := Oom.fuse_both _ _ _ _ _ _ q511 q425 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                            have q2852 := Oom.fuse_cancel _ _ _ _ _ _ q2851 q493 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2853 := Oom.fuse_both _ _ _ _ _ _ q2852 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q2854 := Oom.fuse_pos _ _ _ _ _ _ q2853 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2850 q1345
                            have q2855 := Oom.fuse_right _ _ _ _ _ _ q2240 q493 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                            have q2856 := Oom.fuse_cancel _ _ _ _ _ _ q2855 q575 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2857 := Oom.fuse_both _ _ _ _ _ _ q2856 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q2858 := Oom.fuse_pos _ _ _ _ _ _ q2857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2854 q1350
                            have q2859 := Oom.fuse_cancel _ _ _ _ _ _ q2753 q2762 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2860 := Oom.fuse_both _ _ _ _ _ _ q2859 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q2861 := Oom.fuse_neg _ _ _ _ _ _ q2860 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2858
                            have q2862 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2766 q2841 q2861)
                            have q2863 := Oom.fuse_cancel _ _ _ _ _ _ q928 q575 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2864 := Oom.fuse_cancel _ _ _ _ _ _ q2863 q2762 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2865 := Oom.fuse_both _ _ _ _ _ _ q2864 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q2866 := Oom.fuse_pos _ _ _ _ _ _ q2865 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2862
                            have q2867 := Oom.fuse_left _ _ _ _ _ _ q2753 q2762 (Int.ofNat 1) (Int.ofNat 1) rfl
                            let q2868 := @Oom.L (@Finset.sum (Fin (Level.n l)) ℕ _ (@Finset.univ (Fin (Level.n l)) (Fintype.ofFinite (Fin (Level.n l)))) (fun i => width (Fin (Level.n l))))
                            have q2869 := Oom.fuse_cancel _ _ _ _ _ _ q2867 q2868 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2870 := Oom.fuse_both _ _ _ _ _ _ q2869 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2871 := Oom.fuse_neg _ _ _ _ _ _ q2870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2866
                            have q2872 := @Oom.sum_bound (Fin (Level.n l)) (Fintype.ofFinite (Fin (Level.n l))) (fun i => width (Fin (Level.n l)))
                            have q2873 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2868 (Oom.dot (Int.ofNat 1) q2762 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2872) q2871
                            have q2874 := Oom.fuse_cancel _ _ _ _ _ _ q2863 q2868 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2875 := Oom.fuse_both _ _ _ _ _ _ q2874 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q2876 := Oom.fuse_pos _ _ _ _ _ _ q2875 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2873)
                            have q2877 := Oom.fuse_left _ _ _ _ _ _ q2753 q2868 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2878 := Oom.fuse_cancel _ _ _ _ _ _ q2877 q2754 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2879 := Oom.fuse_both _ _ _ _ _ _ q2878 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2880 := Oom.fuse_neg _ _ _ _ _ _ q2879 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2876
                            have q2881 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2754 (Oom.dot (Int.ofNat 1) q2868 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2759) q2880
                            have q2882 := Oom.fuse_cancel _ _ _ _ _ _ q2863 q2754 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2883 := Oom.fuse_both _ _ _ _ _ _ q2882 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q2884 := Oom.fuse_pos _ _ _ _ _ _ q2883 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2881)
                            have q2885 := Oom.fuse_neg _ _ _ _ _ _ q2757 rfl rfl rfl false false q2884
                            have q2886 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2727 (Oom.dot (Int.ofNat 1) q2754 Oom.dotZ)))) _ q2752 q2885
                            let q2889 := Oom.dot (Int.ofNat 0) Oom.dotU q1842
                            let q2890 := Oom.dot (Int.ofNat 1) Oom.dotU q1844
                            let q2891 := Oom.dot (Int.ofNat 0) Oom.dotU q1846
                            have q2902 := fun (q2887 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) Oom.dotZ)) → False)
                              (q2888 : Oom.Miss true q2676 → Oom.Miss true q2889 → Oom.Miss true q2890 → Oom.Miss true q2891 → Oom.Miss true q2731 → Oom.Miss true q2705 → False) (q2892 : Oom.Miss true q2676) (q2893 : Oom.Miss true q2677)
                              (q2894 : Oom.Miss true q2678) (q2895 : Oom.Miss true q2731) (q2896 : Oom.Miss true q2705) => have q2898 := (fun (q2897 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                              (width Bool)) Oom.dotZ))) => q2887 q2897 :); have q2901 := (fun (q2899 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) Oom.dotZ))) => q2888 q2892
                              (@Oom.fuse_pos _ _ _ q2889 _ q2676 (@Oom.fuse_both _ _ _ q1842 _ q1791 q1856 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2892 q2899)
                              (@Oom.fuse_pos _ _ _ q2890 _ q2677 (@Oom.fuse_both _ _ _ q1844 _ q1793 q1860 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2893 q2899)
                              (@Oom.fuse_pos _ _ _ q2891 _ q2678 (@Oom.fuse_both _ _ _ q1846 _ q1795 q1864 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2894 q2899) q2895 q2896 :);
                              (Oom.pivot _ _ q2898 q2901 :)
                            let q2904 := width ((Fin (Level.n l) → Fin (Level.w l) → Bool) × (Fin (Level.n l) → Fin (Level.w l) → Bool))
                            let q2905 := Oom.L q2904
                            let q2906 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2905 q2323)
                            have q2917 := Oom.fuse_left _ _ _ _ _ _ q2413 q1788 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2918 := Oom.fuse_left _ _ _ _ _ _ q2917 q1822 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2919 := Oom.fuse_cancel _ _ _ _ _ _ q2918 q2905 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2920 := Oom.fuse_both _ _ _ _ _ _ q2919 Oom.dotU (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                            have q2923 := fun (q2903 : Oom.Miss false q2906 → False) (q2907 : Oom.Miss true q2676 → Oom.Miss true q2889 → Oom.Miss true q2890 → Oom.Miss true q2891 → Oom.Miss true q2731 → Oom.Miss true (Oom.dot
                              (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2905 q2730)) → False) (q2908 : Oom.Miss true q2676) (q2909 : Oom.Miss true q2889) (q2910 : Oom.Miss true q2890) (q2911 : Oom.Miss true q2891)
                              (q2912 : Oom.Miss true q2731) (q2913 : Oom.Miss true q2705) => have q2915 := (fun (q2914 : Oom.Miss false q2906) => q2903 q2914 :); have q2922 := (fun (q2916 : Oom.Holds false q2906) =>
                              have q2921 := (Oom.fuse_pos _ _ _ _ _ _ q2920 rfl rfl rfl true _ q2913 q2916 :); (q2907 q2908 q2909 q2910 q2911 q2912 q2921 :) :); (Oom.pivot _ _ q2915 q2922 :)
                            have q2925 := @Finite.of_fintype (Fin (Level.w l)) (Fin.fintype (Level.w l))
                            have q2927 := fun (q2926 : Fin (Level.w l)) => instFinitePinBool
                            have q2928 := fun (q2924 : Fin (Level.n l)) => @instFinitePinForall _ _ _ q2925 q2927
                            have q2929 := @width_prod _ _ _ _ (@instFinitePinForall _ _ _ q2749 q2928) (@instFinitePinForall _ _ _ q2749 q2928)
                            let q2930 := width (Fin (Level.n l) → Fin (Level.w l) → Bool)
                            have q2931 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2930 + q2930))
                            have q2932 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_pi _ _ _ q2749 q2928))
                            let q2934 := width (Fin (Level.w l) → Bool)
                            let q2935 := Oom.L (q2761 * peak fun (i : Fin (Level.n l)) => q2934)
                            let q2936 := Oom.L (peak fun (i : Fin (Level.n l)) => q2934)
                            have q2939 := fun (q2933 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2935 (Oom.dot (Int.ofNat 1) q2936 (Oom.dot (Int.ofNat 1) (Oom.L q2761) Oom.dotZ))))) (q2937 : Oom.Miss false
                              (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2935 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q2761 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2935 _ _ _
                              (@Oom.Order.step _ _ _ q2936 _ _ rfl) rfl) q2933) q2937
                            have q2940 := Oom.fuse_left _ _ _ _ _ _ q2380 (Oom.L q2761) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2941 := Oom.fuse_left _ _ _ _ _ _ q2940 q2936 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2942 := Oom.fuse_cancel _ _ _ _ _ _ q2941 q2935 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2943 := Oom.fuse_both _ _ _ _ _ _ q2942 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2944 := Oom.fuse_cancel _ _ _ _ _ _ q992 q854 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2945 := Oom.fuse_left _ _ _ _ _ _ q2944 (Oom.L q2761) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2946 := Oom.fuse_cancel _ _ _ _ _ _ q2945 q2936 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2947 := Oom.fuse_both _ _ _ _ _ _ q2946 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2949 := fun (q2948 : Fin (Level.n l)) => Nat.le_refl q2934
                            have q2950 := Oom.fuse_right _ _ _ _ _ _ q112 q854 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2951 := Oom.fuse_left _ _ _ _ _ _ q2950 (Oom.L q2934) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2952 := Oom.fuse_cancel _ _ _ _ _ _ q2951 q2936 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2953 := Oom.fuse_both _ _ _ _ _ _ q2952 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2954 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_pi _ _ _ q2925 q2927))
                            have q2955 := @Eq.refl ℕ (@Finset.sum (Fin (Level.w l)) ℕ _ (@Finset.univ (Fin (Level.w l)) (Fintype.ofFinite (Fin (Level.w l)))) (fun i => width Bool))
                            have q2956 := Oom.eq_le (tally fun (i : Fin (Level.w l)) => width Bool) _ q2955
                            let q2958 := Oom.L (Nat.card (Fin (Level.w l)) * peak fun (i : Fin (Level.w l)) => width Bool)
                            have q2961 := fun (q2957 : Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q2958 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (peak fun (i : Fin (Level.w l)) => width Bool))
                              (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (Nat.card (Fin (Level.w l)))) Oom.dotZ))))) (q2959 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2958 Oom.dotZ))) => And.left
                              (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2958 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q2957) q2959
                            have q2962 := Oom.fuse_left _ _ _ _ _ _ q2950 (Oom.L (Nat.card (Fin (Level.w l)))) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2963 := Oom.fuse_left _ _ _ _ _ _ q2962 (Oom.L (peak fun (i : Fin (Level.w l)) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                            have q2964 := Oom.fuse_cancel _ _ _ _ _ _ q2963 q2958 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2965 := Oom.fuse_both _ _ _ _ _ _ q2964 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2966 := Oom.fuse_left _ _ _ _ _ _ q129 q854 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2967 := Oom.fuse_left _ _ _ _ _ _ q2966 (Oom.L (Nat.card (Fin (Level.w l)))) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2968 := Oom.fuse_cancel _ _ _ _ _ _ q2967 (Oom.L (peak fun (i : Fin (Level.w l)) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2969 := Oom.fuse_both _ _ _ _ _ _ q2968 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2970 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin (Level.w l)))
                            have q2971 := Oom.fuse_cancel _ _ _ _ _ _ q129 q854 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q2972 := Oom.fuse_cancel _ _ _ _ _ _ q2971 (Oom.L (Level.w l)) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2973 := Oom.fuse_both _ _ _ _ _ _ q2972 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2974 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Level.w l)) (Oom.dot (Int.ofNat 1) q854 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl))
                            have q2975 := Oom.fuse_pos _ _ _ _ _ _ q2973 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2974
                            have q2976 := Oom.fuse_left _ _ _ _ _ _ q2950 (Oom.L (Level.w l)) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2977 := Oom.fuse_cancel _ _ _ _ _ _ q2976 (Oom.L (Nat.card (Fin (Level.w l)))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2978 := Oom.fuse_both _ _ _ _ _ _ q2977 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2979 := Oom.fuse_neg _ _ _ _ _ _ q2978 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2975
                            have q2980 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin (Level.w l)))) (Oom.dot (Int.ofNat 1) (Oom.L
                              (Level.w l)) Oom.dotZ)))) _ q2970 q2979
                            have q2981 := Oom.fuse_cancel _ _ _ _ _ _ q2971 (Oom.L (Nat.card (Fin (Level.w l)))) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2982 := Oom.fuse_both _ _ _ _ _ _ q2981 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q2983 := Oom.fuse_pos _ _ _ _ _ _ q2982 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2980)
                            have q2985 := fun (q2984 : Fin (Level.w l)) => Nat.le_refl (width Bool)
                            have q2986 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q2987 := Oom.fuse_cancel _ _ _ _ _ _ q2986 (Oom.L (peak fun (i : Fin (Level.w l)) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2988 := Oom.fuse_both _ _ _ _ _ _ q2987 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q2989 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q2990 := Oom.fuse_both _ _ _ _ _ _ q2989 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q2991 := Oom.fuse_pos _ _ _ _ _ _ q2990 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q1876)
                            have q2992 := Oom.fuse_neg _ _ _ _ _ _ q2988 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2991
                            have q2993 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin (Level.w l)) => width Bool)) (Oom.dot (Int.ofNat
                              (nat_lit 1)) (Oom.L (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q2985)) q2992
                            have q2994 := Oom.fuse_pos _ _ _ _ _ _ q2969 rfl rfl rfl true _ q2983 (Oom.FM.Forward.toHolds _ _ q2993)
                            have q2995 := Oom.fuse_neg _ _ _ _ _ _ q2965 rfl rfl rfl false false q2994
                            have q2996 := Oom.fuse_cancel _ _ _ _ _ _ q2950 q2958 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q2997 := Oom.fuse_both _ _ _ _ _ _ q2996 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q2998 := Oom.fuse_both _ _ _ _ _ _ q2971 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                            have q2999 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (l.d * c.s ^ shield 104 :))
                            have q3000 := Oom.fuse_pos _ _ _ _ _ _ q2998 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2999
                            have q3001 := Oom.fuse_neg _ _ _ _ _ _ q2997 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3000
                            have q3002 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2961 q2995 q3001)
                            have q3003 := Oom.fuse_cancel _ _ _ _ _ _ q2971 q2958 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q3004 := Oom.fuse_both _ _ _ _ _ _ q3003 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3005 := Oom.fuse_pos _ _ _ _ _ _ q3004 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3002
                            have q3006 := Oom.fuse_left _ _ _ _ _ _ q2950 q2958 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q3007 := Oom.fuse_cancel _ _ _ _ _ _ q3006 (@Oom.L (@Finset.sum (Fin (Level.w l)) ℕ _ (@Finset.univ (Fin (Level.w l)) (Fintype.ofFinite (Fin (Level.w l)))) (fun i => width Bool))) (Int.negSucc 0)
                              (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3008 := Oom.fuse_both _ _ _ _ _ _ q3007 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3009 := Oom.fuse_neg _ _ _ _ _ _ q3008 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3005
                            have q3010 := @Oom.sum_bound (Fin (Level.w l)) (Fintype.ofFinite (Fin (Level.w l))) (fun i => width Bool)
                            have q3011 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin (Level.w l)) ℕ _ (@Finset.univ (Fin (Level.w l)) (Fintype.ofFinite (Fin
                              (Level.w l)))) (fun i => width Bool))) (Oom.dot (Int.ofNat 1) q2958 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q3010) q3009
                            have q3012 := Oom.fuse_cancel _ _ _ _ _ _ q2971 (@Oom.L (@Finset.sum (Fin (Level.w l)) ℕ _ (@Finset.univ (Fin (Level.w l)) (Fintype.ofFinite (Fin (Level.w l)))) (fun i => width Bool))) (Int.ofNat 1)
                              (Int.negSucc 0) rfl
                            have q3013 := Oom.fuse_both _ _ _ _ _ _ q3012 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3014 := Oom.fuse_pos _ _ _ _ _ _ q3013 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3011)
                            have q3015 := Oom.fuse_left _ _ _ _ _ _ q2950 (@Oom.L (@Finset.sum (Fin (Level.w l)) ℕ _ (@Finset.univ (Fin (Level.w l)) (Fintype.ofFinite (Fin (Level.w l)))) (fun i => width Bool))) (Int.ofNat 1)
                              (Int.ofNat 1) rfl
                            have q3016 := Oom.fuse_cancel _ _ _ _ _ _ q3015 (Oom.L (tally fun (i : Fin (Level.w l)) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3017 := Oom.fuse_both _ _ _ _ _ _ q3016 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3018 := Oom.fuse_neg _ _ _ _ _ _ q3017 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3014
                            have q3019 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Fin (Level.w l)) => width Bool)) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum
                              (Fin (Level.w l)) ℕ _ (@Finset.univ (Fin (Level.w l)) (Fintype.ofFinite (Fin (Level.w l)))) (fun i => width Bool))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2956) q3018
                            have q3020 := Oom.fuse_cancel _ _ _ _ _ _ q2971 (Oom.L (tally fun (i : Fin (Level.w l)) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q3021 := Oom.fuse_both _ _ _ _ _ _ q3020 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3022 := Oom.fuse_pos _ _ _ _ _ _ q3021 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3019)
                            have q3023 := Oom.fuse_left _ _ _ _ _ _ q2950 (Oom.L (tally fun (i : Fin (Level.w l)) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q3024 := Oom.fuse_cancel _ _ _ _ _ _ q3023 (Oom.L q2934) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3025 := Oom.fuse_both _ _ _ _ _ _ q3024 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3026 := Oom.fuse_neg _ _ _ _ _ _ q3025 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3022
                            have q3027 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L q2934) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (tally fun (i : Fin
                              (Level.w l)) => width Bool)) Oom.dotZ)))) _ q2954 q3026
                            have q3028 := Oom.fuse_cancel _ _ _ _ _ _ q2971 (Oom.L q2934) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q3029 := Oom.fuse_both _ _ _ _ _ _ q3028 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3030 := Oom.fuse_pos _ _ _ _ _ _ q3029 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3027)
                            have q3031 := Oom.fuse_neg _ _ _ _ _ _ q2953 rfl rfl rfl false false q3030
                            have q3032 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2936 (Oom.dot (Int.ofNat 1) (Oom.L q2934) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q2949)) q3031
                            have q3033 := Oom.fuse_pos _ _ _ _ _ _ q2947 rfl rfl rfl true _ q2806 (Oom.FM.Forward.toHolds _ _ q3032)
                            have q3034 := Oom.fuse_neg _ _ _ _ _ _ q2943 rfl rfl rfl false false q3033
                            have q3035 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000)
                            have q3036 := Oom.fuse_right _ _ _ _ _ _ q3035 q425 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                            have q3037 := Oom.fuse_cancel _ _ _ _ _ _ q3036 q493 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q3038 := Oom.fuse_both _ _ _ _ _ _ q3037 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3039 := Oom.fuse_pos _ _ _ _ _ _ q3038 rfl rfl rfl true _ q963 q1345
                            have q3040 := Oom.fuse_right _ _ _ _ _ _ q953 q493 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                            have q3041 := Oom.fuse_cancel _ _ _ _ _ _ q3040 q575 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q3042 := Oom.fuse_both _ _ _ _ _ _ q3041 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3043 := Oom.fuse_pos _ _ _ _ _ _ q3042 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3039 q1350
                            have q3044 := Oom.fuse_both _ _ _ _ _ _ q2944 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                            have q3045 := Oom.fuse_pos _ _ _ _ _ _ q3044 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3043 q2999
                            have q3046 := Oom.fuse_cancel _ _ _ _ _ _ q2380 q2935 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q3047 := Oom.fuse_both _ _ _ _ _ _ q3046 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q3048 := Oom.fuse_neg _ _ _ _ _ _ q3047 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3045
                            have q3049 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2939 q3034 q3048)
                            have q3050 := Oom.fuse_cancel _ _ _ _ _ _ q2778 q854 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q3051 := Oom.fuse_cancel _ _ _ _ _ _ q3050 q2935 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q3052 := Oom.fuse_both _ _ _ _ _ _ q3051 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q3053 := Oom.fuse_pos _ _ _ _ _ _ q3052 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3049
                            have q3054 := Oom.fuse_left _ _ _ _ _ _ q2380 q2935 (Int.ofNat 1) (Int.ofNat 1) rfl
                            let q3055 := @Oom.L (@Finset.sum (Fin (Level.n l)) ℕ _ (@Finset.univ (Fin (Level.n l)) (Fintype.ofFinite (Fin (Level.n l)))) (fun i => q2934))
                            have q3056 := Oom.fuse_cancel _ _ _ _ _ _ q3054 q3055 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q3057 := Oom.fuse_both _ _ _ _ _ _ q3056 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3058 := Oom.fuse_neg _ _ _ _ _ _ q3057 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3053
                            have q3059 := @Oom.sum_bound (Fin (Level.n l)) (Fintype.ofFinite (Fin (Level.n l))) (fun i => q2934)
                            have q3060 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3055 (Oom.dot (Int.ofNat 1) q2935 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q3059) q3058
                            have q3061 := Oom.fuse_cancel _ _ _ _ _ _ q3050 q3055 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q3062 := Oom.fuse_both _ _ _ _ _ _ q3061 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q3063 := Oom.fuse_pos _ _ _ _ _ _ q3062 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3060)
                            have q3064 := Oom.fuse_left _ _ _ _ _ _ q2380 q3055 (Int.ofNat 1) (Int.ofNat 1) rfl
                            let q3065 := Oom.L (tally fun (i : Fin (Level.n l)) => q2934)
                            have q3066 := Oom.fuse_cancel _ _ _ _ _ _ q3064 q3065 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q3067 := Oom.fuse_both _ _ _ _ _ _ q3066 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3068 := Oom.fuse_neg _ _ _ _ _ _ q3067 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3063
                            have q3069 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3065 (Oom.dot (Int.ofNat 1) q3055 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q3068
                            have q3070 := Oom.fuse_cancel _ _ _ _ _ _ q3050 q3065 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q3071 := Oom.fuse_both _ _ _ _ _ _ q3070 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q3072 := Oom.fuse_pos _ _ _ _ _ _ q3071 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3069)
                            have q3073 := Oom.fuse_left _ _ _ _ _ _ q2380 q3065 (Int.ofNat 1) (Int.ofNat 1) rfl
                            let q3074 := Oom.L q2930
                            have q3075 := Oom.fuse_cancel _ _ _ _ _ _ q3073 q3074 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q3076 := Oom.fuse_both _ _ _ _ _ _ q3075 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3077 := Oom.fuse_neg _ _ _ _ _ _ q3076 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3072
                            have q3078 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3074 (Oom.dot (Int.ofNat 1) q3065 Oom.dotZ)))) _ q2932 q3077
                            have q3079 := Oom.fuse_cancel _ _ _ _ _ _ q3050 q3074 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q3080 := Oom.fuse_both _ _ _ _ _ _ q3079 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q3081 := Oom.fuse_pos _ _ _ _ _ _ q3080 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3078)
                            have q3082 := Oom.fuse_left _ _ _ _ _ _ q2380 q3074 (Int.ofNat 1) (Int.ofNat 1) rfl
                            let q3083 := Oom.L (q2930 + q2930)
                            have q3084 := Oom.fuse_cancel _ _ _ _ _ _ q3082 q3083 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q3085 := Oom.fuse_both _ _ _ _ _ _ q3084 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3086 := Oom.fuse_neg _ _ _ _ _ _ q3085 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3081
                            let q3087 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3083 (Oom.dot (Int.ofNat 1) q3074 Oom.dotZ))
                            have q3088 := Oom.FM.Forward.lift2 (Oom.Miss false q3087) (Oom.Miss false q3087) _ (And.left q2931) q3086 q3086
                            have q3089 := Oom.fuse_cancel _ _ _ _ _ _ q3050 q3083 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q3090 := Oom.fuse_both _ _ _ _ _ _ q3089 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                            have q3091 := Oom.fuse_pos _ _ _ _ _ _ q3090 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3088)
                            have q3092 := Oom.fuse_left _ _ _ _ _ _ q2380 q3083 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q3093 := Oom.fuse_cancel _ _ _ _ _ _ q3092 q2905 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q3094 := Oom.fuse_both _ _ _ _ _ _ q3093 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q3095 := Oom.fuse_neg _ _ _ _ _ _ q3094 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3091
                            have q3096 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2905 (Oom.dot (Int.ofNat 1) q3083 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q2929)) q3095
                            let q3098 := Oom.L (width (Fin (Level.n l) → Fin (Level.n l)) + q2904)
                            let q3099 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q3098 q2730)
                            have q3110 := Oom.fuse_right _ _ _ _ _ _ q1960 q1822 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q3111 := Oom.fuse_left _ _ _ _ _ _ q3110 q2727 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q3112 := Oom.fuse_cancel _ _ _ _ _ _ q3111 q3098 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q3113 := Oom.fuse_both _ _ _ _ _ _ q3112 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                            have q3115 := Oom.fuse_left _ _ _ _ _ _ q3110 q2905 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q3116 := Oom.fuse_cancel _ _ _ _ _ _ q3115 q3098 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q3117 := Oom.fuse_both _ _ _ _ _ _ q3116 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                            have q3120 := fun (q3097 : Oom.Miss true q2676 → Oom.Miss true q2889 → Oom.Miss true q2890 → Oom.Miss true q2891 → Oom.Miss true q3099 → False) (q3100 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                              (Int.negSucc 0) q3098 (Oom.dot (Int.ofNat 1) q2727 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3098 (Oom.dot (Int.ofNat 1) q2905 Oom.dotZ))) → False)
                              (q3101 : Oom.Miss true q2676) (q3102 : Oom.Miss true q2889) (q3103 : Oom.Miss true q2890) (q3104 : Oom.Miss true q2891) (q3105 : Oom.Miss true q2731) (q3106 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU
                              (Oom.dot (Int.ofNat 1) q2905 q2730))) => have q3108 := (fun (q3107 : Oom.Miss true q3099) => q3097 q3101 q3102 q3103 q3104 q3107 :); have q3119 := (fun (q3109 : Oom.Holds true q3099) =>
                              have q3114 := (Oom.fuse_pos _ _ _ _ _ _ q3113 rfl rfl rfl false _ q3105 q3109 :); have q3118 := (Oom.fuse_pos _ _ _ _ _ _ q3117 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) false _ q3106 q3109 :); (q3100 q3114 q3118 :) :); (Oom.pivot _ _ q3108 q3119 :)
                            let q3122 := Oom.L (width (Call (Level.n l) (Level.w l)))
                            let q3123 := Oom.dot (Int.ofNat 1) q3098 Oom.dotZ
                            let q3124 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3122 q3123)
                            have q3134 := Oom.fuse_left _ _ _ _ _ _ q1855 q1822 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q3135 := Oom.fuse_right _ _ _ _ _ _ q3134 q3098 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q3136 := Oom.fuse_cancel _ _ _ _ _ _ q3135 q3122 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q3137 := Oom.fuse_both _ _ _ _ _ _ q3136 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                            have q3140 := fun (q3121 : Oom.Miss false q3124 → False) (q3125 : Oom.Miss true q2676 → Oom.Miss true q2889 → Oom.Miss true q2890 → Oom.Miss true q2891 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                              (Int.ofNat 1) q3122 q2730)) → False) (q3126 : Oom.Miss true q2676) (q3127 : Oom.Miss true q2889) (q3128 : Oom.Miss true q2890) (q3129 : Oom.Miss true q2891) (q3130 : Oom.Miss true q3099) => have q3132 := (fun
                              (q3131 : Oom.Miss false q3124) => q3121 q3131 :); have q3139 := (fun (q3133 : Oom.Holds false q3124) => have q3138 := (Oom.fuse_pos _ _ _ _ _ _ q3137 rfl rfl rfl true _ q3130 q3133 :);
                              (q3125 q3126 q3127 q3128 q3129 q3138 :) :); (Oom.pivot _ _ q3132 q3139 :)
                            have q3141 := Oom.fuse_right _ _ _ _ _ _ q112 q3098 (Int.ofNat 1) (Int.negSucc 0) rfl
                            let q3142 := Oom.L (width ((Fin (Level.n l) → Fin (Level.n l)) × (Fin (Level.n l) → Fin (Level.w l) → Bool) × (Fin (Level.n l) → Fin (Level.w l) → Bool)))
                            have q3143 := Oom.fuse_left _ _ _ _ _ _ q3141 q3142 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q3144 := Oom.fuse_cancel _ _ _ _ _ _ q3143 q3122 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3145 := Oom.fuse_both _ _ _ _ _ _ q3144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3146 := Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@width_prod _ _ _ _ (@instFinitePinForall _ _ _ q2749 q2751) (@instFinitePinProd _ _ _ _ (@instFinitePinForall _ _ _ q2749 q2928)
                              (@instFinitePinForall _ _ _ q2749 q2928))))
                            have q3147 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3142 q3123)) q3146
                            have q3148 := Oom.fuse_cancel _ _ _ _ _ _ q129 q3098 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q3149 := Oom.fuse_cancel _ _ _ _ _ _ q3148 q3142 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q3150 := Oom.fuse_both _ _ _ _ _ _ q3149 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3151 := Oom.fuse_pos _ _ _ _ _ _ q3150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3147
                            have q3152 := Oom.fuse_neg _ _ _ _ _ _ q3145 rfl rfl rfl false false q3151
                            have q3153 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3122 (Oom.dot (Int.ofNat 1) q3142 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                              (@Call.bus_width _ _))) q3152
                            let q3155 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1878 q1791)
                            have q3165 := Oom.fuse_left _ _ _ _ _ _ q1960 q1822 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q3166 := Oom.fuse_left _ _ _ _ _ _ q3165 q3122 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q3167 := Oom.fuse_cancel _ _ _ _ _ _ q3166 q1878 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q3168 := Oom.fuse_both _ _ _ _ _ _ q3167 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                            have q3170 := Oom.fuse_cancel _ _ _ _ _ _ q1960 q1878 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q3171 := Oom.fuse_both _ _ _ _ _ _ q3170 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                            have q3174 := fun (q3154 : Oom.Miss true q3155 → Oom.Miss true q2676 → Oom.Miss true q2889 → Oom.Miss true q2890 → Oom.Miss true q2891 → False) (q3156 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                              (Int.negSucc 0) q1878 (Oom.dot (Int.ofNat 1) q3122 (Oom.dot (Int.ofNat 1) q1822 Oom.dotZ)))) → Oom.Miss false q1879 → False) (q3157 : Oom.Miss true q2676) (q3158 : Oom.Miss true q2889)
                              (q3159 : Oom.Miss true q2890) (q3160 : Oom.Miss true q2891) (q3161 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q3122 q2730))) => have q3163 := (fun (q3162 : Oom.Miss true q3155) =>
                              q3154 q3162 q3157 q3158 q3159 q3160 :); have q3173 := (fun (q3164 : Oom.Holds true q3155) => have q3169 := (Oom.fuse_pos _ _ _ _ _ _ q3168 rfl rfl rfl false _ q3161 q3164 :);
                              have q3172 := (Oom.fuse_pos _ _ _ _ _ _ q3171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3157 q3164 :); (q3156 q3169 q3172 :) :); (Oom.pivot _ _ q3163 q3173 :)
                            let q3177 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1896 q1791)
                            have q3186 := Oom.fuse_right _ _ _ _ _ _ q1855 q1878 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q3187 := Oom.fuse_cancel _ _ _ _ _ _ q3186 q1896 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q3188 := Oom.fuse_both _ _ _ _ _ _ q3187 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                            have q3191 := fun (q3175 : Oom.Miss false q1897 → False) (q3176 : Oom.Miss true q3177 → Oom.Miss true q2676 → Oom.Miss true q2889 → Oom.Miss true q2890 → Oom.Miss true q2891 → False) (q3178 : Oom.Miss true q3155)
                              (q3179 : Oom.Miss true q2676) (q3180 : Oom.Miss true q2889) (q3181 : Oom.Miss true q2890) (q3182 : Oom.Miss true q2891) => have q3184 := (fun (q3183 : Oom.Miss false q1897) => q3175 q3183 :); have q3190 := (fun
                              (q3185 : Oom.Holds false q1897) => have q3189 := (Oom.fuse_pos _ _ _ _ _ _ q3188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3178 q3185 :); (q3176 q3189 q3179 q3180 q3181 q3182 :) :);
                              (Oom.pivot _ _ q3184 q3190 :)
                            let q3193 := Oom.dot (Int.ofNat 1) Oom.dotU q1917
                            have q3205 := fun (q3192 : Oom.Miss true q3177 → Oom.Miss true q2676 → Oom.Miss true q3193 → Oom.Miss true q2889 → False) (q3194 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1916
                              (Oom.dot (Int.ofNat 128) q223 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1916 Oom.dotZ)) → False) (q3195 : Oom.Miss true q3177) (q3196 : Oom.Miss true q2676)
                              (q3197 : Oom.Miss true q2889) (q3198 : Oom.Miss true q2890) (q3199 : Oom.Miss true q2891) => have q3201 := (fun (q3200 : Oom.Miss true q3193) => q3192 q3195 q3196 q3200 q3197 :); have q3204 := (fun
                              (q3202 : Oom.Holds true q3193) => q3194 (@Oom.fuse_pos _ _ _ _ q3193 q2890 (@Oom.fuse_both _ _ _ _ q1917 q1844 q1931 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) _ _ q3198 q3202) (@Oom.fuse_pos _ _ _ _ q3193 q2891 (@Oom.fuse_both _ _ _ _ q1917 q1846 q1937 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) _ _ q3199 q3202) :); (Oom.pivot _ _ q3201 q3204 :)
                            let q3207 := Oom.dot (Int.ofNat 1) Oom.dotU q1944
                            have q3218 := fun (q3206 : Oom.Miss true q3177 → Oom.Miss true q3207 → Oom.Miss true q2676 → False) (q3208 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1943 (Oom.dot
                              (Int.ofNat 1) q1916 q1619))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1943 Oom.dotZ)) → False) (q3209 : Oom.Miss true q3177) (q3210 : Oom.Miss true q2676)
                              (q3211 : Oom.Miss true q3193) (q3212 : Oom.Miss true q2889) => have q3214 := (fun (q3213 : Oom.Miss true q3207) => q3206 q3209 q3213 q3210 :); have q3217 := (fun (q3215 : Oom.Holds true q3207) => q3208
                              (@Oom.fuse_pos _ _ _ _ q3207 q3193 (@Oom.fuse_both _ _ _ _ q1944 q1917 q1957 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3211 q3215)
                              (@Oom.fuse_pos _ _ _ _ q3207 q2889 (@Oom.fuse_both _ _ _ _ q1944 q1842 q1962 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3212 q3215) :);
                              (Oom.pivot _ _ q3214 q3217 :)
                            have q3229 := fun (q3219 : Oom.Miss false q1968 → False) (q3220 : Oom.Miss true q3177 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1970) → Oom.Miss true q2676 → False) (q3221 : Oom.Miss true q3177)
                              (q3222 : Oom.Miss true q3207) (q3223 : Oom.Miss true q2676) => have q3225 := (fun (q3224 : Oom.Miss false q1968) => q3219 q3224 :); have q3228 := (fun (q3226 : Oom.Holds false q1968) => q3220 q3221
                              (@Oom.fuse_pos _ _ _ _ q1968 q3207 (@Oom.fuse_both _ _ _ q1970 _ q1944 q1979 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3222 q3226) q3223 :);
                              (Oom.pivot _ _ q3225 q3228 :)
                            let q3231 := Oom.dot (Int.ofNat 1) Oom.dotU q2006
                            have q3241 := fun (q3230 : Oom.Miss true q3177 → Oom.Miss true q3231 → False) (q3232 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2005 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card
                              (Fin g))) (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2005 Oom.dotZ)) → False) (q3233 : Oom.Miss true q3177)
                              (q3234 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1970)) (q3235 : Oom.Miss true q2676) => have q3237 := (fun (q3236 : Oom.Miss true q3231) => q3230 q3233 q3236 :); have q3240 := (fun
                              (q3238 : Oom.Holds true q3231) => q3232 (@Oom.fuse_pos _ _ _ _ q3231 _ (@Oom.fuse_both _ _ _ _ q2006 q1970 q2017 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) _ _ q3234 q3238) (@Oom.fuse_pos _ _ _ _ q3231 q2676 (@Oom.fuse_both _ _ _ _ q2006 q1791 (@Oom.fuse_cancel _ _ _ _ q1791 q1791 q1960 q2005 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                              (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3235 q3238) :); (Oom.pivot _ _ q3237 q3240 :)
                            have q3251 := fun (q3242 : Oom.Miss false q2025 → False) (q3243 : Oom.Miss true q3177 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q2027) → False) (q3244 : Oom.Miss true q3177) (q3245 : Oom.Miss true q3231) =>
                              have q3247 := (fun (q3246 : Oom.Miss false q2025) => q3242 q3246 :); have q3250 := (fun (q3248 : Oom.Holds false q2025) => q3243 q3244 (@Oom.fuse_pos _ _ _ _ q2025 q3231
                              (@Oom.fuse_both _ _ _ q2027 _ q2006 q2034 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3245 q3248) :); (Oom.pivot _ _ q3247 q3250 :)
                            have q3258 := Oom.fuse_left _ _ _ _ _ _ q1960 q1896 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q3259 := Oom.fuse_cancel _ _ _ _ _ _ q3258 q2041 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q3260 := Oom.fuse_both _ _ _ _ _ _ q3259 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                            have q3262 := Oom.fuse_left _ _ _ _ _ _ q1960 (Oom.L q2024) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q3263 := Oom.fuse_cancel _ _ _ _ _ _ q3262 q2041 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q3264 := Oom.fuse_both _ _ _ _ _ _ q3263 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                            have q3268 := fun (q3252 : Oom.Miss true q2044 → False) (q3253 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2041 (Oom.dot (Int.ofNat 1) q1896 Oom.dotZ))) → Oom.Miss false (Oom.dot
                              (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2041 (Oom.dot (Int.ofNat 1) (Oom.L q2024) Oom.dotZ))) → False) (q3254 : Oom.Miss true q3177) (q3255 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q2027)) =>
                              have q3266 := (fun (q3257 : Oom.Holds true q2044) => have q3261 := (Oom.fuse_pos _ _ _ _ _ _ q3260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3254 q3257 :);
                              have q3265 := (Oom.fuse_pos _ _ _ _ _ _ q3264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3255 q3257 :); (q3253 q3261 q3265 :) :);
                              (Oom.pivot _ _ (fun (q3256 : Oom.Miss true q2044) => q3252 q3256) q3266 :)
                            have q3277 := fun (q3274 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1878 (Oom.dot (Int.ofNat 1) q3122 (Oom.dot (Int.ofNat 1) q1822 Oom.dotZ))))) (q3275 : Oom.Miss false q1879) =>
                              And.left (Oom.Laws.L_mulRow_up _ _ _ q1893) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1878 _ _ _ (@Oom.Order.step _ _ q1822 q3122 _ _ rfl) rfl) q3274) q3275
                            have q3279 := @Eq.refl ℕ (width (Fin (Level.n l) → Fin (Level.n l)) + q2904)
                            have q3290 := Oom.fuse_cancel _ _ _ _ _ _ q1869 q1247 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q3291 := Oom.fuse_both _ _ _ _ _ _ q3290 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q3292 := Oom.fuse_neg _ _ _ _ _ _ q3291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1874
                            have q3293 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1247 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ t)) q3292
                            let q3302 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 104) q223 q739)
                            have q3309 := Oom.fuse_nil (Int.ofNat 104) (Int.ofNat 1) (Int.ofNat 1)
                            have q3310 := Oom.fuse_left _ _ _ _ _ _ q3309 q93 (Int.ofNat 1) (Int.ofNat 104) rfl
                            have q3311 := Oom.fuse_right _ _ _ _ _ _ q3310 q734 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q3312 := Oom.fuse_cancel _ _ _ _ _ _ q3311 q223 (Int.negSucc 0) (Int.ofNat 104) rfl
                            have q3313 := Oom.fuse_both _ _ _ _ _ _ q3312 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q3316 := fun (q3301 : Oom.Miss false q3302 → Oom.Miss false q740 → False) (q3303 : Oom.Miss false q1055 → False) (q3304 : Oom.Miss false q740) (q3305 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                              (Int.negSucc 0) q734 (Oom.dot (Int.ofNat 104) q93 Oom.dotZ)))) => have q3307 := (fun (q3306 : Oom.Miss false q3302) => q3301 q3306 q3304 :); have q3315 := (fun (q3308 : Oom.Holds false q3302) =>
                              have q3314 := (Oom.fuse_pos _ _ _ _ _ _ q3313 rfl rfl rfl false _ q3305 q3308 :); (q3303 q3314 :) :); (Oom.pivot _ _ q3307 q3315 :)
                            have q3320 := fun (q3317 : Oom.Miss false q3302) (q3318 : Oom.Miss false q740) => Oom.Laws.L_powRow_up _ _ _ rfl _ (shield_eq 104) rfl (@Oom.Order.restore _ _ _ _
                              (@Oom.Order.step _ _ q734 q223 _ q739 rfl) q3317) q3318
                            have q3349 := fun (q3329 : Oom.Miss false q291 → False)
                              (q3330 : Oom.Miss true q9 → Oom.Miss false q10 → Oom.Miss false q11 → Oom.Miss true q293 → Oom.Miss false q12 → Oom.Miss false q13 → Oom.Miss false q14 → Oom.Miss false q15 → Oom.Miss true q294 → Oom.Miss true q295 → False)
                              (q3331 : Oom.Miss true q9) (q3332 : Oom.Miss false q10) (q3333 : Oom.Miss false q11) (q3334 : Oom.Miss false q12) (q3335 : Oom.Miss false q13) (q3336 : Oom.Miss false q14) (q3337 : Oom.Miss false q15)
                              (q3338 : Oom.Miss true q16) (q3339 : Oom.Miss true q17) => have q3344 := (Oom.weaken true true (Int.negSucc 116666666666666666666666666666666666666666654) (Int.ofNat 0) q8 rfl q3331 :); have q3347 := (fun
                              (q3341 : Oom.Holds false q291) => have q3342 := (Oom.fuse_pos _ _ _ _ _ _ q311 rfl rfl rfl true _ q3338 q3341 :); have q3343 := (Oom.fuse_pos _ _ _ _ _ _ q316 rfl rfl rfl true _ q3339 q3341 :);
                              have q3345 := (Oom.fuse_pos _ _ _ _ _ _ q305 rfl rfl rfl true _ q3344 q3341 :); (q3330 q3331 q3332 q3333 q3345 q3334 q3335 q3336 q3337 q3342 q3343 :) :);
                              (Oom.pivot _ _ (fun (q3340 : Oom.Miss false q291) => q3329 q3340) q3347 :)
                            let q3351 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 240) q290 q8)
                            let q3353 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 9999999999999999999999) q290 Oom.dotZ)
                            let q3354 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 103) q290 Oom.dotZ)
                            let q3355 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 3) q290 Oom.dotZ)
                            let q3356 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q290 Oom.dotZ)
                            let q3357 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 500000000000000000000000000000000000000000000000004999999999999999999999) q290 Oom.dotZ)
                            let q3358 := Oom.dot (Int.ofNat 2499999999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.negSucc 250000000000000000000000000000000000000000000000002500000000000000000025) q290 Oom.dotZ)
                            let q3359 := Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103) q290 q5)
                            have q3374 := Oom.fuse_nil (Int.ofNat 240) (Int.ofNat 10000000000000000000000) (Int.ofNat 80)
                            have q3375 := Oom.fuse_right _ _ _ _ _ _ q3374 q4 (Int.negSucc 0) (Int.negSucc 124999999999999999999) rfl
                            have q3376 := Oom.fuse_cancel _ _ _ _ _ _ q3375 q290 (Int.negSucc 9999999999999999999999) (Int.ofNat 240) rfl
                            have q3377 := Oom.fuse_both _ _ _ _ _ _ q3376 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 239))
                            have q3379 := Oom.fuse_nil (Int.ofNat 240) (Int.ofNat 104) (Int.ofNat 8)
                            have q3380 := Oom.fuse_right _ _ _ _ _ _ q3379 q4 (Int.negSucc 0) (Int.negSucc 12) rfl
                            have q3381 := Oom.fuse_cancel _ _ _ _ _ _ q3380 q290 (Int.negSucc 103) (Int.ofNat 240) rfl
                            have q3382 := Oom.fuse_both _ _ _ _ _ _ q3381 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 29) rfl
                            have q3384 := Oom.fuse_nil (Int.ofNat 240) (Int.ofNat 4) (Int.ofNat 4)
                            have q3385 := Oom.fuse_right _ _ _ _ _ _ q3384 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q3386 := Oom.fuse_cancel _ _ _ _ _ _ q3385 q290 (Int.negSucc 3) (Int.ofNat 240) rfl
                            have q3387 := Oom.fuse_both _ _ _ _ _ _ q3386 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 59) rfl
                            have q3390 := Oom.fuse_nil (Int.ofNat 240) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 4)
                            have q3391 := Oom.fuse_right _ _ _ _ _ _ q3390 q4 (Int.negSucc 0) (Int.negSucc 250000000000000000000000000000000000000000000000002499999999999999999998) q450
                            have q3392 := Oom.fuse_cancel _ _ _ _ _ _ q3391 q290 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 240) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3393 := Oom.fuse_both _ _ _ _ _ _ q3392 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 239))
                            have q3395 := Oom.fuse_nil (Int.ofNat 240) (Int.ofNat 500000000000000000000000000000000000000000000000005000000000000000000000) (Int.ofNat 80)
                            have q3396 := Oom.fuse_right _ _ _ _ _ _ q3395 q4 (Int.negSucc 0) (Int.negSucc 6250000000000000000000000000000000000000000000000062499999999999999999) q456
                            have q3397 := Oom.fuse_cancel _ _ _ _ _ _ q3396 q290 (Int.negSucc 500000000000000000000000000000000000000000000000004999999999999999999999) (Int.ofNat 240) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3398 := Oom.fuse_both _ _ _ _ _ _ q3397 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 239))
                            have q3400 := Oom.fuse_nil (Int.ofNat 240) (Int.ofNat 250000000000000000000000000000000000000000000000002500000000000000000026) (Int.ofNat 2)
                            have q3401 := Oom.fuse_right _ _ _ _ _ _ q3400 q4 (Int.negSucc 0) (Int.negSucc 125000000000000000000000000000000000000000000000001250000000000000000012) q462
                            have q3402 := Oom.fuse_cancel _ _ _ _ _ _ q3401 q290 (Int.negSucc 250000000000000000000000000000000000000000000000002500000000000000000025) (Int.ofNat 240) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3403 := @Eq.refl ℤ (Int.ofNat 599999999999999999999999999999999999999999760)
                            have q3404 := Oom.fuse_both _ _ _ _ _ _ q3402 Oom.dotU (Int.ofNat 2499999999999999999999999999999999999999999) (Int.ofNat 0) (Int.ofNat 299999999999999999999999999999999999999999880) q3403
                            have q3406 := Oom.fuse_nil (Int.ofNat 240) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000104) (Int.ofNat 8)
                            have q3407 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999863)
                            have q3408 := Oom.fuse_both _ _ _ _ _ _ q3406 q4 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 125000000000000000000000000000000000000000000000001249999999999999999982) q3407
                            have q3409 := Oom.fuse_cancel _ _ _ _ _ _ q3408 q290 (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103) (Int.ofNat 240) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3410 := @Eq.refl ℤ (Int.ofNat 2399999999999999999999999999999999999999999040)
                            have q3411 := Oom.fuse_both _ _ _ _ _ _ q3409 Oom.dotU (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.ofNat 299999999999999999999999999999999999999999880) q3410
                            have q3415 := fun (q3350 : Oom.Miss false q1087 → Oom.Miss false q3351 → False)
                              (q3352 : Oom.Miss false q3353 → Oom.Miss false q3354 → Oom.Miss false q3355 → Oom.Miss true q9 → Oom.Miss true q293 → Oom.Miss false q3356 → Oom.Miss false q3357 → Oom.Miss false q3358 → Oom.Miss false q3359 → Oom.Miss true q294 → Oom.Miss true q295 → False)
                              (q3360 : Oom.Miss true q9) (q3361 : Oom.Miss false q10) (q3362 : Oom.Miss false q11) (q3363 : Oom.Miss true q293) (q3364 : Oom.Miss false q12) (q3365 : Oom.Miss false q13) (q3366 : Oom.Miss false q14)
                              (q3367 : Oom.Miss false q15) (q3368 : Oom.Miss true q294) (q3369 : Oom.Miss true q295) => have q3371 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0) q8 rfl q3360 :); have q3372 := (fun
                              (q3370 : Oom.Miss false q3351) => q3350 q3371 q3370 :); have q3388 := (Oom.weaken false true (Int.negSucc 59) (Int.ofNat 0) q8 rfl q3360 :); have q3414 := (fun (q3373 : Oom.Holds false q3351) =>
                              have q3378 := (Oom.fuse_pos _ _ _ _ _ _ q3377 rfl rfl rfl false _ q3361 q3373 :); have q3383 := (Oom.fuse_pos _ _ _ _ _ _ q3382 rfl rfl rfl false _ q3362 q3373 :);
                              have q3389 := (Oom.fuse_pos _ _ _ _ _ _ q3387 rfl rfl rfl false _ q3388 q3373 :); have q3394 := (Oom.fuse_pos _ _ _ _ _ _ q3393 rfl rfl rfl false _ q3364 q3373 :);
                              have q3399 := (Oom.fuse_pos _ _ _ _ _ _ q3398 rfl rfl rfl false _ q3365 q3373 :); have q3405 := (Oom.fuse_pos _ _ _ _ _ _ q3404 rfl rfl rfl false _ q3366 q3373 :);
                              have q3412 := (Oom.fuse_pos _ _ _ _ _ _ q3411 rfl rfl rfl false _ q3367 q3373 :); (q3352 q3378 q3383 q3389 q3360 q3363 q3394 q3399 q3405 q3412 q3368 q3369 :) :); (Oom.pivot _ _ q3372 q3414 :)
                            let q3417 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 240) q93 q8)
                            have q3424 := Oom.fuse_nil (Int.ofNat 240) (Int.ofNat 1) (Int.ofNat 1)
                            have q3425 := Oom.fuse_right _ _ _ _ _ _ q3424 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q3426 := Oom.fuse_left _ _ _ _ _ _ q3425 q290 (Int.ofNat 1) (Int.ofNat 240) rfl
                            have q3427 := Oom.fuse_cancel _ _ _ _ _ _ q3426 q93 (Int.negSucc 0) (Int.ofNat 240) rfl
                            have q3428 := Oom.fuse_both _ _ _ _ _ _ q3427 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q3431 := fun (q3416 : Oom.Miss false q1087 → Oom.Miss false q3417 → False) (q3418 : Oom.Miss false q338 → False) (q3419 : Oom.Miss false q1087) (q3420 : Oom.Miss false q3351) => have q3422 := (fun
                              (q3421 : Oom.Miss false q3417) => q3416 q3419 q3421 :); have q3430 := (fun (q3423 : Oom.Holds false q3417) => have q3429 := (Oom.fuse_pos _ _ _ _ _ _ q3428 rfl rfl rfl false _ q3420 q3423 :);
                              (q3418 q3429 :) :); (Oom.pivot _ _ q3422 q3430 :)
                            let q3433 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 240) q223 q8)
                            have q3440 := Oom.fuse_left _ _ _ _ _ _ q3425 q93 (Int.ofNat 1) (Int.ofNat 240) rfl
                            have q3441 := Oom.fuse_cancel _ _ _ _ _ _ q3440 q223 (Int.negSucc 0) (Int.ofNat 240) rfl
                            have q3442 := Oom.fuse_both _ _ _ _ _ _ q3441 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3445 := fun (q3432 : Oom.Miss false q3433 → Oom.Miss false q1087 → False) (q3434 : Oom.Miss false q1055 → False) (q3435 : Oom.Miss false q1087) (q3436 : Oom.Miss false q3417) => have q3438 := (fun
                              (q3437 : Oom.Miss false q3433) => q3432 q3437 q3435 :); have q3444 := (fun (q3439 : Oom.Holds false q3433) => have q3443 := (Oom.fuse_pos _ _ _ _ _ _ q3442 (@Eq.refl Bool true) (@Eq.refl Bool true)
                              (@Eq.refl Bool true) false _ q3436 q3439 :); (q3434 q3443 :) :); (Oom.pivot _ _ q3438 q3444 :)
                            let q3447 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (c.s ^ shield 240)) q8)
                            have q3454 := Oom.fuse_left _ _ _ _ _ _ q763 q223 (Int.ofNat 240) (Int.ofNat 240) rfl
                            have q3455 := Oom.fuse_cancel _ _ _ _ _ _ q3454 (Oom.L (c.s ^ shield 240) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q3456 := Oom.fuse_both _ _ _ _ _ _ q3455 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3460 := fun (q3446 : Oom.Miss false q3447 → False) (q3448 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (c.s ^ shield 240)) (Oom.dot
                              (Int.ofNat 240) q223 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (c.s ^ shield 240)) Oom.dotZ)) → False :)) (q3449 : Oom.Miss false q3433)
                              (q3450 : Oom.Miss false q1087) => have q3452 := (fun (q3451 : Oom.Miss false q3447) => q3446 q3451 :); have q3459 := (fun (q3453 : Oom.Holds false q3447) => have q3457 := (Oom.fuse_pos _ _ _ _ _ _ q3456
                              (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3449 q3453 :); (q3448 q3457 (@Oom.fuse_pos _ _ _ _ q3447 q1087 (@Oom.fuse_both _ _ _ _ _ q8 (@Oom.fuse_cancel _ _ _ _ q8 q8 q763 _ _ _
                              (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3450 q3453) :) :); (Oom.pivot _ _ q3452 q3459 :)
                            have q3467 := Oom.fuse_left _ _ _ _ _ _ q763 (Oom.L (c.s ^ shield 240) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q3468 := Oom.fuse_cancel _ _ _ _ _ _ q3467 q256 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q3469 := Oom.fuse_both _ _ _ _ _ _ q3468 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3472 := fun (q3461 : Oom.Miss false q1181 → False) (q3462 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q256 (Oom.dot (Int.ofNat 1) (Oom.L
                              (c.s ^ shield 240)) Oom.dotZ))) → False :)) (q3463 : Oom.Miss false q3447) => have q3465 := (fun (q3464 : Oom.Miss false q1181) => q3461 q3464 :); have q3471 := (fun (q3466 : Oom.Holds false q1181) =>
                              have q3470 := (Oom.fuse_pos _ _ _ _ _ _ q3469 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3463 q3466 :); (q3462 q3470 :) :); (Oom.pivot _ _ q3465 q3471 :)
                            have q3473 := Oom.combine _ _ _ q3472 (Oom.FM.Forward.lift1 _ _ q1204 q1215) (Oom.Laws.L_leRow _ _ (@Level.G_top c l))
                            have q3474 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ shield 240 :)) _ (shield_eq 240) (@Eq.refl Bool true)
                            have q3475 := Oom.combine _ _ _ q3445 (Oom.combine _ _ _ q3460 q3473 q3474) q1082
                            have q3476 := Oom.combine _ _ _ q3431 q3475 (Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.S_eq c)))
                            have q3498 := fun (q3477 : Oom.Miss false q338 → False)
                              (q3478 : Oom.Miss false q3353 → Oom.Miss false q3354 → Oom.Miss false q3355 → Oom.Miss true q9 → Oom.Miss true q341 → Oom.Miss false q3356 → Oom.Miss false q3357 → Oom.Miss false q3358 → Oom.Miss false q3359 → Oom.Miss true q343 → Oom.Miss true q344 → False)
                              (q3479 : Oom.Miss false q3353) (q3480 : Oom.Miss false q3354) (q3481 : Oom.Miss false q3355) (q3482 : Oom.Miss true q9) (q3483 : Oom.Miss true q293) (q3484 : Oom.Miss false q3356) (q3485 : Oom.Miss false q3357)
                              (q3486 : Oom.Miss false q3358) (q3487 : Oom.Miss false q3359) (q3488 : Oom.Miss true q294) (q3489 : Oom.Miss true q295) => have q3496 := (fun (q3491 : Oom.Holds false q338) =>
                              have q3492 := (Oom.fuse_pos _ _ _ _ _ _ q356 rfl rfl rfl true _ q3483 q3491 :); have q3493 := (Oom.fuse_pos _ _ _ _ _ _ q362 rfl rfl rfl true _ q3488 q3491 :);
                              have q3494 := (Oom.fuse_pos _ _ _ _ _ _ q368 rfl rfl rfl true _ q3489 q3491 :); (q3478 q3479 q3480 q3481 q3482 q3492 q3484 q3485 q3486 q3487 q3493 q3494 :) :);
                              (Oom.pivot _ _ (fun (q3490 : Oom.Miss false q338) => q3477 q3490) q3496 :)
                            have q3514 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                            have q3515 := Oom.fuse_right _ _ _ _ _ _ q3514 q290 (Int.negSucc 0) (Int.negSucc 9999999999999999999999) rfl
                            have q3516 := Oom.fuse_cancel _ _ _ _ _ _ q3515 q93 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                            have q3517 := Oom.fuse_both _ _ _ _ _ _ q3516 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q3519 := Oom.fuse_right _ _ _ _ _ _ q827 q290 (Int.negSucc 0) (Int.negSucc 103) rfl
                            have q3520 := Oom.fuse_cancel _ _ _ _ _ _ q3519 q93 (Int.negSucc 103) (Int.ofNat 1) rfl
                            have q3521 := Oom.fuse_both _ _ _ _ _ _ q3520 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q3523 := Oom.fuse_right _ _ _ _ _ _ q1128 q290 (Int.negSucc 0) (Int.negSucc 3) rfl
                            have q3524 := Oom.fuse_cancel _ _ _ _ _ _ q3523 q93 (Int.negSucc 3) (Int.ofNat 1) rfl
                            have q3525 := Oom.fuse_both _ _ _ _ _ _ q3524 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q3527 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                            have q3528 := Oom.fuse_right _ _ _ _ _ _ q3527 q290 (Int.negSucc 0) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q450
                            have q3529 := Oom.fuse_cancel _ _ _ _ _ _ q3528 q93 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3530 := Oom.fuse_both _ _ _ _ _ _ q3529 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q3532 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000005000000000000000000000) (Int.ofNat 1)
                            have q3533 := Oom.fuse_right _ _ _ _ _ _ q3532 q290 (Int.negSucc 0) (Int.negSucc 500000000000000000000000000000000000000000000000004999999999999999999999) q456
                            have q3534 := Oom.fuse_cancel _ _ _ _ _ _ q3533 q93 (Int.negSucc 500000000000000000000000000000000000000000000000004999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3535 := Oom.fuse_both _ _ _ _ _ _ q3534 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q3537 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000000000000000000000000000000000002500000000000000000026) (Int.ofNat 1)
                            have q3538 := Oom.fuse_right _ _ _ _ _ _ q3537 q290 (Int.negSucc 0) (Int.negSucc 250000000000000000000000000000000000000000000000002500000000000000000025) q462
                            have q3539 := Oom.fuse_cancel _ _ _ _ _ _ q3538 q93 (Int.negSucc 250000000000000000000000000000000000000000000000002500000000000000000025) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3540 := Oom.fuse_both _ _ _ _ _ _ q3539 Oom.dotU (Int.ofNat 2499999999999999999999999999999999999999999) (Int.ofNat 0) (Int.ofNat 2499999999999999999999999999999999999999999) q465
                            have q3542 := Oom.fuse_right _ _ _ _ _ _ q416 q290 (Int.negSucc 0) (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103) rfl
                            have q3543 := Oom.fuse_cancel _ _ _ _ _ _ q3542 q93 (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q3544 := Oom.fuse_both _ _ _ _ _ _ q3543 Oom.dotU (Int.ofNat 9999999999999999999999999999999999999999996) (Int.ofNat 0) (Int.ofNat 9999999999999999999999999999999999999999996) q472
                            have q3549 := fun (q3499 : Oom.Miss false q322 → False) (q3500 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                              (Int.negSucc 9999999999999999999999) q93 Oom.dotZ)) → Oom.Miss false q376 → Oom.Miss false q377 → Oom.Miss true q9 → Oom.Miss true q341 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                              (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q93 Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                              (Int.negSucc 500000000000000000000000000000000000000000000000004999999999999999999999) q93 Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.ofNat 2499999999999999999999999999999999999999999) Oom.dotU (Oom.dot
                              (Int.negSucc 250000000000000000000000000000000000000000000000002500000000000000000025) q93 Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.ofNat 9999999999999999999999999999999999999999996) Oom.dotU (Oom.dot
                              (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000103) q93 q5)) → Oom.Miss true q343 → Oom.Miss true q344 → False) (q3501 : Oom.Miss false q3353) (q3502 : Oom.Miss false q3354)
                              (q3503 : Oom.Miss false q3355) (q3504 : Oom.Miss true q9) (q3505 : Oom.Miss true q341) (q3506 : Oom.Miss false q3356) (q3507 : Oom.Miss false q3357) (q3508 : Oom.Miss false q3358) (q3509 : Oom.Miss false q3359)
                              (q3510 : Oom.Miss true q343) (q3511 : Oom.Miss true q344) => have q3547 := (fun (q3513 : Oom.Holds false q322) => have q3518 := (Oom.fuse_pos _ _ _ _ _ _ q3517 rfl rfl rfl false _ q3501 q3513 :);
                              have q3522 := (Oom.fuse_pos _ _ _ _ _ _ q3521 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3502 q3513 :); have q3526 := (Oom.fuse_pos _ _ _ _ _ _ q3525 (@Eq.refl Bool true)
                              (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3503 q3513 :); have q3531 := (Oom.fuse_pos _ _ _ _ _ _ q3530 rfl rfl rfl false _ q3506 q3513 :);
                              have q3536 := (Oom.fuse_pos _ _ _ _ _ _ q3535 rfl rfl rfl false _ q3507 q3513 :); have q3541 := (Oom.fuse_pos _ _ _ _ _ _ q3540 rfl rfl rfl false _ q3508 q3513 :); have q3545 := (Oom.fuse_pos _ _ _ _ _ _ q3544
                              (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3509 q3513 :); (q3500 q3518 q3522 q3526 q3504 q3505 q3531 q3536 q3541 q3545 q3510 q3511 :) :);
                              (Oom.pivot _ _ (fun (q3512 : Oom.Miss false q322) => q3499 q3512) q3547 :)
                            have q3553 := fun (q1 : Nat.lt (Level.mass l) q2) => have q2080 := (fun (q2078 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2059 q1791))) => And.left (Oom.Laws.L_ltRow _ _ q1)
                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1788 q2059 _ q1791 rfl) q2078) :); have q2081 := (Oom.combine _ _ _ q2055 q2057 (Oom.combine _ _ _ q2071 q2077 q2080) :); have q2082 := (Oom.combine _ _ _ q2038
                              (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q2039)) q2081 :); have q2084 := (Oom.combine _ _ _ q1983 q2003 (Oom.combine _ _ _ q2022 q2082 (And.left q2083)) :); have q2090 := (Oom.combine _ _ _ q1941
                              (Oom.combine _ _ _ q1966 q2084 q2088) q2089 :); have q2091 := (Oom.combine _ _ _ q1913 (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1914)) q2090 :); have q2092 := (Oom.combine _ _ _ q1868 q1876
                              (Oom.combine _ _ _ q1892 q1894 q2091) :); have q2093 := (Oom.combine _ _ _ q1817 q1820 (Oom.combine _ _ _ q1838 q1839 q2092) :); have q2094 := (Oom.combine _ _ _ q1721 q1748
                              (Oom.combine _ _ _ q1781 q1786 q2093) :); have q2095 := (Oom.combine _ _ _ q1647 q1652 (Oom.combine _ _ _ q1683 q1687 q2094) :); have q2096 := (Oom.combine _ _ _ q1564 q1569
                              (Oom.combine _ _ _ q1607 q1610 q2095) :); have q2097 := (Oom.combine _ _ _ q1476 q1484 (Oom.combine _ _ _ q1518 q1521 q2096) :); have q2099 := (Oom.combine _ _ _ q1414
                              (Oom.combine _ _ _ q1436 q1437 q2097) q2098 :); have q2100 := (Oom.combine _ _ _ q1281 (Oom.FM.Forward.lift1 _ _ q1285 q1296) (Oom.combine _ _ _ q1320 q1368 q2099) :); have q2101 := (Oom.combine _ _ _ q1245
                              (Oom.Laws.V_floor l.tBits) q2100 :); have q2102 := (Oom.combine _ _ _ q1200 (Oom.FM.Forward.lift1 _ _ q1204 q1215) q2101 :); have q2103 := (Oom.combine _ _ _ q1161 q1082 (Oom.combine _ _ _ q1179 q238 q2102) :);
                              have q3269 := (Oom.combine _ _ _ q3268 (Oom.combine _ _ _ q2071 q2077 q2080) (And.left (Oom.Laws.L_add_up _ _ _ q2056)) :); have q3270 := (Oom.combine _ _ _ q3251 (Oom.Laws.L_leRow _ _
                              (Oom.eq_le _ _ q2039)) q3269 :); have q3271 := (Oom.combine _ _ _ q3229 q2003 (Oom.combine _ _ _ q3241 q3270 (And.left q2083)) :); have q3272 := (Oom.combine _ _ _ q3205
                              (Oom.combine _ _ _ q3218 q3271 q2088) q2089 :); have q3273 := (Oom.combine _ _ _ q3191 (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1914)) q3272 :); have q3278 := (Oom.combine _ _ _ q3140 q3153
                              (Oom.combine _ _ _ q3174 q3273 q3277) :); have q3280 := (Oom.combine _ _ _ q3120 q3278 (And.left (Oom.Laws.L_add_up _ _ _ q3279)) :); have q3281 := (Oom.combine _ _ _ q2902 q1876
                              (Oom.combine _ _ _ q2923 q3096 q3280) :); have q3282 := (Oom.combine _ _ _ q2725 q1839 (Oom.combine _ _ _ q2748 q2886 q3281) :); have q3283 := (Oom.combine _ _ _ q2673 q1786
                              (Oom.combine _ _ _ q2702 q1820 q3282) :); have q3284 := (Oom.combine _ _ _ q2620 q1687 (Oom.combine _ _ _ q2648 q1748 q3283) :); have q3285 := (Oom.combine _ _ _ q2570 q1610
                              (Oom.combine _ _ _ q2596 q1652 q3284) :); have q3286 := (Oom.combine _ _ _ q2516 q1521 (Oom.combine _ _ _ q2545 q1569 q3285) :); have q3287 := (Oom.combine _ _ _ q2448 q1437
                              (Oom.combine _ _ _ q2488 q1484 q3286) :); have q3288 := (Oom.combine _ _ _ q2358 q1368 (Oom.combine _ _ _ q2429 q3287 q2098) :); have q3289 := (Oom.combine _ _ _ q2320
                              (Oom.FM.Forward.lift1 _ _ q1285 q1296) q3288 :); have q3294 := (Oom.combine _ _ _ q2259 (Oom.Laws.V_floor l.tBits) (Oom.combine _ _ _ q2284 q3289 q3293) :); have q3295 := (Oom.combine _ _ _ q2218
                              (Oom.FM.Forward.lift1 _ _ q1204 q1215) q3294 :); have q3296 := (Oom.combine _ _ _ q2165 q238 (Oom.combine _ _ _ q2189 q3295 q285) :); have q3297 := (Oom.combine _ _ _ q2120 q221
                              (Oom.combine _ _ _ q2148 q1082 q3296) :); have q3298 := (Oom.combine _ _ _ q1116 (Oom.combine _ _ _ q1135 q221 q2103) q3297 :); have q3299 := (Oom.combine _ _ _ q1051
                              (Oom.combine _ _ _ q1066 q1069 q1082) q3298 :); have q3300 := (Oom.combine _ _ _ q889 (Oom.FM.Forward.lift2 _ _ _ q893 q948 q968) (Oom.combine _ _ _ q1012 q1017 q3299) :); have q3321 := (Oom.combine _ _ _ q774
                              (Oom.combine _ _ _ q820 q852 q3300) (Oom.combine _ _ _ q3316 q3320 q1082) :); have q3322 := (Oom.combine _ _ _ q680 (Oom.FM.Forward.lift1 _ _ q684 q732) q3321 :); have q3323 := (Oom.combine _ _ _ q622
                              (Oom.FM.Forward.lift1 _ _ q625 q635) q3322 :); have q3324 := (Oom.combine _ _ _ q537 (Oom.FM.Forward.lift1 _ _ q541 q573) q3323 :); have q3325 := (Oom.combine _ _ _ q478
                              (Oom.FM.Forward.lift1 _ _ q481 q491) q3324 :); have q3326 := (Oom.combine _ _ _ q423 (Oom.FM.Forward.lift1 _ _ q111 q206) q3325 :); have q3327 := (Oom.combine _ _ _ q372 (Oom.Laws.V_le _ _ (Oom.eq_le _ _
                              (Scale.S_eq c))) q3326 :); have q3328 := (Oom.combine _ _ _ q320 (Oom.combine _ _ _ q333 q336 q287) q3327 :); have q3550 := (Oom.combine _ _ _ q3498 (Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.S_eq c)))
                              (Oom.combine _ _ _ q3549 q336 q3325) :); have q3551 := (Oom.combine _ _ _ q3349 (Oom.combine _ _ _ q333 q336 q287) (Oom.combine _ _ _ q3415 q3476 q3550) :);
                              (Oom.combine _ _ _ q67 (Oom.combine _ _ _ q91 q288 q3328) q3551 :)
                            exact Nat.le_of_not_gt q3553)
    issue := fun _ => ⟨true, ⟨0, Nat.zero_le _⟩, fun b => ⟨(), fun _ => e b⟩⟩
    gates_issue := by (suffices q0 : 0 ≤ Level.admin l from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q1 := Nat.zero_le (Level.cap l)
                          have q2 := @Cost.const one.α (Ticket l one) (Ticket.bus l one) (Deck.own one.α) ({ ok := true, exp := { val := 0, bound := q1 }, cmd := fun b => { knob := (), read := fun x => DFunLike.coe e b } })
                          exact Cost.le q2 q0)); (set_option backward.isDefEq.respectTransparency false in
                                                  have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                  have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (Level.admin l)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0)
                                                    (Int.negSucc 1000000000000000000000000000000000000000000000000000000139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                  let q10 := Oom.L (c.T ^ shield 1000 * l.G)
                                                  have q12 := fun (q9 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Level.admin l)) (Oom.dot (Int.negSucc 0) q10 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                    (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q10 _ _ _ rfl) q9)
                                                  let q14 := Oom.L (c.T ^ shield 1000)
                                                  let q15 := Oom.dot (Int.negSucc 0) q14 Oom.dotZ
                                                  have q19 := fun (q13 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) (Oom.L l.G) q15)))) (q16 : Oom.Miss false (Oom.dot
                                                    (Int.negSucc 0) Oom.dotU q15)) (q17 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L l.G) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q10 _ _ _ (@Oom.Order.step _ _ q14 _ _ q15 rfl) rfl) q13) q16 q17
                                                  have q20 := Oom.fuse_left _ _ _ _ _ _ q5 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q21 := Oom.fuse_left _ _ _ _ _ _ q20 (Oom.L l.G) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q23 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  have q24 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 0)
                                                    (Int.negSucc 1000000000000000000000000000000000000000000000000000000139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q23
                                                  have q25 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                  have q26 := Oom.fuse_left _ _ _ _ _ _ q25 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L l.G) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                  have q29 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.T ^ shield 1000 :)) _ (shield_eq 1000) (@Eq.refl Bool true)
                                                  have q30 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000)
                                                  have q31 := Oom.fuse_left _ _ _ _ _ _ q30 (Oom.L c.T) (Int.negSucc 999) (Int.negSucc 0) rfl
                                                  have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                  have q36 := fun (q34 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.T) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                                    (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q34)
                                                  have q37 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                                                  let q39 := Oom.V (shield 1000000000000000000 * c.dJ)
                                                  have q41 := fun (q38 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dT) (Oom.dot (Int.negSucc 0) q39 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
                                                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q39 _ _ _ rfl) q38)
                                                  have q42 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                  have q43 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                  have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q45 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  have q46 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q45
                                                  let q48 := Oom.V (shield 1000000000000000000 * c.dp)
                                                  have q50 := fun (q47 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q48 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q48 _ _ _ rfl) q47)
                                                  let q52 := Oom.V (shield 1000000000000000000 * c.S)
                                                  have q54 := fun (q51 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dp) (Oom.dot (Int.negSucc 0) q52 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q52 _ _ _ rfl) q51)
                                                  let q56 := Oom.V (shield 1000000000000000000 * c.dS)
                                                  have q58 := fun (q55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q56 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q56 _ _ _ rfl) q55)
                                                  let q60 := Oom.V (shield 1000000000000000000 * c.R)
                                                  have q62 := fun (q59 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q60 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q60 _ _ _ rfl) q59)
                                                  let q64 := Oom.V (shield 1000000000000000000 * c.R0)
                                                  have q66 := fun (q63 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q64 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q64 _ _ _ rfl) q63)
                                                  have q67 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  let q70 := Oom.V (shield 1000000000000000000 * c.M)
                                                  have q72 := fun (q69 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q70 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q70 _ _ _ rfl) q69)
                                                  have q73 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                  have q77 := fun (q75 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                    Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q75)
                                                  have q78 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                  have q79 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q78)
                                                  have q80 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                  have q82 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q79
                                                  have q83 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                  have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q82
                                                  have q87 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q77 q86)
                                                  have q88 := Oom.fuse_pos _ _ _ _ _ _ q74 rfl rfl rfl true _ Oom.miss_zero q87
                                                  have q89 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                  have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q91 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                  have q92 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q91
                                                  have q93 := Oom.fuse_neg _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q88
                                                  have q94 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q70 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                    (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q93
                                                  have q95 := Oom.fuse_cancel _ _ _ _ _ _ q25 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q97 := Oom.fuse_pos _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q94)
                                                  have q98 := Oom.fuse_left _ _ _ _ _ _ q5 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q91
                                                  have q101 := Oom.fuse_neg _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q97
                                                  have q102 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q72 q101)
                                                  have q103 := Oom.fuse_pos _ _ _ _ _ _ q68 rfl rfl rfl true _ Oom.miss_zero q102
                                                  have q104 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                  have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q64 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q106 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                  have q107 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q106
                                                  have q108 := Oom.fuse_neg _ _ _ _ _ _ q107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q103
                                                  have q109 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q64 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                    (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q108
                                                  have q110 := Oom.fuse_cancel _ _ _ _ _ _ q25 q64 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 0) rfl
                                                  have q112 := Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q109)
                                                  have q113 := Oom.fuse_left _ _ _ _ _ _ q5 q64 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q106
                                                  have q116 := Oom.fuse_neg _ _ _ _ _ _ q115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q112
                                                  have q117 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q66 q116)
                                                  have q118 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 0) rfl
                                                  have q120 := Oom.fuse_pos _ _ _ _ _ _ q119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q117
                                                  have q121 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                  have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 q60 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q123 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  have q124 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q123
                                                  have q125 := Oom.fuse_neg _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q120
                                                  have q126 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q60 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                    (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q125
                                                  have q127 := Oom.fuse_cancel _ _ _ _ _ _ q25 q60 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q129 := Oom.fuse_pos _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q126)
                                                  have q130 := Oom.fuse_left _ _ _ _ _ _ q5 q60 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q123
                                                  have q133 := Oom.fuse_neg _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q129
                                                  have q134 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q62 q133)
                                                  have q135 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q137 := Oom.fuse_pos _ _ _ _ _ _ q136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q134
                                                  have q138 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                  have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q140 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  have q141 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q140
                                                  have q142 := Oom.fuse_neg _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q137
                                                  have q143 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q56 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                    (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q142
                                                  have q144 := Oom.fuse_cancel _ _ _ _ _ _ q25 q56 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q146 := Oom.fuse_pos _ _ _ _ _ _ q145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q143)
                                                  have q147 := Oom.fuse_left _ _ _ _ _ _ q5 q56 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q148 := Oom.fuse_cancel _ _ _ _ _ _ q147 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q140
                                                  have q150 := Oom.fuse_neg _ _ _ _ _ _ q149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q146
                                                  have q151 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q58 q150)
                                                  have q152 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q154 := Oom.fuse_pos _ _ _ _ _ _ q153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q151
                                                  have q155 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                  have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q52 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q157 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  have q158 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q157
                                                  have q159 := Oom.fuse_neg _ _ _ _ _ _ q158 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q154
                                                  have q160 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q52 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                    (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q159
                                                  have q161 := Oom.fuse_cancel _ _ _ _ _ _ q25 q52 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q163 := Oom.fuse_pos _ _ _ _ _ _ q162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q160)
                                                  have q164 := Oom.fuse_left _ _ _ _ _ _ q5 q52 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q165 := Oom.fuse_cancel _ _ _ _ _ _ q164 (Oom.V c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q157
                                                  have q167 := Oom.fuse_neg _ _ _ _ _ _ q166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q163
                                                  have q168 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q54 q167)
                                                  have q169 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.V c.dp) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q171 := Oom.fuse_pos _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q168
                                                  have q172 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.V c.dp) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                  have q173 := Oom.fuse_cancel _ _ _ _ _ _ q172 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q174 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  have q175 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 0)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q174
                                                  have q176 := Oom.fuse_neg _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q171
                                                  have q177 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q48 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dp) Oom.dotZ)))) _
                                                    (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q176
                                                  have q178 := Oom.fuse_cancel _ _ _ _ _ _ q25 q48 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q180 := Oom.fuse_pos _ _ _ _ _ _ q179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q177)
                                                  have q181 := Oom.fuse_left _ _ _ _ _ _ q5 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q174
                                                  have q184 := Oom.fuse_neg _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q180
                                                  have q185 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q50 q184)
                                                  have q186 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q188 := Oom.fuse_pos _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q185
                                                  have q189 := Oom.fuse_neg _ _ _ _ _ _ q46 rfl rfl rfl false false q188
                                                  have q190 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q39 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                                                    (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q189
                                                  have q191 := Oom.fuse_cancel _ _ _ _ _ _ q25 q39 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q193 := Oom.fuse_pos _ _ _ _ _ _ q192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q190)
                                                  have q194 := Oom.fuse_left _ _ _ _ _ _ q5 q39 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 (Oom.V c.dT) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q45
                                                  have q197 := Oom.fuse_neg _ _ _ _ _ _ q196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q193
                                                  have q198 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q41 q197)
                                                  have q199 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.V c.dT) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q200 := Oom.fuse_both _ _ _ _ _ _ q199 Oom.dotU
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q201 := Oom.fuse_pos _ _ _ _ _ _ q200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q198
                                                  have q202 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V c.dT) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 0)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                  have q205 := Oom.fuse_neg _ _ _ _ _ _ q204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q201
                                                  have q206 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) (Oom.V c.dT) Oom.dotZ))) :) _ q37 q205
                                                  have q207 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q209 := Oom.fuse_pos _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q206)
                                                  have q210 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.L c.T) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q45
                                                  have q213 := Oom.fuse_neg _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q209
                                                  have q214 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q36 q213)
                                                  have q215 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.L c.T) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q217 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q214
                                                  have q218 := Oom.fuse_neg _ _ _ _ _ _ q33 rfl rfl rfl false false q217
                                                  have q219 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 999) (Oom.L c.T) Oom.dotZ)))) _ q29 q218
                                                  have q220 := Oom.fuse_cancel _ _ _ _ _ _ q25 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q222 := Oom.fuse_pos _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q219)
                                                  let q224 := Oom.L (c.s ^ shield 140)
                                                  have q226 := fun (q223 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L l.G) (Oom.dot (Int.negSucc 0) q224 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                    (@Level.G_low c l) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q224 _ _ _ rfl) q223)
                                                  have q227 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 140 :)) _ (shield_eq 140) (@Eq.refl Bool true)
                                                  have q228 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 140)
                                                  have q229 := Oom.fuse_left _ _ _ _ _ _ q228 (Oom.L c.s) (Int.negSucc 139) (Int.negSucc 0) rfl
                                                  have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q224 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                  have q234 := fun (q232 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                                    (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q232)
                                                  have q235 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                                  have q236 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q237 := Oom.fuse_cancel _ _ _ _ _ _ q236 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                  have q239 := Oom.fuse_neg _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q154
                                                  have q240 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) (Oom.V c.S) Oom.dotZ))) :) _ q235 q239
                                                  have q241 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q243 := Oom.fuse_pos _ _ _ _ _ _ q242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q240)
                                                  have q244 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q140
                                                  have q247 := Oom.fuse_neg _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q243
                                                  have q248 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q234 q247)
                                                  have q249 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q251 := Oom.fuse_pos _ _ _ _ _ _ q250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q248
                                                  have q252 := Oom.fuse_neg _ _ _ _ _ _ q231 rfl rfl rfl false false q251
                                                  have q253 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q224 (Oom.dot (Int.negSucc 139) (Oom.L c.s) Oom.dotZ)))) _ q227 q252
                                                  have q254 := Oom.fuse_cancel _ _ _ _ _ _ q25 q224 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q256 := Oom.fuse_pos _ _ _ _ _ _ q255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q253)
                                                  have q257 := Oom.fuse_left _ _ _ _ _ _ q5 q224 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 (Oom.L l.G) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q259 := @Eq.refl ℤ (Int.ofNat 140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  have q260 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q259
                                                  have q261 := Oom.fuse_neg _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q256
                                                  have q262 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q226 q261)
                                                  have q263 := Oom.fuse_pos _ _ _ _ _ _ q28 rfl rfl rfl true _ q222 q262
                                                  have q264 := Oom.fuse_neg _ _ _ _ _ _ q24 rfl rfl rfl false false q263
                                                  have q265 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                  have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 q14 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q267 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  have q268 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.negSucc 0)
                                                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q267
                                                  have q269 := Oom.fuse_pos _ _ _ _ _ _ q268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q219)
                                                  let q270 := Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000000000139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU
                                                    (Oom.dot (Int.ofNat 1) q10 Oom.dotZ)
                                                  have q271 := Oom.FM.Forward.constImp (Oom.Miss false q270) _ q269
                                                  have q272 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                  have q273 := Oom.fuse_cancel _ _ _ _ _ _ q272 (Oom.L l.G) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q274 := @Eq.refl ℤ (Int.negSucc 140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  have q275 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.negSucc 0) (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.negSucc 0) q274
                                                  have q276 := Oom.fuse_pos _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q262
                                                  have q277 := Oom.FM.Forward.constImp (Oom.Miss false q270) _ q276
                                                  have q278 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q19 q264 q271 q277)
                                                  have q279 := Oom.fuse_cancel _ _ _ _ _ _ q25 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 1000000000000000000000000000000000000000000000000000000139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q281 := Oom.fuse_pos _ _ _ _ _ _ q280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q278
                                                  have q282 := Oom.fuse_left _ _ _ _ _ _ q5 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 (Oom.L (Level.admin l)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0)
                                                    (Int.negSucc 1000000000000000000000000000000000000000000000000000000139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q23
                                                  have q285 := Oom.fuse_neg _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q281
                                                  have q286 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q12 q285)
                                                  have q287 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.L (Level.admin l)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    (Int.negSucc 1000000000000000000000000000000000000000000000000000000139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                  have q289 := Oom.fuse_pos _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q286
                                                  have q290 := Oom.fuse_neg _ _ _ _ _ _ q8 rfl rfl rfl true true q289
                                                  have q292 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1)
                                                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                  have q293 := Oom.fuse_cancel _ _ _ _ _ _ q292 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q294 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  have q295 := Oom.fuse_both _ _ _ _ _ _ q293 Oom.dotU (Int.negSucc 0)
                                                    (Int.negSucc 1000000000000000000000000000000000000000000000000000000139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q294
                                                  have q297 := fun (q1 : Nat.lt (Level.admin l) 0) => have q4 := (fun (q2 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L
                                                    (Level.admin l)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q2) :); have q291 := (Oom.FM.Forward.toHolds _ _
                                                    (Oom.FM.Forward.lift1 _ _ q4 q290) :); have q296 := (Oom.fuse_pos _ _ _ _ _ _ q295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true
                                                    (Int.negSucc 0) rfl) q291 :); (Oom.Laws.L_zeroRow _ rfl q296 :)
                                                  exact Nat.le_of_not_gt q297)
    run := fun p => (s ((p.1.2 u, p.2.1), p.2.2),
      resize l.calls (fun i => some (p.2.1 i)))
    gates := by
      dsimp
      (suffices q0 : (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + Scale.workerCost c + tally fun (i : Fin (Level.calls l)) => if h : i.val < m then OfNat.ofNat (nat_lit 0) + OfNat.ofNat
         (nat_lit 0) else OfNat.ofNat (nat_lit 0)) ≤ Level.cost l from (by
          set_option backward.isDefEq.respectTransparency false in
          have q2 := fun (q1 : Fin m) => @Call.bus_pin (Level.n l) (Level.w l)
          have q3 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin m) (Fin.fintype m)) q2
          have q5 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin g) (Fin.fintype g)) (fun (q4 : Fin g) => instFinitePinBool)
          have q6 := @instFinitePinProd _ _ _ _ q3 q5
          have q8 := fun (q7 : Fin m) => @Call.bus_ready (Level.n l) (Level.w l)
          have q9 := @instReadyForallOfFinitePin _ _ _ q8 (@Finite.of_fintype (Fin m) (Fin.fintype m)) q2
          have q11 := @instReadyForallOfFinitePin _ _ _ (fun (q10 : Fin g) => instReadyBool) (@Finite.of_fintype (Fin g) (Fin.fintype g)) (fun (q4 : Fin g) => instFinitePinBool)
          have q12 := @instReadyProdOfFinitePin _ _ _ _ q3 q5 q9 q11
          have q13 := @Cost.own (Frame l one × (Fin m → Call (Level.n l) (Level.w l)) × Bits g) instBusProd
          have q14 := Cost.snd (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q13)
          have q15 := Cost.fst (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q13)
          have q16 := Cost.pair (Cost.pair (Cost.eval q14 u) q15) (@Cost.snd _ _ _ _ _ _ _ _ (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q13))
          have q17 := @Finite.of_fintype (Fin (Level.calls l)) (Fin.fintype (Level.calls l))
          have q20 := @Gates.someOpt (Call (Level.n l) (Level.w l)) Call.bus
          have q23 := @Cost.const (Frame l one × (Fin m → Call (Level.n l) (Level.w l)) × Bits g) (Query (Level.n l) (Level.w l)) instBusOption (Deck.own (Frame l one × (Fin m → Call (Level.n l) (Level.w l)) × Bits g)) none
          have q25 := fun (q18 : Fin (Level.calls l)) => have q21 := (fun (q19 : q18.val < m) => Cost.map (Cost.eval q15 (⟨q18.val, q19⟩)) q20 :); (Cost.staticD _ _ _ _ _ q21 (fun (q22 : ¬q18.val < m) => q23) :)
          have q26 := @Cost.pair (Frame l one × (Fin m → Call (Level.n l) (Level.w l)) × Bits g) (0 + 0 + 0 + Scale.workerCost c) (tally fun (i : Fin (Level.calls l)) => if h : i.val < m then OfNat.ofNat (nat_lit 0) + OfNat.ofNat
            (nat_lit 0) else OfNat.ofNat (nat_lit 0)) SignType (Fin (Level.calls l) → Query (Level.n l) (Level.w l)) _ _ (Deck.own (Frame l one × (Fin m → Call (Level.n l) (Level.w l)) × Bits g)) (fun s_1 => s
            ((s_1.1.2 u, s_1.2.1), s_1.2.2)) (fun s => resize (Level.calls l) fun i => some (s.2.1 i)) (Cost.map q16 gs) (@Cost.lam _ _ _ q17 _ _ _ _ q25)
          exact Cost.le q26 q0))
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := 0 + 0 + 0 + Scale.workerCost c
       have q3 := @Finite.of_fintype (Fin (Level.calls l)) (Fin.fintype (Level.calls l))
       let q4 := tally fun (i : Fin (Level.calls l)) => if h : i.val < m then OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
       let q5 := q2 + q4
       let q7 := Oom.V l.GBits
       let q8 := Oom.dot (Int.ofNat 1) q7 Oom.dotZ
       let q9 := Oom.dot (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU q8
       let q11 := Oom.dot (Int.negSucc 0) q7 Oom.dotZ
       have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q7 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q16 := @Eq.refl ℤ (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       have q17 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q16
       have q21 := fun (q6 : Oom.Miss false q9 → False) (q10 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q11) → False) => have q19 := (fun (q13 : Oom.Holds false q9) => have q18 := (Oom.fuse_pos _ _ _ _ _ _ q17 (@Eq.refl Bool true)
         (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q13 :); (q10 q18 :) :); (Oom.pivot _ _ (fun (q12 : Oom.Miss false q9) => q6 q12) q19 :)
       let q23 := Oom.V c.S
       let q24 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q23 Oom.dotZ)
       have q29 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 140) (Int.ofNat 1)
       have q30 := Oom.fuse_left _ _ _ _ _ _ q29 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q23 (Int.negSucc 139) (Int.ofNat 1) rfl
       have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
       have q36 := fun (q22 : Oom.Miss false q24 → False) (q25 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 139) q23 q8)) → False) (q26 : Oom.Miss false q9) => have q34 := (fun (q28 : Oom.Holds false q24) =>
         have q33 := (Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl false _ q26 q28 :); (q25 q33 :) :); (Oom.pivot _ _ (fun (q27 : Oom.Miss false q24) => q22 q27) q34 :)
       let q38 := Oom.V (shield 1000000000000000000 * c.dS)
       have q40 := fun (q37 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.negSucc 0) q38 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q38 q23 _ _ rfl) q37)
       have q41 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
       have q42 := Oom.fuse_left _ _ _ _ _ _ q41 q38 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q44 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q45 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q44
       have q46 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
       have q47 := Oom.fuse_left _ _ _ _ _ _ q46 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 q38 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q44
       let q51 := Oom.V (shield 1000000000000000000 * c.R)
       have q53 := fun (q50 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q51 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q51 _ _ _ rfl) q50)
       let q55 := Oom.V (shield 1000000000000000000 * c.R0)
       have q57 := fun (q54 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q55 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q55 _ _ _ rfl) q54)
       have q58 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
       have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
       let q62 := Oom.V (shield 1000000000000000000 * c.M)
       have q64 := fun (q61 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q62 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q62 _ _ _ rfl) q61)
       have q65 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
       have q69 := fun (q67 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q67)
       have q70 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
       have q71 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q70)
       have q72 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
       have q74 := Oom.fuse_pos _ _ _ _ _ _ q73 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q71
       have q75 := Oom.fuse_left _ _ _ _ _ _ q41 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
       have q78 := Oom.fuse_neg _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q74
       have q79 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q69 q78)
       have q80 := Oom.fuse_pos _ _ _ _ _ _ q66 rfl rfl rfl true _ Oom.miss_zero q79
       have q81 := Oom.fuse_left _ _ _ _ _ _ q46 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q62 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q83 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
       have q84 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q83
       have q85 := Oom.fuse_neg _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q80
       have q86 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q62 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (@shield_eq _)) q85
       have q87 := Oom.fuse_cancel _ _ _ _ _ _ q58 q62 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
       have q89 := Oom.fuse_pos _ _ _ _ _ _ q88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q86)
       have q90 := Oom.fuse_left _ _ _ _ _ _ q41 q62 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q83
       have q93 := Oom.fuse_neg _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q89
       have q94 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q64 q93)
       have q95 := Oom.fuse_pos _ _ _ _ _ _ q60 rfl rfl rfl true _ Oom.miss_zero q94
       have q96 := Oom.fuse_left _ _ _ _ _ _ q46 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 q55 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q98 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
       have q99 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q98
       have q100 := Oom.fuse_neg _ _ _ _ _ _ q99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q95
       have q101 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q55 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (@shield_eq _)) q100
       have q102 := Oom.fuse_cancel _ _ _ _ _ _ q58 q55 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
       have q104 := Oom.fuse_pos _ _ _ _ _ _ q103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q101)
       have q105 := Oom.fuse_left _ _ _ _ _ _ q41 q55 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q98
       have q108 := Oom.fuse_neg _ _ _ _ _ _ q107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q104
       have q109 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q57 q108)
       have q110 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
       have q112 := Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q109
       have q113 := Oom.fuse_left _ _ _ _ _ _ q46 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q51 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q115 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
       have q116 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q115
       have q117 := Oom.fuse_neg _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q112
       have q118 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q51 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (@shield_eq _)) q117
       have q119 := Oom.fuse_cancel _ _ _ _ _ _ q58 q51 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 0) rfl
       have q121 := Oom.fuse_pos _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q118)
       have q122 := Oom.fuse_left _ _ _ _ _ _ q41 q51 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q115
       have q125 := Oom.fuse_neg _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q121
       have q126 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q53 q125)
       have q127 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 0) rfl
       have q129 := Oom.fuse_pos _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q126
       have q130 := Oom.fuse_neg _ _ _ _ _ _ q49 rfl rfl rfl false false q129
       have q131 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (@shield_eq _)) q130
       have q132 := Oom.fuse_cancel _ _ _ _ _ _ q58 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
         (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
       have q134 := Oom.fuse_pos _ _ _ _ _ _ q133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q131)
       have q135 := Oom.fuse_neg _ _ _ _ _ _ q45 rfl rfl rfl false false q134
       let q137 := Oom.L (c.s ^ shield 140)
       let q138 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q137 (Oom.dot (Int.negSucc 139) q23 Oom.dotZ))
       have q143 := Oom.fuse_left _ _ _ _ _ _ q58 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q144 := Oom.fuse_right _ _ _ _ _ _ q143 q23 (Int.negSucc 139) (Int.negSucc 139) rfl
       have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 q137 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q150 := fun (q136 : Oom.Miss false q138 → False) (q139 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q137 q8)) → False) (q140 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
         (Int.negSucc 139) q23 q8))) => have q148 := (fun (q142 : Oom.Holds false q138) => have q147 := (Oom.fuse_pos _ _ _ _ _ _ q146 rfl rfl rfl false _ q140 q142 :); (q139 q147 :) :);
         (Oom.pivot _ _ (fun (q141 : Oom.Miss false q138) => q136 q141) q148 :)
       have q151 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 140 :)) _ (shield_eq 140) (@Eq.refl Bool true)
       have q152 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 140)
       have q153 := Oom.fuse_right _ _ _ _ _ _ q152 q23 (Int.negSucc 139) (Int.ofNat 1) rfl
       let q154 := Oom.L c.s
       have q155 := Oom.fuse_left _ _ _ _ _ _ q153 q154 (Int.negSucc 139) (Int.negSucc 0) rfl
       have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q137 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q159 := Oom.L (2 ^ c.S)
       have q161 := fun (q158 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q154 (Oom.dot (Int.negSucc 0) q159 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q159 q154 _ _ rfl) q158)
       have q162 := Oom.fuse_right _ _ _ _ _ _ q41 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q163 := Oom.fuse_left _ _ _ _ _ _ q162 q159 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 q154 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q166 := Oom.fuse_cancel _ _ _ _ _ _ q58 q23 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 q159 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q169 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
       have q170 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q159 (Oom.dot (Int.negSucc 0) q23 Oom.dotZ))) q169
       have q171 := Oom.fuse_pos _ _ _ _ _ _ q168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q170
       have q172 := Oom.fuse_neg _ _ _ _ _ _ q165 rfl rfl rfl false false q171
       have q173 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q161 q172)
       have q174 := Oom.fuse_cancel _ _ _ _ _ _ q166 q154 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q176 := Oom.fuse_pos _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q173
       have q177 := Oom.fuse_neg _ _ _ _ _ _ q157 rfl rfl rfl false false q176
       have q178 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q137 (Oom.dot (Int.negSucc 139) q154 Oom.dotZ)))) _ q151 q177
       let q180 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L l.G) (Oom.dot (Int.negSucc 0) q137 Oom.dotZ))
       have q185 := Oom.fuse_right _ _ _ _ _ _ q143 q137 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 (Oom.L l.G) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q191 := fun (q179 : Oom.Miss false q180 → False) (q181 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L l.G) q8)) → False) (q182 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
         (Int.negSucc 0) q137 q8))) => have q189 := (fun (q184 : Oom.Holds false q180) => have q188 := (Oom.fuse_pos _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q182 q184 :); (q181 q188 :) :);
         (Oom.pivot _ _ (fun (q183 : Oom.Miss false q180) => q179 q183) q189 :)
       have q194 := fun (q192 : Oom.Miss false q180) => Oom.Laws.L_leRow _ _ (@Level.G_low c l) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q137 _ _ _ rfl) q192)
       have q195 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Level.G_pow c l))
       have q196 := Oom.fuse_right _ _ _ _ _ _ q41 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q197 := Oom.fuse_left _ _ _ _ _ _ q196 (Oom.L (2 ^ l.GBits) :) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 (Oom.L l.G) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q200 := Oom.fuse_cancel _ _ _ _ _ _ q58 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 (Oom.L (2 ^ l.GBits) :) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q203 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ l.GBits :))
       have q204 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ l.GBits)) q8) :) q203
       have q205 := Oom.fuse_pos _ _ _ _ _ _ q202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q204
       have q206 := Oom.fuse_neg _ _ _ _ _ _ q199 rfl rfl rfl false false q205
       have q207 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L l.G) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ l.GBits)) Oom.dotZ))) :) _ q195 q206
       have q208 := Oom.combine _ _ _ q150 q178 (Oom.combine _ _ _ q191 q194 q207)
       have q209 := Oom.combine _ _ _ q36 (Oom.FM.Forward.lift1 _ _ q40 q135) q208
       let q211 := Oom.V (2 ^ c.dS)
       let q212 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 96) q211 q11)
       have q217 := Oom.fuse_nil (Int.ofNat 96) (Int.ofNat 140) (Int.ofNat 44)
       have q218 := Oom.fuse_both _ _ _ _ _ _ q217 q7 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 q211 (Int.negSucc 139) (Int.ofNat 96) rfl
       have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q224 := fun (q210 : Oom.Miss true q212 → False) (q213 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 139) q211 q8)) → False) (q214 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q11)) =>
         have q222 := (fun (q216 : Oom.Holds true q212) => have q221 := (Oom.fuse_pos _ _ _ _ _ _ q220 rfl rfl rfl false _ q214 q216 :); (q213 q221 :) :); (Oom.pivot _ _ (fun (q215 : Oom.Miss true q212) => q210 q215) q222 :)
       let q226 := Oom.dot (Int.ofNat 96) q23 q11
       let q227 := Oom.dot (Int.ofNat 0) Oom.dotU q226
       have q232 := Oom.fuse_nil (Int.ofNat 96) (Int.ofNat 1) (Int.ofNat 1)
       have q233 := Oom.fuse_right _ _ _ _ _ _ q232 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q234 := Oom.fuse_left _ _ _ _ _ _ q233 q211 (Int.ofNat 1) (Int.ofNat 96) rfl
       have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 q23 (Int.negSucc 0) (Int.ofNat 96) rfl
       have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q240 := fun (q225 : Oom.Miss true q227 → False) (q228 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 (Oom.dot (Int.ofNat 1) q211 Oom.dotZ))) → False) (q229 : Oom.Miss true q212) =>
         have q238 := (fun (q231 : Oom.Holds true q227) => have q237 := (Oom.fuse_pos _ _ _ _ _ _ q236 rfl rfl rfl false _ q229 q231 :); (q228 q237 :) :); (Oom.pivot _ _ (fun (q230 : Oom.Miss true q227) => q225 q230) q238 :)
       let q242 := Oom.V l.tBits
       let q243 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q242 Oom.dotZ)
       have q248 := Oom.fuse_left _ _ _ _ _ _ q58 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q249 := Oom.fuse_left _ _ _ _ _ _ q248 q23 (Int.ofNat 96) (Int.ofNat 96) rfl
       have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 q242 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q255 := fun (q241 : Oom.Miss false q243 → False) (q244 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q242 q226)) → False) (q245 : Oom.Miss true q227) => have q253 := (fun
         (q247 : Oom.Holds false q243) => have q252 := (Oom.fuse_pos _ _ _ _ _ _ q251 rfl rfl rfl true _ q245 q247 :); (q244 q252 :) :); (Oom.pivot _ _ (fun (q246 : Oom.Miss false q243) => q241 q246) q253 :)
       let q257 := Oom.L l.t
       let q258 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q257 (Oom.dot (Int.negSucc 0) q242 Oom.dotZ))
       have q263 := Oom.fuse_right _ _ _ _ _ _ q249 q242 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q264 := Oom.fuse_cancel _ _ _ _ _ _ q263 q257 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q269 := fun (q256 : Oom.Miss false q258 → False) (q259 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q257 q226)) → False) (q260 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
         (Int.negSucc 0) q242 q226))) => have q267 := (fun (q262 : Oom.Holds false q258) => have q266 := (Oom.fuse_pos _ _ _ _ _ _ q265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q260 q262 :); (q259 q266 :) :);
         (Oom.pivot _ _ (fun (q261 : Oom.Miss false q258) => q256 q261) q267 :)
       have q271 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Level.t_pow c l))
       have q273 := fun (q270 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q257 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ l.tBits)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q271 (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ _ q257 _ _ rfl) q270)
       have q274 := Oom.fuse_right _ _ _ _ _ _ q41 q242 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q275 := Oom.fuse_left _ _ _ _ _ _ q274 (Oom.L (2 ^ l.tBits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q276 := Oom.fuse_cancel _ _ _ _ _ _ q275 q257 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q278 := Oom.fuse_cancel _ _ _ _ _ _ q58 q242 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q279 := Oom.fuse_cancel _ _ _ _ _ _ q278 (Oom.L (2 ^ l.tBits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q281 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ l.tBits :))
       have q282 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ l.tBits)) (Oom.dot (Int.negSucc 0) q242 Oom.dotZ)) :) q281
       have q283 := Oom.fuse_pos _ _ _ _ _ _ q280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q282
       have q284 := Oom.fuse_neg _ _ _ _ _ _ q277 rfl rfl rfl false false q283
       let q286 := Oom.L q5
       let q287 := Oom.L l.d
       let q288 := Oom.V l.d
       let q289 := Oom.dot (Int.ofNat 1) q287 (Oom.dot (Int.ofNat 1) q288 (Oom.dot (Int.ofNat 124) q23 Oom.dotZ))
       let q290 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q286 q289)
       have q295 := Oom.fuse_both _ _ _ _ _ _ q248 q23 (Int.negSucc 27) (Int.ofNat 124) (Int.ofNat 96) rfl
       have q296 := Oom.fuse_left _ _ _ _ _ _ q295 q257 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q297 := Oom.fuse_cancel _ _ _ _ _ _ q296 q288 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 q287 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q286 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q304 := fun (q285 : Oom.Miss false q290 → False) (q291 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q286 (Oom.dot (Int.negSucc 0) q287 (Oom.dot (Int.negSucc 0) q288 (Oom.dot (Int.negSucc 0) q257
         (Oom.dot (Int.negSucc 27) q23 q11)))))) → False) (q292 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q257 q226))) => have q302 := (fun (q294 : Oom.Holds false q290) =>
         have q301 := (Oom.fuse_pos _ _ _ _ _ _ q300 rfl rfl rfl true _ q292 q294 :); (q291 q301 :) :); (Oom.pivot _ _ (fun (q293 : Oom.Miss false q290) => q285 q293) q302 :)
       have q305 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
       let q306 := Oom.L q2
       have q307 := Oom.fuse_right _ _ _ _ _ _ q41 q23 (Int.ofNat 124) (Int.negSucc 123) rfl
       have q308 := Oom.fuse_right _ _ _ _ _ _ q307 q288 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q309 := Oom.fuse_right _ _ _ _ _ _ q308 q287 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q310 := Oom.fuse_left _ _ _ _ _ _ q309 q306 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q313 := Oom.fuse_cancel _ _ _ _ _ _ q58 q23 (Int.negSucc 123) (Int.ofNat 124) rfl
       have q314 := Oom.fuse_cancel _ _ _ _ _ _ q313 q288 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 q306 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q318 := And.right (And.right (@Oom.Laws.L_add_up _ _ q2 rfl))
       let q320 := Oom.L (c.P * c.s ^ shield 128)
       let q321 := Oom.L (c.s ^ shield 128)
       let q322 := Oom.L c.P
       have q325 := fun (q319 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q320 (Oom.dot (Int.ofNat 1) q321 (Oom.dot (Int.ofNat 1) q322 Oom.dotZ))))) (q323 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
         (Oom.dot (Int.negSucc 0) q320 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q320 _ _ _ (@Oom.Order.step _ _ q322 q321 _ _ rfl) rfl) q319) q323
       have q326 := Oom.fuse_left _ _ _ _ _ _ q309 q322 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q327 := Oom.fuse_left _ _ _ _ _ _ q326 q321 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q328 := Oom.fuse_cancel _ _ _ _ _ _ q327 q320 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q329 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q330 := Oom.fuse_both _ _ _ _ _ _ q58 q23 (Int.negSucc 123) (Int.ofNat 128) (Int.ofNat 4) rfl
       have q331 := Oom.fuse_left _ _ _ _ _ _ q330 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q332 := Oom.fuse_left _ _ _ _ _ _ q331 q287 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q333 := Oom.fuse_left _ _ _ _ _ _ q332 q322 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q334 := Oom.fuse_cancel _ _ _ _ _ _ q333 q321 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q336 := Oom.fuse_cancel _ _ _ _ _ _ q58 q23 (Int.ofNat 4) (Int.negSucc 3) rfl
       have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 q288 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q339 := Oom.fuse_cancel _ _ _ _ _ _ q338 q322 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q340 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q341 := Oom.L (2 ^ c.h * c.h / c.s ^ 4)
       have q342 := Oom.fuse_right _ _ _ _ _ _ q41 q23 (Int.negSucc 3) (Int.ofNat 4) rfl
       have q343 := Oom.fuse_right _ _ _ _ _ _ q342 q288 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q344 := Oom.fuse_right _ _ _ _ _ _ q343 q287 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q345 := Oom.fuse_left _ _ _ _ _ _ q344 q341 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q346 := Oom.fuse_cancel _ _ _ _ _ _ q345 q322 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q349 := Oom.L (c.s ^ 4)
       let q350 := Oom.L (2 ^ c.h * c.h)
       let q352 := Oom.dot (Int.negSucc 0) q341 Oom.dotZ
       have q354 := fun (q348 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q341 (Oom.dot (Int.negSucc 0) q349 (Oom.dot (Int.ofNat 1) q350 Oom.dotZ))))) (q351 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU q352)) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q341 _ _ _ (@Oom.Order.step _ _ q350 q349 _ _ rfl) rfl) q348) q351
       have q355 := Oom.fuse_left _ _ _ _ _ _ q344 q350 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q356 := Oom.fuse_left _ _ _ _ _ _ q355 q349 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q341 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q359 := Oom.fuse_left _ _ _ _ _ _ q336 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q360 := Oom.fuse_left _ _ _ _ _ _ q359 q287 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q361 := Oom.fuse_left _ _ _ _ _ _ q360 q350 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q362 := Oom.fuse_cancel _ _ _ _ _ _ q361 q349 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q363 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q364 := Oom.fuse_cancel _ _ _ _ _ _ q58 q288 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q365 := Oom.fuse_cancel _ _ _ _ _ _ q364 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 q350 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       let q369 := Oom.L c.h
       let q370 := Oom.L (2 ^ c.h)
       let q372 := Oom.dot (Int.negSucc 0) q350 Oom.dotZ
       have q373 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 ^ c.h * c.h :))
       have q375 := fun (q368 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q350 (Oom.dot (Int.ofNat 1) q369 (Oom.dot (Int.ofNat 1) q370 Oom.dotZ))))) (q371 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU q372)) => And.left q373 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q350 _ _ _ (@Oom.Order.step _ _ q370 q369 _ _ rfl) rfl) q368) q371
       have q376 := Oom.fuse_right _ _ _ _ _ _ q41 q288 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q377 := Oom.fuse_left _ _ _ _ _ _ q376 q370 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q378 := Oom.fuse_right _ _ _ _ _ _ q377 q287 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q379 := Oom.fuse_left _ _ _ _ _ _ q378 q369 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q382 := Oom.fuse_left _ _ _ _ _ _ q58 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q383 := Oom.fuse_left _ _ _ _ _ _ q382 q370 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q384 := Oom.fuse_cancel _ _ _ _ _ _ q383 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 q369 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q387 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.h :))
       have q388 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ d))
       have q389 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V c.h) (Oom.dot (Int.ofNat 1) q288 Oom.dotZ))) q388
       have q390 := Oom.fuse_cancel _ _ _ _ _ _ q364 (Oom.V c.h) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q391 := Oom.fuse_both _ _ _ _ _ _ q390 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q392 := Oom.fuse_pos _ _ _ _ _ _ q391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q389
       have q393 := Oom.fuse_left _ _ _ _ _ _ q376 (Oom.V c.h) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q394 := Oom.fuse_cancel _ _ _ _ _ _ q393 q370 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q395 := Oom.fuse_both _ _ _ _ _ _ q394 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q396 := Oom.fuse_neg _ _ _ _ _ _ q395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q392
       have q397 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q370 (Oom.dot (Int.ofNat 1) (Oom.V c.h) Oom.dotZ)))) _ q387 q396
       have q398 := Oom.fuse_cancel _ _ _ _ _ _ q364 q370 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q400 := Oom.fuse_pos _ _ _ _ _ _ q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q397)
       have q401 := Oom.fuse_pos _ _ _ _ _ _ q386 rfl rfl rfl true _ q400 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ d))))
       have q402 := Oom.fuse_neg _ _ _ _ _ _ q381 rfl rfl rfl false false q401
       have q403 := Oom.fuse_right _ _ _ _ _ _ q58 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q404 := Oom.fuse_left _ _ _ _ _ _ q403 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q405 := Oom.fuse_cancel _ _ _ _ _ _ q404 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q407 := Oom.fuse_left _ _ _ _ _ _ q58 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
       let q408 := Oom.V c.dT
       have q409 := Oom.fuse_right _ _ _ _ _ _ q407 q408 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
       have q410 := Oom.fuse_cancel _ _ _ _ _ _ q409 q288 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q412 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
       have q413 := Oom.fuse_left _ _ _ _ _ _ q412 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q414 := Oom.fuse_right _ _ _ _ _ _ q413 (Oom.V c.dp) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
       have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 q408 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q417 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
       have q418 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000)
       have q419 := Oom.fuse_both _ _ _ _ _ _ q417 q23 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000) q418
       have q420 := Oom.fuse_cancel _ _ _ _ _ _ q419 (Oom.V c.dp) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q421 := Oom.fuse_both _ _ _ _ _ _ q420 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q422 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q40 q135)
       have q423 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000001)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q424 := Oom.fuse_cancel _ _ _ _ _ _ q423 q23 (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q425 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q426 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q425
       have q427 := Oom.fuse_pos _ _ _ _ _ _ q426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q422
       have q430 := fun (q428 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dp) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q428)
       have q431 := Oom.fuse_right _ _ _ _ _ _ q41 q23 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q432 := Oom.fuse_left _ _ _ _ _ _ q431 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q433 := Oom.fuse_cancel _ _ _ _ _ _ q432 (Oom.V c.dp) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q434 := Oom.fuse_both _ _ _ _ _ _ q433 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q435 := Oom.fuse_cancel _ _ _ _ _ _ q58 q23 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
       have q436 := Oom.fuse_cancel _ _ _ _ _ _ q435 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q438 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q23 Oom.dotZ)))
         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
       have q439 := Oom.fuse_pos _ _ _ _ _ _ q437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q438
       have q440 := Oom.fuse_neg _ _ _ _ _ _ q434 rfl rfl rfl false false q439
       have q441 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q430 q440)
       have q442 := Oom.fuse_pos _ _ _ _ _ _ q421 rfl rfl rfl true _ q427 q441
       let q444 := Oom.V (shield 1000000000000000000 * c.dJ)
       have q446 := fun (q443 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q408 (Oom.dot (Int.negSucc 0) q444 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q444 q408 _ _ rfl) q443)
       have q447 := Oom.fuse_right _ _ _ _ _ _ q41 (Oom.V c.dp) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
       have q448 := Oom.fuse_left _ _ _ _ _ _ q447 q444 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q449 := Oom.fuse_cancel _ _ _ _ _ _ q448 q408 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q450 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q451 := Oom.fuse_right _ _ _ _ _ _ q46 (Oom.V c.dp) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q452 := Oom.fuse_left _ _ _ _ _ _ q451 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q453 := Oom.fuse_cancel _ _ _ _ _ _ q452 q444 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q454 := Oom.fuse_both _ _ _ _ _ _ q453 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q457 := fun (q455 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q455)
       have q458 := Oom.fuse_right _ _ _ _ _ _ q41 (Oom.V c.dp) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q459 := Oom.fuse_left _ _ _ _ _ _ q458 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q462 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V c.dp) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
       have q463 := Oom.fuse_cancel _ _ _ _ _ _ q462 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q464 := Oom.fuse_both _ _ _ _ _ _ q463 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q465 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dp) Oom.dotZ)))
         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
       have q466 := Oom.fuse_pos _ _ _ _ _ _ q464 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q465
       have q467 := Oom.fuse_neg _ _ _ _ _ _ q461 rfl rfl rfl false false q466
       have q468 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q457 q467)
       have q469 := Oom.fuse_cancel _ _ _ _ _ _ q462 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q470 := Oom.fuse_both _ _ _ _ _ _ q469 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q471 := Oom.fuse_pos _ _ _ _ _ _ q470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q468
       have q472 := Oom.fuse_neg _ _ _ _ _ _ q454 rfl rfl rfl false false q471
       have q473 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q444 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (shield_eq 1000000000000000000)) q472
       have q474 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V c.dp) (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
       have q475 := Oom.fuse_cancel _ _ _ _ _ _ q474 q444 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q476 := Oom.fuse_both _ _ _ _ _ _ q475 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q477 := Oom.fuse_pos _ _ _ _ _ _ q476 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q473)
       have q478 := Oom.fuse_neg _ _ _ _ _ _ q450 rfl rfl rfl false false q477
       have q479 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q446 q478)
       have q480 := Oom.fuse_pos _ _ _ _ _ _ q416 rfl rfl rfl true _ q442 q479
       have q483 := fun (q481 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q288 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (@Level.d_strong c l)
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q288 _ _ rfl) q481)
       have q484 := Oom.fuse_right _ _ _ _ _ _ q41 q408 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q485 := Oom.fuse_left _ _ _ _ _ _ q484 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 q288 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q488 := Oom.fuse_cancel _ _ _ _ _ _ q58 q408 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
       have q489 := Oom.fuse_cancel _ _ _ _ _ _ q488 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q491 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot (Int.negSucc 999999999999999999) q408 Oom.dotZ)))
         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
       have q492 := Oom.fuse_pos _ _ _ _ _ _ q490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q491
       have q493 := Oom.fuse_neg _ _ _ _ _ _ q487 rfl rfl rfl false false q492
       have q494 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q483 q493)
       have q495 := Oom.fuse_pos _ _ _ _ _ _ q411 rfl rfl rfl true _ q480 q494
       have q498 := fun (q496 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q287 (Oom.dot (Int.negSucc 0) q154 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Level.d_low c l) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q154 q287 _ _ rfl) q496)
       have q499 := Oom.fuse_left _ _ _ _ _ _ q162 q154 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q500 := Oom.fuse_cancel _ _ _ _ _ _ q499 q287 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q502 := Oom.fuse_neg _ _ _ _ _ _ q501 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q176
       have q503 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q498 q502)
       have q504 := Oom.fuse_pos _ _ _ _ _ _ q406 rfl rfl rfl true _ q495 q503
       have q505 := Oom.fuse_right _ _ _ _ _ _ q376 q287 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q506 := Oom.fuse_cancel _ _ _ _ _ _ q505 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q508 := Oom.fuse_neg _ _ _ _ _ _ q507 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q504
       have q509 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q375 q402 q508)
       have q510 := Oom.fuse_pos _ _ _ _ _ _ q367 rfl rfl rfl true _ Oom.miss_zero q509
       have q511 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
       have q512 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
       have q513 := Oom.fuse_right _ _ _ _ _ _ q512 q23 (Int.negSucc 3) (Int.ofNat 1) rfl
       have q514 := Oom.fuse_left _ _ _ _ _ _ q513 q154 (Int.negSucc 3) (Int.negSucc 0) rfl
       have q515 := Oom.fuse_cancel _ _ _ _ _ _ q514 q349 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q516 := Oom.fuse_both _ _ _ _ _ _ q515 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q517 := Oom.fuse_neg _ _ _ _ _ _ q516 rfl rfl rfl false false q176
       have q518 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q349 (Oom.dot (Int.negSucc 3) q154 Oom.dotZ)))) _ q511 q517
       have q519 := Oom.fuse_pos _ _ _ _ _ _ q363 rfl rfl rfl true _ q510 (Oom.FM.Forward.toHolds _ _ q518)
       have q520 := Oom.fuse_neg _ _ _ _ _ _ q358 rfl rfl rfl false false q519
       have q521 := Oom.fuse_both _ _ _ _ _ _ q58 q23 (Int.ofNat 4) (Int.negSucc 0) (Int.ofNat 3) rfl
       have q522 := Oom.fuse_left _ _ _ _ _ _ q521 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q523 := Oom.fuse_cancel _ _ _ _ _ _ q522 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q525 := Oom.fuse_left _ _ _ _ _ _ q58 q23 (Int.ofNat 3) (Int.ofNat 3) rfl
       have q526 := Oom.fuse_right _ _ _ _ _ _ q525 q408 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
       have q527 := Oom.fuse_cancel _ _ _ _ _ _ q526 q288 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q528 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q529 := Oom.fuse_left _ _ _ _ _ _ q412 q23 (Int.ofNat 3) (Int.ofNat 3) rfl
       have q530 := Oom.fuse_right _ _ _ _ _ _ q529 (Oom.V c.dp) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
       have q531 := Oom.fuse_cancel _ _ _ _ _ _ q530 q408 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q532 := Oom.fuse_both _ _ _ _ _ _ q531 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q533 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999999999999999999999999999999999999999997)
         (Int.ofNat 999999999999999999999999999999999999999999999999999999999999999999999997000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q534 := Oom.fuse_cancel _ _ _ _ _ _ q533 q23 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999996) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q535 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999997000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q536 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q535
       have q537 := Oom.fuse_pos _ _ _ _ _ _ q536 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q422
       have q538 := Oom.fuse_both _ _ _ _ _ _ q417 q23 (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999996) rfl
       have q539 := Oom.fuse_cancel _ _ _ _ _ _ q538 (Oom.V c.dp) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q540 := Oom.fuse_both _ _ _ _ _ _ q539 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q541 := Oom.fuse_pos _ _ _ _ _ _ q540 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q537 q441
       have q542 := Oom.fuse_pos _ _ _ _ _ _ q532 rfl rfl rfl true _ q541 q479
       have q543 := Oom.fuse_pos _ _ _ _ _ _ q528 rfl rfl rfl true _ q542 q494
       have q544 := Oom.fuse_pos _ _ _ _ _ _ q524 rfl rfl rfl true _ q543 q503
       have q545 := Oom.fuse_cancel _ _ _ _ _ _ q344 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q546 := Oom.fuse_both _ _ _ _ _ _ q545 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q547 := Oom.fuse_neg _ _ _ _ _ _ q546 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q544
       have q548 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q354 q520 q547)
       have q549 := Oom.fuse_cancel _ _ _ _ _ _ q338 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q550 := Oom.fuse_both _ _ _ _ _ _ q549 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q551 := Oom.fuse_pos _ _ _ _ _ _ q550 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q548
       have q552 := Oom.fuse_neg _ _ _ _ _ _ q347 rfl rfl rfl false false q551
       have q553 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q322 (Oom.dot (Int.ofNat 1) q341 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Scale.P_eq c))) q552
       have q554 := Oom.fuse_pos _ _ _ _ _ _ q340 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q553)
       have q555 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ shield 128 :)) _ (shield_eq 128) (@Eq.refl Bool true)
       have q556 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 128)
       have q557 := Oom.fuse_right _ _ _ _ _ _ q556 q23 (Int.ofNat 128) (Int.negSucc 0) rfl
       have q558 := Oom.fuse_left _ _ _ _ _ _ q557 q154 (Int.ofNat 128) (Int.ofNat 1) rfl
       have q559 := Oom.fuse_cancel _ _ _ _ _ _ q558 q321 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q560 := Oom.fuse_both _ _ _ _ _ _ q559 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q561 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
       have q562 := Oom.fuse_right _ _ _ _ _ _ q41 q23 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q563 := Oom.fuse_left _ _ _ _ _ _ q562 q159 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q564 := Oom.fuse_cancel _ _ _ _ _ _ q563 q154 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q566 := Oom.fuse_cancel _ _ _ _ _ _ q58 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q567 := Oom.fuse_cancel _ _ _ _ _ _ q566 q159 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q568 := Oom.fuse_both _ _ _ _ _ _ q567 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q569 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
       have q570 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q159 (Oom.dot (Int.ofNat 1) q23 Oom.dotZ))) q569
       have q571 := Oom.fuse_pos _ _ _ _ _ _ q568 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q570
       have q572 := Oom.fuse_neg _ _ _ _ _ _ q565 rfl rfl rfl false false q571
       have q573 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q154 (Oom.dot (Int.ofNat 1) q159 Oom.dotZ)))) _ q561 q572
       have q574 := Oom.fuse_cancel _ _ _ _ _ _ q566 q154 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q576 := Oom.fuse_pos _ _ _ _ _ _ q575 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q573)
       have q577 := Oom.fuse_neg _ _ _ _ _ _ q560 rfl rfl rfl false false q576
       have q578 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q579 := Oom.fuse_cancel _ _ _ _ _ _ q578 q23 (Int.negSucc 127) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q580 := @Eq.refl ℤ (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q581 := Oom.fuse_both _ _ _ _ _ _ q579 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q580
       have q582 := Oom.fuse_pos _ _ _ _ _ _ q581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q422
       have q583 := Oom.fuse_right _ _ _ _ _ _ q41 q23 (Int.ofNat 128) (Int.negSucc 127) rfl
       have q584 := Oom.fuse_cancel _ _ _ _ _ _ q583 q321 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q586 := Oom.fuse_neg _ _ _ _ _ _ q585 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q582
       have q587 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q321 (Oom.dot (Int.ofNat 128) q154 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
         (Int.negSucc 0) q321 Oom.dotZ))) _ q555 q577 q586
       have q588 := Oom.fuse_pos _ _ _ _ _ _ q335 rfl rfl rfl true _ q554 (Oom.FM.Forward.toHolds _ _ q587)
       have q589 := Oom.fuse_neg _ _ _ _ _ _ q329 rfl rfl rfl false false q588
       have q590 := Oom.fuse_both _ _ _ _ _ _ q58 q23 (Int.negSucc 123) (Int.negSucc 0) (Int.negSucc 124) rfl
       have q591 := Oom.fuse_left _ _ _ _ _ _ q590 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q592 := Oom.fuse_cancel _ _ _ _ _ _ q591 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q593 := Oom.fuse_both _ _ _ _ _ _ q592 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q594 := Oom.fuse_left _ _ _ _ _ _ q58 q23 (Int.negSucc 124) (Int.negSucc 124) rfl
       have q595 := Oom.fuse_right _ _ _ _ _ _ q594 q408 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
       have q596 := Oom.fuse_cancel _ _ _ _ _ _ q595 q288 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q597 := Oom.fuse_both _ _ _ _ _ _ q596 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q598 := Oom.fuse_left _ _ _ _ _ _ q412 q23 (Int.negSucc 124) (Int.negSucc 124) rfl
       have q599 := Oom.fuse_right _ _ _ _ _ _ q598 (Oom.V c.dp) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
       have q600 := Oom.fuse_cancel _ _ _ _ _ _ q599 q408 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q601 := Oom.fuse_both _ _ _ _ _ _ q600 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q602 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000125)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q603 := Oom.fuse_cancel _ _ _ _ _ _ q602 q23 (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000124) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q604 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q605 := Oom.fuse_both _ _ _ _ _ _ q603 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q604
       have q606 := Oom.fuse_pos _ _ _ _ _ _ q605 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q422
       have q607 := Oom.fuse_both _ _ _ _ _ _ q417 q23 (Int.negSucc 124) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000124) rfl
       have q608 := Oom.fuse_cancel _ _ _ _ _ _ q607 (Oom.V c.dp) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q609 := Oom.fuse_both _ _ _ _ _ _ q608 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q610 := Oom.fuse_pos _ _ _ _ _ _ q609 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q606 q441
       have q611 := Oom.fuse_pos _ _ _ _ _ _ q601 rfl rfl rfl true _ q610 q479
       have q612 := Oom.fuse_pos _ _ _ _ _ _ q597 rfl rfl rfl true _ q611 q494
       have q613 := Oom.fuse_pos _ _ _ _ _ _ q593 rfl rfl rfl true _ q612 q503
       have q614 := Oom.fuse_cancel _ _ _ _ _ _ q309 q320 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q615 := Oom.fuse_both _ _ _ _ _ _ q614 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q616 := Oom.fuse_neg _ _ _ _ _ _ q615 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q613
       have q617 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q325 q589 q616)
       have q618 := Oom.fuse_cancel _ _ _ _ _ _ q315 q320 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q619 := Oom.fuse_both _ _ _ _ _ _ q618 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q620 := Oom.fuse_pos _ _ _ _ _ _ q619 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q617
       let q621 := Oom.L (Scale.workerCost c)
       have q622 := Oom.fuse_left _ _ _ _ _ _ q309 q320 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q623 := Oom.fuse_cancel _ _ _ _ _ _ q622 q621 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q624 := Oom.fuse_both _ _ _ _ _ _ q623 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q625 := Oom.fuse_neg _ _ _ _ _ _ q624 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q620
       have q626 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q621 (Oom.dot (Int.ofNat 1) q320 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q625
       have q627 := Oom.fuse_cancel _ _ _ _ _ _ q315 q621 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q628 := Oom.fuse_both _ _ _ _ _ _ q627 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q629 := Oom.fuse_pos _ _ _ _ _ _ q628 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q626)
       have q630 := Oom.fuse_left _ _ _ _ _ _ q309 q621 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q631 := Oom.fuse_cancel _ _ _ _ _ _ q630 q306 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q632 := Oom.fuse_both _ _ _ _ _ _ q631 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q633 := Oom.fuse_neg _ _ _ _ _ _ q632 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q629
       have q634 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
       have q635 := Oom.fuse_left _ _ _ _ _ _ q41 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q636 := Oom.fuse_cancel _ _ _ _ _ _ q635 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q637 := Oom.fuse_both _ _ _ _ _ _ q636 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q638 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q639 := Oom.fuse_both _ _ _ _ _ _ q638 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
       have q640 := Oom.fuse_pos _ _ _ _ _ _ q639 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
       have q641 := Oom.fuse_neg _ _ _ _ _ _ q637 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q640
       have q642 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
       have q643 := Oom.fuse_both _ _ _ _ _ _ q638 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q644 := Oom.fuse_pos _ _ _ _ _ _ q643 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
       have q645 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q644
       have q646 := Oom.fuse_cancel _ _ _ _ _ _ q635 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q647 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q648 := Oom.fuse_neg _ _ _ _ _ _ q647 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q640
       have q649 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q642) q648 q645
       have q650 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q651 := Oom.fuse_both _ _ _ _ _ _ q650 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q652 := Oom.fuse_pos _ _ _ _ _ _ q651 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q649)
       have q653 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q652
       have q654 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q634) q641 q653
       have q655 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q656 := Oom.fuse_both _ _ _ _ _ _ q655 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q657 := Oom.fuse_pos _ _ _ _ _ _ q656 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q654)
       have q658 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q306 q289))) _ q657
       have q659 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q306 (Oom.dot (Int.ofNat 1) q621 Oom.dotZ)))) _ _ q318 q633 q658
       have q660 := Oom.fuse_pos _ _ _ _ _ _ q317 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q659)
       have q661 := Oom.fuse_neg _ _ _ _ _ _ q312 rfl rfl rfl false false q660
       let q662 := peak fun (i : Fin (Level.calls l)) => if h : i.val < m then OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
       have q663 := @Eq.refl ℕ (Nat.card (Fin (Level.calls l)) * q662)
       have q664 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q663))
       have q672 := fun (q665 : Fin (Level.calls l)) => have q666 := (@dite_up (q665.val < m) (Nat.decLt q665.val m) (fun h => 0 + 0) (fun h => 0) :); have q668 := (fun (q667 : PLift (q665.val < m)) => Nat.le_refl (0 + 0) :);
         have q670 := (fun (q669 : PLift ¬q665.val < m) => Nat.le_refl 0 :); have q671 := (Oom.Push.maxi _ _ _ _ (peak_le q668) (peak_le q670) :); (Nat.le_trans q666 q671 :)
       have q673 := Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max (0 + 0) 0))
       have q674 := Oom.fuse_left _ _ _ _ _ _ q41 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q675 := Oom.fuse_cancel _ _ _ _ _ _ q674 (Oom.L (max (0 + 0) 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q677 := Oom.fuse_both _ _ _ _ _ _ q650 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
       have q678 := Oom.fuse_pos _ _ _ _ _ _ q677 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q649)
       have q679 := Oom.fuse_neg _ _ _ _ _ _ q676 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q678
       have q680 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max (0 + 0) 0)) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
         (Oom.dot (Int.negSucc 0) (Oom.L (max (0 + 0) 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ q673 q679 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q635 _ _ _ (@Eq.refl ℤ
         (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q640)
       have q681 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L (max (0 + 0) 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q682 := Oom.fuse_both _ _ _ _ _ _ q681 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q683 := Oom.fuse_pos _ _ _ _ _ _ q682 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q680)
       have q684 := Oom.fuse_left _ _ _ _ _ _ q41 (Oom.L (max (0 + 0) 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q685 := Oom.fuse_cancel _ _ _ _ _ _ q684 (Oom.L q662) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q687 := Oom.fuse_neg _ _ _ _ _ _ q686 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q683
       have q688 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q662) (Oom.dot (Int.ofNat 1) (Oom.L (max (0 + 0) 0)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q672)) q687
       have q689 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L q662) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q691 := Oom.fuse_pos _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q688)
       let q692 := Oom.L (Nat.card (Fin (Level.calls l)) * q662)
       let q693 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q692 Oom.dotZ)
       have q694 := Oom.FM.Forward.constImp (Oom.Miss false q693) _ q691
       have q695 := Oom.FM.Forward.lift2 (Oom.Miss false q693) _ _ q664 (@Oom.FM.Forward.trivialImp _) q694
       have q696 := Oom.fuse_cancel _ _ _ _ _ _ q58 q692 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q697 := Oom.fuse_both _ _ _ _ _ _ q696 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
       have q698 := Oom.fuse_pos _ _ _ _ _ _ q697 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q695)
       have q699 := Oom.fuse_left _ _ _ _ _ _ q41 q692 (Int.ofNat 1) (Int.ofNat 1) rfl
       let q700 := @Oom.L (@Finset.sum (Fin (Level.calls l)) ℕ _ (@Finset.univ (Fin (Level.calls l)) (Fintype.ofFinite (Fin (Level.calls l)))) (fun i => if h : i.val < m then 0 + 0 else 0))
       have q701 := Oom.fuse_cancel _ _ _ _ _ _ q699 q700 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q702 := Oom.fuse_both _ _ _ _ _ _ q701 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q703 := Oom.fuse_neg _ _ _ _ _ _ q702 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q698
       have q704 := @Oom.sum_bound (Fin (Level.calls l)) (Fintype.ofFinite (Fin (Level.calls l))) (fun i => if h : i.val < m then 0 + 0 else 0)
       have q705 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q700 (Oom.dot (Int.ofNat 1) q692 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q704) q703
       have q706 := Oom.fuse_cancel _ _ _ _ _ _ q58 q700 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q707 := Oom.fuse_both _ _ _ _ _ _ q706 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
       have q708 := Oom.fuse_pos _ _ _ _ _ _ q707 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q705)
       have q709 := Oom.fuse_left _ _ _ _ _ _ q41 q700 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q710 := Oom.fuse_cancel _ _ _ _ _ _ q709 (Oom.L q4) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q711 := Oom.fuse_both _ _ _ _ _ _ q710 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q712 := Oom.fuse_neg _ _ _ _ _ _ q711 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q708
       have q713 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q4) (Oom.dot (Int.ofNat 1) q700 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q4 _ (@Oom.eq_le q4 _ rfl)) q712
       have q714 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L q4) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q716 := Oom.fuse_pos _ _ _ _ _ _ q715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q713)
       have q717 := Oom.FM.Forward.constImp (Oom.Miss false q290) _ q716
       have q718 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.ofNat 1) q306 Oom.dotZ)))) _ _ (And.left q305) q661 q717
       have q722 := Oom.fuse_right _ _ _ _ _ _ q41 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q723 := Oom.fuse_right _ _ _ _ _ _ q722 q23 (Int.negSucc 27) (Int.ofNat 28) rfl
       have q724 := Oom.fuse_right _ _ _ _ _ _ q723 q257 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q725 := Oom.fuse_right _ _ _ _ _ _ q724 q288 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q726 := Oom.fuse_right _ _ _ _ _ _ q725 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q727 := Oom.fuse_left _ _ _ _ _ _ q726 (Oom.L (Level.cost l)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q728 := Oom.fuse_cancel _ _ _ _ _ _ q727 q286 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q729 := Oom.fuse_both _ _ _ _ _ _ q728 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q730 := Oom.fuse_cancel _ _ _ _ _ _ q58 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q731 := Oom.fuse_cancel _ _ _ _ _ _ q730 q23 (Int.ofNat 28) (Int.negSucc 27) rfl
       have q732 := Oom.fuse_cancel _ _ _ _ _ _ q731 q257 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q733 := Oom.fuse_cancel _ _ _ _ _ _ q732 q288 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q734 := Oom.fuse_cancel _ _ _ _ _ _ q733 q287 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q735 := Oom.fuse_cancel _ _ _ _ _ _ q734 (Oom.L (Level.cost l)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q736 := Oom.fuse_both _ _ _ _ _ _ q735 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q738 := Oom.L (Level.volume l * c.s ^ 32)
       have q740 := fun (q737 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Level.cost l)) (Oom.dot (Int.negSucc 0) q738 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q738 _ _ _ rfl) q737)
       let q742 := Oom.L (c.s ^ 32)
       let q743 := Oom.L (Level.volume l)
       have q747 := fun (q741 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q738 (Oom.dot (Int.negSucc 0) q742 (Oom.dot (Int.negSucc 0) q743 Oom.dotZ))))) (q744 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
         (Oom.dot (Int.negSucc 0) q743 Oom.dotZ))) (q745 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q742 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q738 _ _ _
         (@Oom.Order.step _ _ q743 q742 _ _ rfl) rfl) q741) q744 q745
       have q748 := Oom.fuse_left _ _ _ _ _ _ q726 q743 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q749 := Oom.fuse_left _ _ _ _ _ _ q748 q742 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q750 := Oom.fuse_cancel _ _ _ _ _ _ q749 q738 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q751 := Oom.fuse_both _ _ _ _ _ _ q750 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q752 := Oom.fuse_both _ _ _ _ _ _ q143 q23 (Int.ofNat 28) (Int.negSucc 31) (Int.negSucc 3) rfl
       have q753 := Oom.fuse_left _ _ _ _ _ _ q752 q257 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q754 := Oom.fuse_left _ _ _ _ _ _ q753 q288 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q755 := Oom.fuse_left _ _ _ _ _ _ q754 q287 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q756 := Oom.fuse_left _ _ _ _ _ _ q755 q743 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q757 := Oom.fuse_cancel _ _ _ _ _ _ q756 q742 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q758 := Oom.fuse_both _ _ _ _ _ _ q757 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q759 := Oom.fuse_cancel _ _ _ _ _ _ q730 q23 (Int.negSucc 3) (Int.ofNat 4) rfl
       have q760 := Oom.fuse_cancel _ _ _ _ _ _ q759 q257 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q761 := Oom.fuse_cancel _ _ _ _ _ _ q760 q288 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q762 := Oom.fuse_cancel _ _ _ _ _ _ q761 q287 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q763 := Oom.fuse_cancel _ _ _ _ _ _ q762 q743 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q764 := Oom.fuse_both _ _ _ _ _ _ q763 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q766 := Oom.L (l.G * Level.B l)
       have q767 := Oom.eq_le _ (Level.volume l) (@Eq.refl ℕ (l.G * Level.B l))
       have q769 := fun (q765 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q743 (Oom.dot (Int.negSucc 0) q766 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q767 (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q766 q743 _ _ rfl) q765)
       have q770 := Oom.fuse_right _ _ _ _ _ _ q722 q23 (Int.ofNat 4) (Int.negSucc 3) rfl
       have q771 := Oom.fuse_right _ _ _ _ _ _ q770 q257 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q772 := Oom.fuse_right _ _ _ _ _ _ q771 q288 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q773 := Oom.fuse_right _ _ _ _ _ _ q772 q287 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q774 := Oom.fuse_left _ _ _ _ _ _ q773 q766 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q775 := Oom.fuse_cancel _ _ _ _ _ _ q774 q743 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q776 := Oom.fuse_both _ _ _ _ _ _ q775 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q778 := Oom.L (Level.B l)
       have q782 := fun (q777 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q766 (Oom.dot (Int.negSucc 0) q778 (Oom.dot (Int.negSucc 0) (Oom.L l.G) Oom.dotZ))))) (q779 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L l.G) Oom.dotZ))) (q780 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q778 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q766 _ _ _ (@Oom.Order.step _ _ _ q778 _ _ rfl) rfl) q777) q779 q780
       have q783 := Oom.fuse_left _ _ _ _ _ _ q770 (Oom.L l.G) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q784 := Oom.fuse_right _ _ _ _ _ _ q783 q257 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q785 := Oom.fuse_right _ _ _ _ _ _ q784 q288 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q786 := Oom.fuse_right _ _ _ _ _ _ q785 q287 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q787 := Oom.fuse_left _ _ _ _ _ _ q786 q778 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q788 := Oom.fuse_cancel _ _ _ _ _ _ q787 q766 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q789 := Oom.fuse_both _ _ _ _ _ _ q788 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q790 := Oom.fuse_cancel _ _ _ _ _ _ q143 q23 (Int.negSucc 3) (Int.ofNat 4) rfl
       have q791 := Oom.fuse_left _ _ _ _ _ _ q790 (Oom.L l.G) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q792 := Oom.fuse_cancel _ _ _ _ _ _ q791 q257 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q793 := Oom.fuse_cancel _ _ _ _ _ _ q792 q288 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q794 := Oom.fuse_cancel _ _ _ _ _ _ q793 q287 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q795 := Oom.fuse_cancel _ _ _ _ _ _ q794 q778 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q796 := Oom.fuse_both _ _ _ _ _ _ q795 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q798 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Level.G_pow c l))
       have q800 := fun (q797 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L l.G) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ l.GBits)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q798 (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ _ _ _ _ rfl) q797)
       have q801 := Oom.fuse_left _ _ _ _ _ _ q722 (Oom.L (2 ^ l.GBits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q802 := Oom.fuse_cancel _ _ _ _ _ _ q801 (Oom.L l.G) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q803 := Oom.fuse_both _ _ _ _ _ _ q802 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q804 := Oom.fuse_cancel _ _ _ _ _ _ q730 (Oom.L (2 ^ l.GBits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q805 := Oom.fuse_both _ _ _ _ _ _ q804 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q806 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ l.GBits :))
       have q807 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ l.GBits)) q11) :) q806
       have q808 := Oom.fuse_pos _ _ _ _ _ _ q805 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q807
       have q809 := Oom.fuse_neg _ _ _ _ _ _ q803 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q808
       have q810 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q800 q809)
       have q811 := Oom.fuse_cancel _ _ _ _ _ _ q730 (Oom.L l.G) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q812 := Oom.fuse_both _ _ _ _ _ _ q811 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q813 := Oom.fuse_pos _ _ _ _ _ _ q812 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q810
       let q815 := Oom.L (l.t * c.P)
       have q817 := fun (q814 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q778 (Oom.dot (Int.negSucc 0) q815 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ (Level.B l) (@Eq.refl ℕ (l.t * c.P)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q815 q778 _ _ rfl) q814)
       have q818 := Oom.fuse_right _ _ _ _ _ _ q41 q23 (Int.ofNat 4) (Int.negSucc 3) rfl
       have q819 := Oom.fuse_right _ _ _ _ _ _ q818 q257 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q820 := Oom.fuse_right _ _ _ _ _ _ q819 q288 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q821 := Oom.fuse_right _ _ _ _ _ _ q820 q287 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q822 := Oom.fuse_left _ _ _ _ _ _ q821 q815 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q823 := Oom.fuse_cancel _ _ _ _ _ _ q822 q778 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q824 := Oom.fuse_both _ _ _ _ _ _ q823 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q825 := Oom.fuse_cancel _ _ _ _ _ _ q58 q23 (Int.negSucc 3) (Int.ofNat 4) rfl
       have q826 := Oom.fuse_cancel _ _ _ _ _ _ q825 q257 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q827 := Oom.fuse_cancel _ _ _ _ _ _ q826 q288 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q828 := Oom.fuse_cancel _ _ _ _ _ _ q827 q287 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q829 := Oom.fuse_cancel _ _ _ _ _ _ q828 q815 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q830 := Oom.fuse_both _ _ _ _ _ _ q829 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q835 := fun (q831 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q815 (Oom.dot (Int.negSucc 0) q322 (Oom.dot (Int.negSucc 0) q257 Oom.dotZ))))) (q832 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
         (Oom.dot (Int.negSucc 0) q257 Oom.dotZ))) (q833 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q322 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q815 _ _ _
         (@Oom.Order.step _ _ q257 q322 _ _ rfl) rfl) q831) q832 q833
       have q836 := Oom.fuse_cancel _ _ _ _ _ _ q818 q257 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q837 := Oom.fuse_right _ _ _ _ _ _ q836 q288 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q838 := Oom.fuse_right _ _ _ _ _ _ q837 q287 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q839 := Oom.fuse_left _ _ _ _ _ _ q838 q322 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q840 := Oom.fuse_cancel _ _ _ _ _ _ q839 q815 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q841 := Oom.fuse_both _ _ _ _ _ _ q840 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q842 := Oom.fuse_cancel _ _ _ _ _ _ q825 q288 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q843 := Oom.fuse_cancel _ _ _ _ _ _ q842 q287 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q844 := Oom.fuse_cancel _ _ _ _ _ _ q843 q322 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q845 := Oom.fuse_both _ _ _ _ _ _ q844 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q848 := fun (q846 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q322 q352))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Scale.P_eq c))) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q341 q322 _ q352 rfl) q846)
       have q849 := Oom.fuse_right _ _ _ _ _ _ q818 q288 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q850 := Oom.fuse_right _ _ _ _ _ _ q849 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q851 := Oom.fuse_left _ _ _ _ _ _ q850 q341 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q852 := Oom.fuse_cancel _ _ _ _ _ _ q851 q322 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q853 := Oom.fuse_both _ _ _ _ _ _ q852 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q856 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q349 Oom.dotZ)
       have q857 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
       have q858 := Oom.binary_eq _ _ (@Level.d_pow c l) (Binary.pow l.dBits q857)
       have q859 := Binary.mul (Binary.pow c.h q857) (Oom.binary_eq _ _ (Oom.eq_bwd _ _ d) q858)
       have q860 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q857)
       have q862 := fun (q854 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q341 (Oom.dot (Int.ofNat 1) q349 q372)))) (q855 : Oom.Miss false q856) => Oom.Laws.L_div_exact _ _ _ rfl q859 (Binary.pow 4 q860)
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q341 _ _ _ (@Oom.Order.step _ _ q350 q349 _ q372 rfl) rfl) q854) q855
       have q863 := Oom.fuse_left _ _ _ _ _ _ q850 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q864 := Oom.fuse_left _ _ _ _ _ _ q863 q349 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q865 := Oom.fuse_cancel _ _ _ _ _ _ q864 q341 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q866 := Oom.fuse_both _ _ _ _ _ _ q865 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q867 := Oom.fuse_left _ _ _ _ _ _ q825 q288 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q868 := Oom.fuse_left _ _ _ _ _ _ q867 q287 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q869 := Oom.fuse_left _ _ _ _ _ _ q868 q350 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q870 := Oom.fuse_cancel _ _ _ _ _ _ q869 q349 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q871 := Oom.fuse_both _ _ _ _ _ _ q870 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q872 := Oom.fuse_cancel _ _ _ _ _ _ q58 q288 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q873 := Oom.fuse_cancel _ _ _ _ _ _ q872 q287 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q874 := Oom.fuse_cancel _ _ _ _ _ _ q873 q350 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q875 := Oom.fuse_both _ _ _ _ _ _ q874 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       let q877 := Oom.dot (Int.negSucc 0) q370 Oom.dotZ
       have q881 := fun (q876 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q350 (Oom.dot (Int.negSucc 0) q369 q877)))) (q878 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q877)) (q879 : Oom.Miss false
         (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q369 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q350 _ _ _ (@Oom.Order.step _ _ q370 q369 _ q877 rfl) rfl) q876) q878 q879
       have q882 := Oom.fuse_right _ _ _ _ _ _ q41 q288 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q883 := Oom.fuse_left _ _ _ _ _ _ q882 q370 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q884 := Oom.fuse_right _ _ _ _ _ _ q883 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q885 := Oom.fuse_left _ _ _ _ _ _ q884 q369 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q886 := Oom.fuse_cancel _ _ _ _ _ _ q885 q350 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q887 := Oom.fuse_both _ _ _ _ _ _ q886 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q888 := Oom.fuse_left _ _ _ _ _ _ q58 q288 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q889 := Oom.fuse_left _ _ _ _ _ _ q888 q370 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q890 := Oom.fuse_cancel _ _ _ _ _ _ q889 q287 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q891 := Oom.fuse_cancel _ _ _ _ _ _ q890 q369 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q892 := Oom.fuse_both _ _ _ _ _ _ q891 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q893 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.h :))
       have q896 := fun (q894 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.h) (Oom.dot (Int.negSucc 0) q288 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ d) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q288 _ _ _ rfl) q894)
       have q897 := Oom.fuse_cancel _ _ _ _ _ _ q872 (Oom.V c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q898 := Oom.fuse_both _ _ _ _ _ _ q897 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q899 := Oom.fuse_pos _ _ _ _ _ _ q898 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q896)
       have q900 := Oom.fuse_left _ _ _ _ _ _ q882 (Oom.V c.h) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q901 := Oom.fuse_cancel _ _ _ _ _ _ q900 q370 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q902 := Oom.fuse_both _ _ _ _ _ _ q901 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q903 := Oom.fuse_neg _ _ _ _ _ _ q902 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q899
       have q904 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q370 (Oom.dot (Int.negSucc 0) (Oom.V c.h) Oom.dotZ)))) _ q893 q903
       have q905 := Oom.fuse_cancel _ _ _ _ _ _ q872 q370 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q907 := Oom.fuse_pos _ _ _ _ _ _ q906 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q904)
       have q910 := fun (q908 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q369 (Oom.dot (Int.negSucc 0) q287 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ d) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q287 q369 _ _ rfl) q908)
       have q911 := Oom.fuse_pos _ _ _ _ _ _ q892 rfl rfl rfl true _ q907 (Oom.FM.Forward.toHolds _ _ q910)
       have q912 := Oom.fuse_neg _ _ _ _ _ _ q887 rfl rfl rfl false false q911
       have q913 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q914 := Oom.fuse_cancel _ _ _ _ _ _ q913 q23 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q915 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q916 := Oom.fuse_both _ _ _ _ _ _ q914 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q915
       have q917 := Oom.fuse_pos _ _ _ _ _ _ q916 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q422
       have q918 := Oom.fuse_right _ _ _ _ _ _ q417 q23 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
       have q919 := Oom.fuse_cancel _ _ _ _ _ _ q918 (Oom.V c.dp) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q920 := Oom.fuse_both _ _ _ _ _ _ q919 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q921 := Oom.fuse_pos _ _ _ _ _ _ q920 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q917 q441
       have q922 := Oom.fuse_right _ _ _ _ _ _ q412 (Oom.V c.dp) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
       have q923 := Oom.fuse_cancel _ _ _ _ _ _ q922 q408 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q924 := Oom.fuse_both _ _ _ _ _ _ q923 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q925 := Oom.fuse_pos _ _ _ _ _ _ q924 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q921 q479
       have q926 := Oom.fuse_right _ _ _ _ _ _ q58 q408 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
       have q927 := Oom.fuse_cancel _ _ _ _ _ _ q926 q288 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q928 := Oom.fuse_both _ _ _ _ _ _ q927 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q929 := Oom.fuse_pos _ _ _ _ _ _ q928 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q925 q494
       have q930 := Oom.fuse_right _ _ _ _ _ _ q58 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q931 := Oom.fuse_cancel _ _ _ _ _ _ q930 q370 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q932 := Oom.fuse_both _ _ _ _ _ _ q931 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q933 := Oom.fuse_pos _ _ _ _ _ _ q932 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q929 (Oom.FM.Forward.toHolds _ _ q904)
       let q934 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q350 (Oom.dot (Int.negSucc 0) q287 (Oom.dot (Int.negSucc 0) q288 Oom.dotZ)))
       have q935 := Oom.FM.Forward.constImp (Oom.Miss false q934) _ q933
       have q936 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q937 := Oom.fuse_cancel _ _ _ _ _ _ q936 q23 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q938 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q939 := Oom.fuse_both _ _ _ _ _ _ q937 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q938
       have q940 := Oom.fuse_pos _ _ _ _ _ _ q939 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q422
       have q941 := Oom.fuse_cancel _ _ _ _ _ _ q403 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q942 := Oom.fuse_both _ _ _ _ _ _ q941 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q943 := Oom.fuse_pos _ _ _ _ _ _ q942 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q940 q503
       have q944 := Oom.fuse_right _ _ _ _ _ _ q58 q287 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q945 := Oom.fuse_cancel _ _ _ _ _ _ q944 q369 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q946 := Oom.fuse_both _ _ _ _ _ _ q945 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q947 := Oom.fuse_pos _ _ _ _ _ _ q946 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q943 (Oom.FM.Forward.toHolds _ _ q910)
       have q948 := Oom.FM.Forward.constImp (Oom.Miss false q934) _ q947
       have q949 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q881 q912 q935 q948)
       have q950 := Oom.fuse_pos _ _ _ _ _ _ q875 rfl rfl rfl true _ Oom.miss_zero q949
       have q951 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
       have q952 := Oom.fuse_right _ _ _ _ _ _ q512 q23 (Int.ofNat 4) (Int.negSucc 0) rfl
       have q953 := Oom.fuse_left _ _ _ _ _ _ q952 q154 (Int.ofNat 4) (Int.ofNat 1) rfl
       have q954 := Oom.fuse_cancel _ _ _ _ _ _ q953 q349 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q955 := Oom.fuse_both _ _ _ _ _ _ q954 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q956 := Oom.fuse_neg _ _ _ _ _ _ q955 rfl rfl rfl false false q576
       have q957 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q958 := Oom.fuse_cancel _ _ _ _ _ _ q957 q23 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q959 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q960 := Oom.fuse_both _ _ _ _ _ _ q958 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q959
       have q961 := Oom.fuse_pos _ _ _ _ _ _ q960 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q422
       have q962 := Oom.fuse_cancel _ _ _ _ _ _ q818 q349 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q963 := Oom.fuse_both _ _ _ _ _ _ q962 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q964 := Oom.fuse_neg _ _ _ _ _ _ q963 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q961
       have q965 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q349 (Oom.dot (Int.ofNat 4) q154 Oom.dotZ)))) (Oom.Miss false q856) _ q951 q956 q964
       have q966 := Oom.fuse_pos _ _ _ _ _ _ q871 rfl rfl rfl true _ q950 (Oom.FM.Forward.toHolds _ _ q965)
       have q967 := Oom.fuse_neg _ _ _ _ _ _ q866 rfl rfl rfl false false q966
       have q968 := Oom.fuse_right _ _ _ _ _ _ q58 q23 (Int.negSucc 3) (Int.negSucc 3) rfl
       have q969 := Oom.fuse_cancel _ _ _ _ _ _ q968 q349 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q970 := Oom.fuse_both _ _ _ _ _ _ q969 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q971 := Oom.fuse_pos _ _ _ _ _ _ q960 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q422
       have q972 := Oom.fuse_pos _ _ _ _ _ _ q970 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q971 (Oom.FM.Forward.toHolds _ _ q518)
       have q973 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q341 (Oom.dot (Int.negSucc 0) q287 (Oom.dot (Int.negSucc 0) q288 (Oom.dot (Int.ofNat 4) q23 Oom.dotZ)))))) _ q972
       have q974 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q862 q967 q973)
       have q975 := Oom.fuse_cancel _ _ _ _ _ _ q843 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q976 := Oom.fuse_both _ _ _ _ _ _ q975 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q977 := Oom.fuse_pos _ _ _ _ _ _ q976 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q974
       have q978 := Oom.fuse_neg _ _ _ _ _ _ q853 rfl rfl rfl false false q977
       have q979 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q848 q978)
       have q980 := Oom.fuse_pos _ _ _ _ _ _ q845 rfl rfl rfl true _ Oom.miss_zero q979
       have q981 := Oom.fuse_neg _ _ _ _ _ _ q841 rfl rfl rfl false false q980
       have q982 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q273 q284)
       have q983 := Oom.fuse_right _ _ _ _ _ _ q58 q242 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q984 := Oom.fuse_cancel _ _ _ _ _ _ q983 q257 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q985 := Oom.fuse_both _ _ _ _ _ _ q984 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q986 := Oom.fuse_cancel _ _ _ _ _ _ q58 q242 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q987 := Oom.fuse_both _ _ _ _ _ _ q986 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q988 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor l.tBits)
       have q989 := Oom.fuse_pos _ _ _ _ _ _ q987 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q988
       have q990 := Oom.fuse_pos _ _ _ _ _ _ q985 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q989 q982
       let q991 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q815 (Oom.dot (Int.negSucc 0) q287 (Oom.dot (Int.negSucc 0) q288 (Oom.dot (Int.negSucc 0) q257 (Oom.dot (Int.ofNat 4) q23 Oom.dotZ)))))
       have q992 := Oom.FM.Forward.constImp (Oom.Miss false q991) _ q990
       have q993 := Oom.fuse_right _ _ _ _ _ _ q58 q23 (Int.ofNat 4) (Int.ofNat 4) rfl
       have q994 := Oom.fuse_right _ _ _ _ _ _ q993 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q995 := Oom.fuse_right _ _ _ _ _ _ q994 q287 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q996 := Oom.fuse_cancel _ _ _ _ _ _ q995 q322 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q997 := Oom.fuse_both _ _ _ _ _ _ q996 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q998 := Oom.fuse_pos _ _ _ _ _ _ q536 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q422
       have q999 := Oom.fuse_pos _ _ _ _ _ _ q540 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q998 q441
       have q1000 := Oom.fuse_pos _ _ _ _ _ _ q532 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q999 q479
       have q1001 := Oom.fuse_pos _ _ _ _ _ _ q528 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1000 q494
       have q1002 := Oom.fuse_pos _ _ _ _ _ _ q524 rfl rfl rfl false _ q1001 q503
       have q1003 := Oom.fuse_pos _ _ _ _ _ _ q997 rfl rfl rfl false _ q1002 q979
       have q1004 := Oom.FM.Forward.constImp (Oom.Miss false q991) _ q1003
       have q1005 := Oom.FM.Forward.lift3 _ _ _ _ q835 q981 q992 q1004
       have q1006 := Oom.fuse_pos _ _ _ _ _ _ q830 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1005)
       have q1007 := Oom.fuse_neg _ _ _ _ _ _ q824 rfl rfl rfl false false q1006
       have q1008 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q817 q1007)
       have q1009 := Oom.fuse_pos _ _ _ _ _ _ q796 rfl rfl rfl true _ q813 q1008
       have q1010 := Oom.fuse_neg _ _ _ _ _ _ q789 rfl rfl rfl false false q1009
       have q1011 := Oom.fuse_right _ _ _ _ _ _ q58 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q1011 (Oom.L l.G) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1013 := Oom.fuse_both _ _ _ _ _ _ q1012 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q1014 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q1015 := Oom.fuse_pos _ _ _ _ _ _ q1014 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor _))
       have q1016 := Oom.fuse_pos _ _ _ _ _ _ q1013 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1015 q810
       let q1017 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q766 (Oom.dot (Int.negSucc 0) q287 (Oom.dot (Int.negSucc 0) q288 (Oom.dot (Int.negSucc 0) q257 (Oom.dot (Int.ofNat 4) q23 q11)))))
       have q1018 := Oom.FM.Forward.constImp (Oom.Miss false q1017) _ q1016
       have q1019 := Oom.fuse_right _ _ _ _ _ _ q993 q257 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1020 := Oom.fuse_right _ _ _ _ _ _ q1019 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1021 := Oom.fuse_right _ _ _ _ _ _ q1020 q287 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1022 := Oom.fuse_cancel _ _ _ _ _ _ q1021 q778 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1023 := Oom.fuse_both _ _ _ _ _ _ q1022 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q1024 := Oom.fuse_left _ _ _ _ _ _ q521 q257 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1025 := Oom.fuse_left _ _ _ _ _ _ q1024 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1026 := Oom.fuse_cancel _ _ _ _ _ _ q1025 q287 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1027 := Oom.fuse_both _ _ _ _ _ _ q1026 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1028 := Oom.fuse_right _ _ _ _ _ _ q525 q242 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1029 := Oom.fuse_left _ _ _ _ _ _ q1028 q408 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
       have q1030 := Oom.fuse_cancel _ _ _ _ _ _ q1029 q257 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1031 := Oom.fuse_both _ _ _ _ _ _ q1030 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1032 := Oom.fuse_left _ _ _ _ _ _ q529 q242 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1033 := Oom.fuse_right _ _ _ _ _ _ q1032 (Oom.V c.dp) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
       have q1034 := Oom.fuse_cancel _ _ _ _ _ _ q1033 q408 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1035 := Oom.fuse_both _ _ _ _ _ _ q1034 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1036 := Oom.fuse_left _ _ _ _ _ _ q58 q23 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999996) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999996) rfl
       have q1037 := Oom.fuse_cancel _ _ _ _ _ _ q1036 q242 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1038 := Oom.fuse_both _ _ _ _ _ _ q1037 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1039 := Oom.fuse_pos _ _ _ _ _ _ q1038 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q998 q988
       have q1040 := Oom.fuse_left _ _ _ _ _ _ q538 q242 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1041 := Oom.fuse_cancel _ _ _ _ _ _ q1040 (Oom.V c.dp) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1042 := Oom.fuse_both _ _ _ _ _ _ q1041 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1043 := Oom.fuse_pos _ _ _ _ _ _ q1042 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1039 q441
       have q1044 := Oom.fuse_pos _ _ _ _ _ _ q1035 rfl rfl rfl false _ q1043 q479
       have q1045 := Oom.fuse_pos _ _ _ _ _ _ q1031 rfl rfl rfl false _ q1044 q982
       have q1046 := Oom.fuse_left _ _ _ _ _ _ q526 q257 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1047 := Oom.fuse_cancel _ _ _ _ _ _ q1046 q288 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1048 := Oom.fuse_both _ _ _ _ _ _ q1047 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1049 := Oom.fuse_pos _ _ _ _ _ _ q1048 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1045 q494
       have q1050 := Oom.fuse_pos _ _ _ _ _ _ q1027 rfl rfl rfl false _ q1049 q503
       have q1051 := Oom.fuse_pos _ _ _ _ _ _ q1023 rfl rfl rfl false _ q1050 q1008
       have q1052 := Oom.FM.Forward.constImp (Oom.Miss false q1017) _ q1051
       have q1053 := Oom.FM.Forward.lift3 _ _ _ _ q782 q1010 q1018 q1052
       have q1054 := Oom.fuse_cancel _ _ _ _ _ _ q762 q766 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1055 := Oom.fuse_both _ _ _ _ _ _ q1054 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1056 := Oom.fuse_pos _ _ _ _ _ _ q1055 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1053)
       have q1057 := Oom.fuse_neg _ _ _ _ _ _ q776 rfl rfl rfl false false q1056
       have q1058 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q769 q1057)
       have q1059 := Oom.fuse_pos _ _ _ _ _ _ q764 rfl rfl rfl true _ Oom.miss_zero q1058
       have q1060 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 32 :)) _ (@Eq.refl ℕ 32) (@Eq.refl Bool true)
       have q1061 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 32)
       have q1062 := Oom.fuse_right _ _ _ _ _ _ q1061 q23 (Int.negSucc 31) (Int.ofNat 1) rfl
       have q1063 := Oom.fuse_left _ _ _ _ _ _ q1062 q154 (Int.negSucc 31) (Int.negSucc 0) rfl
       have q1064 := Oom.fuse_cancel _ _ _ _ _ _ q1063 q742 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1065 := Oom.fuse_both _ _ _ _ _ _ q1064 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1066 := Oom.fuse_neg _ _ _ _ _ _ q1065 rfl rfl rfl false false q176
       have q1067 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q742 (Oom.dot (Int.negSucc 31) q154 Oom.dotZ)))) _ q1060 q1066
       have q1068 := Oom.fuse_pos _ _ _ _ _ _ q758 rfl rfl rfl true _ q1059 (Oom.FM.Forward.toHolds _ _ q1067)
       have q1069 := Oom.fuse_neg _ _ _ _ _ _ q751 rfl rfl rfl false false q1068
       have q1070 := Oom.fuse_right _ _ _ _ _ _ q1011 q23 (Int.ofNat 4) (Int.ofNat 4) rfl
       have q1071 := Oom.fuse_right _ _ _ _ _ _ q1070 q257 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1072 := Oom.fuse_right _ _ _ _ _ _ q1071 q288 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1073 := Oom.fuse_right _ _ _ _ _ _ q1072 q287 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1074 := Oom.fuse_cancel _ _ _ _ _ _ q1073 q743 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1075 := Oom.fuse_both _ _ _ _ _ _ q1074 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q1076 := Oom.fuse_both _ _ _ _ _ _ q248 q23 (Int.ofNat 4) (Int.negSucc 0) (Int.ofNat 3) rfl
       have q1077 := Oom.fuse_left _ _ _ _ _ _ q1076 q257 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1078 := Oom.fuse_left _ _ _ _ _ _ q1077 q288 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1079 := Oom.fuse_cancel _ _ _ _ _ _ q1078 q287 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1080 := Oom.fuse_both _ _ _ _ _ _ q1079 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q1081 := Oom.fuse_left _ _ _ _ _ _ q248 q23 (Int.ofNat 3) (Int.ofNat 3) rfl
       have q1082 := Oom.fuse_right _ _ _ _ _ _ q1081 q408 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
       have q1083 := Oom.fuse_left _ _ _ _ _ _ q1082 q257 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q1083 q288 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q1086 := Oom.fuse_right _ _ _ _ _ _ q1081 q242 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1087 := Oom.fuse_left _ _ _ _ _ _ q1086 q408 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
       have q1088 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q257 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1089 := Oom.fuse_both _ _ _ _ _ _ q1088 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1090 := Oom.fuse_left _ _ _ _ _ _ q412 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1091 := Oom.fuse_left _ _ _ _ _ _ q1090 q23 (Int.ofNat 3) (Int.ofNat 3) rfl
       have q1092 := Oom.fuse_left _ _ _ _ _ _ q1091 q242 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1093 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999)
       have q1094 := Oom.fuse_right _ _ _ _ _ _ q1092 (Oom.V c.dp) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) q1093
       have q1095 := Oom.fuse_cancel _ _ _ _ _ _ q1094 q408 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
       have q1096 := Oom.fuse_both _ _ _ _ _ _ q1095 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q1097 := Oom.fuse_left _ _ _ _ _ _ q417 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1098 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999996)
       have q1099 := Oom.fuse_both _ _ _ _ _ _ q1097 q23 (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999996) q1098
       have q1100 := Oom.fuse_left _ _ _ _ _ _ q1099 q242 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1101 := Oom.fuse_cancel _ _ _ _ _ _ q1100 (Oom.V c.dp) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1102 := Oom.fuse_both _ _ _ _ _ _ q1101 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q1103 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999999999999999999999999999999999999999997) (Int.ofNat 1)
       have q1104 := Oom.fuse_left _ _ _ _ _ _ q1103 q7 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1105 := Oom.fuse_cancel _ _ _ _ _ _ q1104 q23 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999996) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1106 := Oom.fuse_both _ _ _ _ _ _ q1105 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999997000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q535
       have q1107 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999999999999999999999999999999999999999997000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q1108 := Oom.fuse_cancel _ _ _ _ _ _ q1107 q7 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1109 := Oom.fuse_both _ _ _ _ _ _ q1108 Oom.dotU (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999997000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
         (Int.ofNat 0) (Int.negSucc 0) q535
       have q1110 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor l.GBits)
       have q1111 := Oom.fuse_pos _ _ _ _ _ _ q1109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1110
       have q1112 := Oom.fuse_pos _ _ _ _ _ _ q1106 rfl rfl rfl false _ q1111 q422
       have q1113 := Oom.fuse_left _ _ _ _ _ _ q248 q23 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999996) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999996) rfl
       have q1114 := Oom.fuse_cancel _ _ _ _ _ _ q1113 q242 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1115 := Oom.fuse_both _ _ _ _ _ _ q1114 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1116 := Oom.fuse_pos _ _ _ _ _ _ q1115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1112 q988
       have q1117 := Oom.fuse_pos _ _ _ _ _ _ q1102 rfl rfl rfl false _ q1116 q441
       have q1118 := Oom.fuse_pos _ _ _ _ _ _ q1096 rfl rfl rfl false _ q1117 q479
       have q1119 := Oom.fuse_pos _ _ _ _ _ _ q1089 rfl rfl rfl false _ q1118 q982
       have q1120 := Oom.fuse_pos _ _ _ _ _ _ q1085 rfl rfl rfl false _ q1119 q494
       have q1121 := Oom.fuse_pos _ _ _ _ _ _ q1080 rfl rfl rfl false _ q1120 q503
       have q1122 := Oom.fuse_pos _ _ _ _ _ _ q1075 rfl rfl rfl false _ q1121 q1058
       let q1123 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q738 (Oom.dot (Int.negSucc 0) q287 (Oom.dot (Int.negSucc 0) q288 (Oom.dot (Int.negSucc 0) q257 (Oom.dot (Int.negSucc 27) q23 q11)))))
       have q1124 := Oom.FM.Forward.constImp (Oom.Miss false q1123) _ q1122
       have q1125 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 32) (Int.ofNat 32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q1126 := Oom.fuse_cancel _ _ _ _ _ _ q1125 q23 (Int.negSucc 31) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1127 := @Eq.refl ℤ (Int.negSucc 32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q1128 := Oom.fuse_both _ _ _ _ _ _ q1126 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q1127
       have q1129 := Oom.fuse_pos _ _ _ _ _ _ q1128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q422
       have q1130 := Oom.fuse_right _ _ _ _ _ _ q58 q23 (Int.negSucc 31) (Int.negSucc 31) rfl
       have q1131 := Oom.fuse_cancel _ _ _ _ _ _ q1130 q742 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1132 := Oom.fuse_both _ _ _ _ _ _ q1131 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q1133 := Oom.fuse_pos _ _ _ _ _ _ q1132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1129 (Oom.FM.Forward.toHolds _ _ q1067)
       have q1134 := Oom.FM.Forward.constImp (Oom.Miss false q1123) _ q1133
       have q1135 := Oom.FM.Forward.lift3 _ _ _ _ q747 q1069 q1124 q1134
       have q1136 := Oom.fuse_cancel _ _ _ _ _ _ q734 q738 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1137 := Oom.fuse_both _ _ _ _ _ _ q1136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1138 := Oom.fuse_pos _ _ _ _ _ _ q1137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1135)
       have q1139 := Oom.fuse_left _ _ _ _ _ _ q726 q738 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1140 := Oom.fuse_cancel _ _ _ _ _ _ q1139 (Oom.L (Level.cost l)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1141 := Oom.fuse_both _ _ _ _ _ _ q1140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1142 := Oom.fuse_neg _ _ _ _ _ _ q1141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1138
       have q1143 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q740 q1142)
       have q1144 := Oom.fuse_pos _ _ _ _ _ _ q736 rfl rfl rfl true _ Oom.miss_zero q1143
       have q1145 := Oom.fuse_neg _ _ _ _ _ _ q729 rfl rfl rfl true true q1144
       let q1151 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.negSucc 0) q211 Oom.dotZ))
       have q1157 := Oom.fuse_right _ _ _ _ _ _ q30 q211 (Int.negSucc 0) (Int.negSucc 139) rfl
       have q1158 := Oom.fuse_cancel _ _ _ _ _ _ q1157 q23 (Int.negSucc 139) (Int.ofNat 1) rfl
       have q1159 := Oom.fuse_both _ _ _ _ _ _ q1158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1162 := fun (q1150 : Oom.Miss false q1151 → False) (q1152 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 139) q23 q8)) → False) (q1153 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
         (Int.negSucc 139) q211 q8))) => have q1155 := (fun (q1154 : Oom.Miss false q1151) => q1150 q1154 :); have q1161 := (fun (q1156 : Oom.Holds false q1151) => have q1160 := (Oom.fuse_pos _ _ _ _ _ _ q1159 (@Eq.refl Bool true)
         (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1153 q1156 :); (q1152 q1160 :) :); (Oom.pivot _ _ q1155 q1161 :)
       have q1165 := fun (q1163 : Oom.Miss false q1151) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.S_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q211 q23 _ _ rfl) q1163)
       have q1167 := fun (q1 : Nat.lt (Level.cost l) q5) => have q721 := (fun (q719 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q286 (Oom.dot (Int.negSucc 0) (Oom.L (Level.cost l)) Oom.dotZ)))) => And.left
         (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q286 _ _ rfl) q719) :); have q1146 := (Oom.combine _ _ _ q304 q718 (Oom.FM.Forward.lift1 _ _ q721 q1145) :); have q1147 := (Oom.combine _ _ _ q269
         (Oom.FM.Forward.lift1 _ _ q273 q284) q1146 :); have q1148 := (Oom.combine _ _ _ q255 (Oom.Laws.V_floor l.tBits) q1147 :); have q1149 := (Oom.combine _ _ _ q240 q1148 (Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.S_eq c))) :);
         have q1166 := (Oom.combine _ _ _ q224 q1149 (Oom.combine _ _ _ q1162 q1165 q208) :); (Oom.combine _ _ _ q21 q209 q1166 :)
       exact Nat.le_of_not_gt q1167)
  }
  refine ⟨r, fun x => ?_⟩
  dsimp [Rep.eval, Rep.term, r, one, Rep.block, weight, Command.frame]
  rw [Fintype.sum_unique, one_mul]
  apply Fintype.prod_equiv e
  intro b
  refine Eq.trans ?_ (hw _).symm
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro cs _
  rw [hs, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [prod_resize _ _ (fun i h => (h (i.isLt.trans_le mc)).elim)]
  rfl

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
