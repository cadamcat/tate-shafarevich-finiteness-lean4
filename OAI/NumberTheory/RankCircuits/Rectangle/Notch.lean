-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Boot
public import OAI.NumberTheory.RankCircuits.Rectangle.SlotOrder
public import OAI.NumberTheory.RankCircuits.Rectangle.Guards

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Stamp

/-- Truncate to (at least one) orders. -/
def notch (s : Stamp) (n i : ℕ) : Stamp :=
  { s with
    t := min s.t (((max i 1 : ℕ) : ℝ) / (max n 1 : ℕ))
    t_pos := lt_min s.t_pos (by positivity) }

end Stamp

namespace Params
variable (z : Params)

/-- Truncate to i orders (minimum one). -/
def notch (s : Slot) (i : ℕˢ) : Slot :=
  Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × Stamp) × ℕ) × ℕ) (fun ρ => Stamp) (fun ρ => Stamp.notch (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Stamp) × ℕ)
    (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Stamp) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Stamp) (fixed Stamp) Transfer.Prog.empty s) (delta% z.toSettings.9)) i) (fixed Stamp) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 z.n q2) => have q14 := (fun (q4 : ShelfModel.Sample → Stamp) (q5 : Rep q1 s q4) => have q8 := (Transfer.Prog.models_push _
         (fun ρ => Stamp) (fixed Stamp) _ s _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q2 q8 q3 :); have q12 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 i q6) =>
         have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q6 q9 q7 :); have q11 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => Stamp.notch ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed Stamp) _ q10
         (@Transfer.tr_std q1 Type Stamp) :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q14 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
       exact Transfer.doneClose _ _ q18))

variable (s : Slot) (i : ℕˢ)

@[simp] theorem notch_I : (z.notch s i).I = s.I := by (suffices q0 : ∀ (s : Stamp) (capture i : ℕ), (Stamp.notch s capture i).toBand = s.toBand from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          have q25 := fun (q8 : ShelfModel.Stage) => have q23 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q8 z.n q9) => have q21 := (fun (q11 : ShelfModel.Sample → Stamp)
                                                            (q12 : Rep q8 s q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q11 (@Transfer.Prog.models_empty q8) q12 :);
                                                            have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q9 q15 q10 :); have q19 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q8 i q13) =>
                                                            have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q13 q16 q14 :); have q18 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => Stamp.notch ρ.1.1.2 ρ.1.2 ρ.2) _
                                                            (fixed Stamp) _ q17 (@Transfer.tr_std q8 Type Stamp) :); (Transfer.doneBase q8 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℕ) q19 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stamp) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℕ) q23 :)
                                                          have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                                            (fixed Stamp) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q29 :); have q37 := (fun
                                                            (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q35 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 i q6) => have q26 := (Transfer.Prog.rep_read _ _ _ _ _
                                                            (Transfer.doneClose _ _ q25) _ (@Transfer.Prog.models_push q1 _ _ _ _ i _ q6 (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                                            (@Transfer.Prog.models_empty q1) q3) q5) q7) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (notch z s i) _ (fun i => Stamp.notch (q2 i) (q4 i)
                                                            (q6 i)) (@Transfer.Prog.models_empty q1) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (notch z s i)) _ q27 :); have q31 := (Transfer.tr_eq _ _ (Slot.I
                                                            (notch z s i)) (Slot.I s) _ _ q28 q30 :); have q33 := (fun (q32 : ShelfModel.Sample) => q0 (q2 q32) (q4 q32) (q6 q32) :); (Transfer.doneBase q1 _
                                                            (Transfer.finish _ _ q31 q33) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                            (@Transfer.tr_std q1 Type ℕ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q39 :)
                                                          exact Transfer.doneClose _ _ q41); clear s i notch_I; intro s capture i); rfl

theorem notch_le : z.notch s i ≤ s := by
  rw [Slot.le_def, notch_I, HB.subset]
  exact ⟨⟨le_rfl, le_rfl⟩, by (suffices q0 : ∀ (s : Stamp) (capture i : ℕ), (Stamp.notch s capture i).t ≤ s.t from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q25 := fun (q8 : ShelfModel.Stage) => have q23 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q8 z.n q9) => have q21 := (fun (q11 : ShelfModel.Sample → Stamp) (q12 : Rep q8 s q11) =>
                                    have q15 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q11 (@Transfer.Prog.models_empty q8) q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                    (fixed ℕ) _ z.n _ q9 q15 q10 :); have q19 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q8 i q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q13 q16 q14 :);
                                    have q18 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => Stamp.notch ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed Stamp) _ q17 (@Transfer.tr_std q8 Type Stamp) :); (Transfer.doneBase q8 _ q18 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℕ) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stamp) q21 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℕ) q23 :)
                                  have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 s) _ q30 :); have q39 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q37 := (fun
                                    (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 i q6) => have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ (@Transfer.Prog.models_push q1 _ _ _ _ i _ q6
                                    (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3) q5) q7) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Stamp) (fixed Stamp) _ (notch z s i) _ (fun i => Stamp.notch (q2 i) (q4 i) (q6 i)) (@Transfer.Prog.models_empty q1) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1
                                    (notch z s i)) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.t (notch z s i)) _ (fun i => (Stamp.notch (q2 i) (q4 i) (q6 i)).t) (@Transfer.Prog.models_empty q1) q28 :);
                                    have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.t s) _ (fun i => (q2 i).t) q29 q31 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :); have q35 := (fun
                                    (q34 : ShelfModel.Sample) => q0 (q2 q34) (q4 q34) (q6 q34) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q33 q35) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q37 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q41 :)
                                  exact Transfer.doneClose _ _ q43); clear s i notch_le; intro s capture i); apply min_le_left⟩

theorem notch_mono {i j : ℕˢ} (h : i ≤ j) : z.notch s i ≤ z.notch s j := by
  rw [Slot.le_def, notch_I, notch_I, HB.subset]
  refine ⟨⟨le_rfl,le_rfl⟩, ?_⟩
  (suffices q0 : ∀ {i j : ℕ}, i ≤ j → ∀ (s : Stamp) (capture : ℕ), (Stamp.notch s capture i).t ≤ (Stamp.notch s capture j).t from (by
      set_option backward.isDefEq.respectTransparency false in
      have q32 := fun (q15 : ShelfModel.Stage) => have q30 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q15 z.n q16) => have q28 := (fun (q18 : ShelfModel.Sample → Stamp) (q19 : Rep q15 s q18) => have q22 := (Transfer.Prog.models_push _
        (fun ρ => Stamp) (fixed Stamp) _ s _ q18 (@Transfer.Prog.models_empty q15) q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q16 q22 q17 :); have q26 := (fun (q20 : ShelfModel.Sample → ℕ)
        (q21 : Rep q15 i q20) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q20 q23 q21 :); have q25 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => Stamp.notch ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed Stamp) _ q24
        (@Transfer.tr_std q15 Type Stamp) :); (Transfer.doneBase q15 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type ℕ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Stamp) q28 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type ℕ) q30 :)
      have q54 := fun (q37 : ShelfModel.Stage) => have q52 := (fun (q38 : ShelfModel.Sample → ℕ) (q39 : Rep q37 z.n q38) => have q50 := (fun (q40 : ShelfModel.Sample → Stamp) (q41 : Rep q37 s q40) => have q44 := (Transfer.Prog.models_push _
        (fun ρ => Stamp) (fixed Stamp) _ s _ q40 (@Transfer.Prog.models_empty q37) q41 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q38 q44 q39 :); have q48 := (fun (q42 : ShelfModel.Sample → ℕ)
        (q43 : Rep q37 j q42) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q42 q45 q43 :); have q47 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => Stamp.notch ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed Stamp) _ q46
        (@Transfer.tr_std q37 Type Stamp) :); (Transfer.doneBase q37 _ q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 Type ℕ) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 Type Stamp) q50 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 Type ℕ) q52 :)
      have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q68 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 j q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :);
        have q67 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q65 := (fun (q11 : ShelfModel.Sample → Stamp) (q12 : Rep q9.stage s q11) => have q63 := (fun (q13 : ShelfModel.Sample → ℕ)
        (q14 : Rep q9.stage z.n q13) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q13 (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ s _ q11 (@Transfer.Prog.models_empty q9.stage) q12) q14) (@Rep.reidx q1 _ _ i q2 q3 q9)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (notch z s i) _ (fun i => Stamp.notch (q11 i)
        (q13 i) (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (notch z s i)) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (Slot.t (notch z s i)) _ (fun i => (Stamp.notch (q11 i) (q13 i) (q2 (q9.run i))).t) (@Transfer.Prog.models_empty q9.stage) q35 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _
        (@Transfer.Prog.models_push _ _ _ _ _ j _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q13 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ q11 (@Transfer.Prog.models_empty q9.stage) q12) q14) (@Rep.reidx q1 _ _ j q4 q5 q9)) :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (notch z s j) _ (fun i => Stamp.notch (q11 i) (q13 i) (q4 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q55 :);
        have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (notch z s j)) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.t (notch z s j)) _ (fun i => (Stamp.notch (q11 i) (q13 i) (q4
        (q9.run i))).t) q36 q57 :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q58 :); have q61 := (fun (q60 : ShelfModel.Sample) => q0 (q10 q60) (q11 q60) (q13 q60) :); (Transfer.doneBase q9.stage _
        (Transfer.finish _ _ q59 q61) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type Stamp) q65 :) :);
        (Transfer.dischargeProof _ _ _ h _ q8 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q70 :)
      exact Transfer.doneClose _ _ q72); clear s notch_mono i j h; intro i j h s capture)
  simp only [Stamp.notch]
  gcongr

theorem notch_t : (z.notch s i).t = min s.t ((max (i : ℝˢ) 1) / z.n) := by
  have h := z.n_pos
  (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → ∀ (s : Stamp) (i : ℕ), (Stamp.notch s capture i).t = min s.t (max (Nat.cast i) 1 / Nat.cast capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q30 := fun (q13 : ShelfModel.Stage) => have q28 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q13 z.n q14) => have q26 := (fun (q16 : ShelfModel.Sample → Stamp) (q17 : Rep q13 s q16) => have q20 := (Transfer.Prog.models_push _
        (fun ρ => Stamp) (fixed Stamp) _ s _ q16 (@Transfer.Prog.models_empty q13) q17 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q14 q20 q15 :); have q24 := (fun (q18 : ShelfModel.Sample → ℕ)
        (q19 : Rep q13 i q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q18 q21 q19 :); have q23 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => Stamp.notch ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed Stamp) _ q22
        (@Transfer.tr_std q13 Type Stamp) :); (Transfer.doneBase q13 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type Stamp) q26 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℕ) q28 :)
      let q34 : (Hy ℝ) := max (hnatCast i) 1
      let q35 : (Hy ℝ) := hnatCast z.n
      let q36 := q34 / q35
      have q37 := @instMinHy._proof_1 ℝ Real.instMin (Slot.t s) q36
      have q41 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q34 q35
      have q42 := @instMaxHy._proof_1 ℝ Real.instMax (hnatCast i) 1
      have q63 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q61 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 z.n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q60 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
        have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q48 :); have q58 := (fun (q9 : ShelfModel.Sample → Stamp) (q10 : Rep q7.stage s q9) => have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Stamp) (fixed Stamp) _ s _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 s) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.t s) _
        (fun i => (q9 i).t) (@Transfer.Prog.models_empty q7.stage) q39 :); have q56 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q7.stage i q11) => have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _
        (@Transfer.Prog.models_push _ _ _ _ _ i _ q11 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ q9 (@Transfer.Prog.models_empty q7.stage) q10) (@Rep.reidx q1 _ _ _ q2 q3 q7)) q12) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (notch z s i) _ (fun i => Stamp.notch (q9 i) (q2 (q7.run i)) (q11 i)) (@Transfer.Prog.models_empty q7.stage) q31 :);
        have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (notch z s i)) _ q32 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q11 (@Transfer.Prog.models_empty q7.stage) q12 :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast i) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast i) _ (fun i => Nat.cast (q11 i))
        (@Transfer.Prog.models_empty q7.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q45 (@Transfer.tr_std q7.stage ℝ 1) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q34 _ (fun i => max (Nat.cast (q11 i)) 1) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q46) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q35 _ (fun i => Nat.cast
        (q2 (q7.run i))) q47 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q36 _ (fun i => max (Nat.cast (q11 i)) 1 / Nat.cast (q2 (q7.run i))) q40 (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q50) :);
        have q52 := (Transfer.tr_eq _ _ (Slot.t (notch z s i)) _ _ _ q33 (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q51) :); have q54 := (fun (q53 : ShelfModel.Sample) => q0 _ (q8 q53) (q9 q53) (q11 q53) :); (Transfer.doneBase q7.stage _
        (Transfer.finish _ _ q52 q54) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type Stamp) q58 :) :);
        (Transfer.dischargeProof _ _ _ h _ q6 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q61 :)
      exact Transfer.doneClose _ _ q63); clear s i notch_t h; intro capture h s i)
  simp [Stamp.notch, max_eq_left (show 1 ≤ _ from h)]

theorem notch_m : (z.notch s i).m z.n = min (s.m z.n) (max i 1) := by
  have h := z.n_pos
  (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → ∀ (x7 : Stamp), ∀ (x8 : ℕ), @Eq ℕ (Stamp.m (Stamp.notch x7 capture x8) capture) (@min ℕ _ (Stamp.m x7 capture) (@max ℕ _ x8 (@OfNat.ofNat ℕ
     (nat_lit 1) One.toOfNat1))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.n
      have q31 := fun (q14 : ShelfModel.Stage) => have q29 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q14 q4 q15) => have q27 := (fun (q17 : ShelfModel.Sample → Stamp) (q18 : Rep q14 s q17) => have q21 := (Transfer.Prog.models_push _
        (fun ρ => Stamp) (fixed Stamp) _ s _ q17 (@Transfer.Prog.models_empty q14) q18 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q15 q21 q16 :); have q25 := (fun (q19 : ShelfModel.Sample → ℕ)
        (q20 : Rep q14 i q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q19 q22 q20 :); have q24 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => Stamp.notch ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed Stamp) _ q23
        (@Transfer.tr_std q14 Type Stamp) :); (Transfer.doneBase q14 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℕ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type Stamp) q27 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℕ) q29 :)
      have q36 := @instMinHy._proof_1 ℕ instMinNat (Slot.m s q4) (max i 1)
      have q54 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q52 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q51 := (fun (q8 : Reidx q1)
        (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q49 := (fun (q10 : ShelfModel.Sample → Stamp) (q11 : Rep q8.stage s q10) => have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 s q4) _
        (@Transfer.Prog.models_push _ _ _ _ _ q4 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ q10 (@Transfer.Prog.models_empty q8.stage) q11) (Rep.reidx q3 q8)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (Slot.m s q4) _ (fun i => Stamp.m (q10 i) (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) q37 :); have q47 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q8.stage i q12) =>
        have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ q12 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ q10
        (@Transfer.Prog.models_empty q8.stage) q11) (@Rep.reidx q1 _ _ _ q2 q3 q8)) q13) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (notch z s i) _ (fun i => Stamp.notch (q10 i) (q2 (q8.run i)) (q12 i))
        (@Transfer.Prog.models_empty q8.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q8.run i)) q33 (Rep.reidx q3 q8) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1
        (notch z s i) q4) _ q34 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q12 (@Transfer.Prog.models_empty q8.stage) q13 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i =>
        1) q39 (@Transfer.tr_std q8.stage ℕ 1) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℕ Nat.instMax i 1) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (max i 1) _ (fun i => max
        (q12 i) 1) q38 q41 :); have q43 := (Transfer.tr_eq _ _ (Slot.m (notch z s i) q4) _ _ _ q35 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q42) :); have q45 := (fun (q44 : ShelfModel.Sample) => q0 _ (q9 q44) (q10 q44) (q12 q44) :);
        (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q43 q45) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℕ) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type Stamp) q49 :) :);
        (Transfer.dischargeProof _ _ _ h _ q7 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q52 :)
      exact Transfer.doneClose _ _ q54); clear s i notch_m h; intro capture h s i)
  simp only [Stamp.m, Stamp.notch, max_eq_left (show 1 ≤ _ from h)]
  rw [mul_min_of_nonneg _ _ (by positivity), mul_div_cancel₀ _ (by positivity),
    Monotone.map_min Nat.ceil_mono, Nat.ceil_natCast]

theorem notch_full {i : ℕˢ} (h : s.m z.n ≤ i) : z.notch s i = s := by
  apply Slot.ext (z.notch_I ..)
  rw [notch_t, min_eq_left]
  have n := z.n_pos
  (suffices q0 : ∀ (x6 : Stamp), ∀ (capture : ℕ), ∀ {x8 : ℕ}, (Stamp.m x6 capture ≤ x8) → (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → @LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE x6.t (max
     (Nat.cast x8) 1 / Nat.cast capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := z.n
      let q23 : (Hy ℝ) := max (hnatCast i) 1
      let q24 : (Hy ℝ) := hnatCast q6
      have q25 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q23 q24
      have q26 := @instMaxHy._proof_1 ℝ Real.instMax (hnatCast i) 1
      have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q44 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 q6 q4) => have q9 := (Transfer.Prog.rep_read _ _ _ _ _
        (Slot.m._proof_1 s q6) _ (@Transfer.Prog.models_push q1 _ _ _ _ q6 _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (Slot.m s q6) _ (fun i => Stamp.m (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q9 :); have q42 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 i q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ i _ q7 q10 q8 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q41 := (fun (q13 : Reidx q1) (q14 : ∀ (i : ShelfModel.Sample), Stamp.m (q2 (q13.run i)) (q4 (q13.run i)) ≤ q7
        (q13.run i)) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage ℕ 0) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q6 _ (fun i => q4 (q13.run i)) q15 (Rep.reidx q5 q13) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q40 := (fun (q18 : Reidx q13.stage) (q19 : ∀ (i : ShelfModel.Sample), 0 < q4
        (q13.run (q18.run i))) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q2 (q13.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q13) q18) :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 s) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.t s) _ (fun i => (q2 (q13.run (q18.run i))).t)
        (@Transfer.Prog.models_empty q18.stage) q21 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q7 (q13.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q8 q13) q18) :);
        have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast i) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast i) _ (fun i => Nat.cast (q7 (q13.run (q18.run i))))
        (@Transfer.Prog.models_empty q18.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q29 (@Transfer.tr_std q18.stage ℝ 1) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q23 _ (fun i => max (Nat.cast (q7 (q13.run (q18.run i)))) 1) (@Transfer.Prog.models_empty q18.stage) (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q30) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _
        (fun i => q4 (q13.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q5 q13) q18) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q32 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q24 _ (fun i => Nat.cast (q4 (q13.run (q18.run i)))) q31 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q23 / q24) _ (fun i => max
        (Nat.cast (q7 (q13.run (q18.run i)))) 1 / Nat.cast (q4 (q13.run (q18.run i)))) q22 (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q34) :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q35 :); have q38 := (fun
        (q37 : ShelfModel.Sample) => q0 _ _ (q14 (q18.run q37)) (q19 q37) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q36 q38) :) :); (Transfer.dischargeProof _ _ _ n _ q17 q40 :) :);
        (Transfer.dischargeProof _ _ _ h _ q12 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q44 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q46 :)
      exact Transfer.doneClose _ _ q48); clear s notch_full i h n; intro s capture i h n)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact le_max_of_le_left (Nat.ceil_le.mp h)

theorem notch_zero_mu : z.G.res (z.notch s 0).mu = 0 := by
  unfold Slot.mu Slot.ell
  rw [notch_I, notch_t]
  rw [show ((0 : ℕˢ):ℝˢ) = 0 by (suffices q0 : @Eq ℝ (@Nat.cast ℝ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) 0 from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                    have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ 0)
                                    have q3 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast 0) _ q2
                                    have q4 := Transfer.tr_eq _ _ (hnatCast 0) _ _ _ q3 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                                    exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); simp]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 : (Hy ℝ) := max 0 1
   let q4 : (Hy ℝ) := hnatCast q2.n
   let q5 := q3 / q4
   let q6 := min (Slot.t s) q5
   let q7 := HB.ell (Slot.I s)
   let q8 := q6 * q7
   let q9 := Scale.res q2.G q8
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Scale.v q2.G
   let q14 := Tropic.Step.one q12
   let q16 := Scale.R.val q9
   let q17 := q8 - q16
   let q19 := Tropic.Step.two q12
   let q22 := Tropic.Op.sub q12 (Slot.t s) q6
   let q23 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q16 (@Scale.R.val q2.G 0)
   let q24 := Tropic.Step.zero q12
   let q25 := Scale.v q2.r
   let q26 := Tropic.Op.sub q12 q3 q14
   have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q28 : (Tropic.Basis q12) := { base := 45, env := Tropic.fork q12 13 (Tropic.fork q12 6 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q14) (Tropic.fork q12 1 (fun h => q8) fun h => q16)) (Tropic.fork q12 4 (Tropic.fork q12 3
                                       (fun h => q17) fun h => q23) (Tropic.fork q12 5 (fun h => q24) fun h => Tropic.Op.sub q12 q5 q6))) (Tropic.fork q12 9 (Tropic.fork q12 7 (fun h => q6) (Tropic.fork q12 8 (fun h => q5) fun h =>
                                       Tropic.Step.cost q12 q13)) (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q13) fun h => hnatCast q2.T ^ 4) (Tropic.fork q12 12 (fun h => q4) fun h => Tropic.Op.inv q12 q4)))) (Tropic.fork q12 20
     (Tropic.fork q12 16 (Tropic.fork q12 14 (fun h => q3) (Tropic.fork q12 15 (fun h => q7) fun h => hnatCast q2.T)) (Tropic.fork q12 18 (Tropic.fork q12 17 (fun h => Tropic.Step.cost q12 q25) fun h => q25) (Tropic.fork q12 19 (fun h =>
     Scale.v q2.h) fun h => Tropic.Step.cost q12 (Scale.v q2.h)))) (Tropic.fork q12 23 (Tropic.fork q12 21 (fun h => q26) (Tropic.fork q12 22 (fun h => Tropic.Op.sub q12 q14 q7) fun h => 2)) (Tropic.fork q12 25 (Tropic.fork q12 24 (fun h =>
     Tropic.Op.sub q12 2 q25) fun h => Tropic.Op.sub q12 q3 q24) (Tropic.fork q12 26 (fun h => q22) fun h => Slot.t s)))) }
   have q29 := Tropic.spot_intro q12 q28 27 (Slot.t s) 45 rfl rfl
   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q28 26 q22 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 7 q6 45 rfl rfl) _ _ q29 (Tropic.Op.subRow q12 (Slot.t s) q6)
   have q31 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q12 q28 _ _ (@Tropic.spot_intro q12 q28 6 _ 45 rfl rfl) q6 _ (Tropic.spot_intro q12 q28 7 q6 45 rfl rfl) q5 _ (@Tropic.spot_intro q12 q28 8 q5 45 rfl rfl)
     (@Tropic.Op.subRow q12 q5 q6))
   have q32 := Tropic.Lin.ofZero _ _ true (Slot.t s) _ (Tropic.Lin.rzPlus _ _ _ q30 _ q31)
   have q35 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q2.sharp) (hnatCast q2.T) q14) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
   have q37 := fun (q34 : (Tropic.Good q12 false false (hnatCast q2.T ^ 4) :)) => have q36 := (@Iff.mp (Tropic.Good q12 false false (hnatCast q2.T ^ 4) :) (Tropic.Good q12 false false (hnatCast q2.T))
     (@Tropic.Step.pow_zero_link q12 _ _ 3 rfl) q34 :); (Tropic.Step.cmp_z _ _ _ _ q35 q36 :)
   have q38 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl)
   let q39 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Scale.v q2.sharp) q25) (Scale.v q2.h)
   have q40 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q38) 4
   have q44 := Iff.refl (@Not (@Eq (Obj.El (fixed ℝ)) q16 (@Scale.R.val q2.G 0)))
   have q49 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q50 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q2.u) q2.bar q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q51 := Tropic.Step.cmp_link q12 q25 q2.bar q14 (And.left q49) (Tropic.Step.cmp_z _ _ _ _ q50)
   have q52 := Tropic.Mag.ofUnit _ _ q39 _ (Tropic.Mag.negUnit _ _ _ q38)
   have q54 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q38)
   have q55 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q2.h) q13 q14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q49))
   have q56 := Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.cost_lb q12 q13) (Tropic.Step.cmp_z _ _ _ _ q55)
   have q62 := @Iff.mp _ (¬Tropic.Cmp q12 q19 q13 q14) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
   have q63 := Tropic.checked q12 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))))))) 45 rfl rfl
   have q65 := fun (q53 : Tropic.Cmp q12 q19 (Tropic.Step.cost q12 q13) q14) => have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 q28 9 _ 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) q53 q56
     (Tropic.Mag.rootMark q12 q19) :); have q58 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q12 q28 9 _ 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q54 _ q57) (@Tropic.checked q12 q28 _ 45 rfl rfl) :);
     have q59 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q28 9 _ 45 rfl rfl) q58 :); have q60 := (Tropic.Mag.plus _ _ _ _ q59 _ (@Tropic.Mag.weak q12 q28 q19 q19 q13 _ (Tropic.spot_intro q12 q28 10 q13 45 rfl rfl) _ _
     (@Tropic.spot_intro q12 q28 9 _ 45 rfl rfl) (Tropic.Step.cost_lb q12 q13) (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.rootMark q12 q19)) :); have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q38) _ q60 :);
     have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 10 q13 45 rfl rfl) q62 q51 _ q61 q63 :); (Tropic.Mag.finish _ _ q64 :)
   have q66 := Tropic.Mag.weak _ _ _ q19 _ _ (@Tropic.spot_intro q12 q28 9 _ 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 10 q13 45 rfl rfl) (Tropic.Step.cost_ub _ _ q65) q56 (Tropic.Mag.twoMark q12 q39)
   have q67 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q39 _ _ (@Tropic.Mag.rootMark q12 q39))
   have q68 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q28 10 q13 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q55) q67
   have q69 := Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.plus _ _ _ _ q66 _ q68)
   have q70 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q12 q28 9 _ 45 rfl rfl) _ q69 (@Tropic.checked q12 q28 _ 45 rfl rfl)
   have q72 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q2.sharp) q4 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
   have q73 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q28 12 q4 45 rfl rfl) _ _ (@Tropic.spot_intro q12 q28 13 _ 45 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q72)
   have q74 := Tropic.Mag.ofUnit _ _ q39 _ (Tropic.Mag.negUnit _ _ _ q73)
   have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q28 _ (@Tropic.Lin.radd q12 q28 q26 _ (@Tropic.spot_intro q12 q28 21 q26 45 rfl rfl) q14 _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) q3 _
     (Tropic.spot_intro q12 q28 14 q3 45 rfl rfl) (@Tropic.Op.subRow q12 q3 q14))) _ (@Tropic.Lin.rzNeg q12 q28 _ (@Tropic.Lin.radd q12 q28 _ _ (@Tropic.spot_intro q12 q28 22 _ 45 rfl rfl) q7 _
     (Tropic.spot_intro q12 q28 15 q7 45 rfl rfl) q14 _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) (@Tropic.Op.subRow q12 q14 q7)))
   have q80 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q12 q28 21 q26 45 rfl rfl) (Tropic.Op.maxY q12 q24 q14)
   have q83 := fun (q81 : ¬Tropic.Good q12 true false (Tropic.Op.sub q12 q14 q7)) => @Iff.mp (q7 < 1) _ (Tropic.Op.ltNot q12 q7 q14) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q14 q7) (@Tropic.Step.sign_cover q12 _ q81))
   have q84 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q12 q28 22 _ 45 rfl rfl) (Classical.byContradiction q83)
   have q85 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 21)) q80 (Tropic.Pack.spot (Nat.pow 45 22)) q84
   have q87 := fun (q76 : ¬Tropic.Promo q12 true q7 q3) => have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q28 14 q3 45 rfl rfl) q76 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q77)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14))) q78 :); (Tropic.Lin.finish q12 q28 true q7 true (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.spot_intro q12 q28 15 q7 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 45 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 45 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot
                                                                      (Nat.pow 45 22)))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q85) 0 (@Tropic.checked q12 q28 _ 45 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q12 q24 q7) (@HB.ell_pos _)) :)
   have q88 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q87)
   have q91 := fun (q89 : Tropic.Good q12 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q12 true true q7) (Tropic.Op.ltNot q12 q24 q7) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q12 q7 true q89)
   have q94 := fun (q92 : Tropic.Good q12 false false (Tropic.Op.inv q12 q4)) => Tropic.Step.cmp_z _ _ _ _ q72 (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q4 _ rfl _ _) q92)
   have q95 := Tropic.Step.prod_nz q12 q3 (Tropic.Op.inv q12 q4) q5 (Tropic.Op.divRow q12 q3 q4) (Tropic.Step.cmp_link _ q19 _ _ q88 q91) q94
   have q96 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q28 14 q3 45 rfl rfl) _ _ (@Tropic.spot_intro q12 q28 13 _ 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 8 q5 45 rfl rfl) (Tropic.Op.divRow q12 q3 q4) q95
   have q98 := Tropic.Mag.ofUnit _ _ q39 _ (@Tropic.Mag.negUnit q12 q28 _ (@Tropic.Mag.ofPow q12 q28 _ _ (@Tropic.spot_intro q12 q28 16 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q12 q28 11 _ 45 rfl rfl) 4 rfl
     (@Tropic.Step.cmp_z q12 _ _ q14 q35)))
   have q99 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q12 q39 _ _ (@Tropic.Mag.rootMark q12 q39))
   have q100 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q28 17 _ 45 rfl rfl) q99
   have q103 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q28 23 2 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) _ _ (Tropic.Op.castRow q12 2)
   have q104 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q28 _ (@Tropic.Lin.radd q12 q28 _ _ (@Tropic.spot_intro q12 q28 22 _ 45 rfl rfl) q7 _ (Tropic.spot_intro q12 q28 15 q7 45 rfl rfl) q14 _
     (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) (@Tropic.Op.subRow q12 q14 q7))) 2
   have q105 := Tropic.Lin.rzPlus _ _ _ q104 _ (@Tropic.Lin.radd q12 q28 _ _ (@Tropic.spot_intro q12 q28 24 _ 45 rfl rfl) q25 _ (Tropic.spot_intro q12 q28 18 q25 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 23 2 45 rfl rfl)
     (@Tropic.Op.subRow q12 _ q25))
   have q106 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q103 _ q105)
   have q107 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 22)) q84 2
   have q109 := Tropic.spot_intro q12 q28 24 (Tropic.Op.sub q12 2 q25) 45 rfl rfl
   have q110 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 2 q25)) (Tropic.Op.leSub q12 2 q25) (Scale.two_le q2.r)
   have q114 := fun (q102 : ¬Tropic.Promo q12 true q7 q25) => have q108 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q28 18 q25 45 rfl rfl) q102 :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 18))) q108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q109 q110) :); have q112 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q106 _ q107) _ q111 :);
     (Tropic.Lin.finish q12 q28 true q7 true (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.spot_intro q12 q28 15 q7 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 45 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22))
        (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 24)) (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 45 23)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) q112 1
        (@Tropic.checked q12 q28 _ 45 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 q24 q7) (HB.ell_pos (Slot.I s))) :)
   have q115 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q114)
   have q116 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q12 q28 18 q25 45 rfl rfl) _ _ (@Tropic.spot_intro q12 q28 17 _ 45 rfl rfl) (Tropic.Step.cost_lb q12 q25) (Tropic.Step.cmp_link _ q19 _ _ q115 q91)
     (Tropic.Mag.twoMark q12 q39)
   have q117 := Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.times q12 q28 q39 _ (@Tropic.Mag.strong q12 q28 q39 _ q14 _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) _ _ (@Tropic.spot_intro q12 q28 16 _ 45 rfl rfl) q35 q51) 4)
   have q125 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q12 q28 15 q7 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 18 q25 45 rfl rfl) q115 q91 (Tropic.Mag.twoMark q12 q39)
   have q126 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q28 q39 _ (@Tropic.Mag.strong q12 q28 q39 _ q14 _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) _ _ (@Tropic.spot_intro q12 q28 16 _ 45 rfl rfl) q35 q51) 4) _ q125
   have q131 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzPlus q12 q28 _ (@Tropic.Lin.radd q12 q28 _ _ (@Tropic.spot_intro q12 q28 25 _ 45 rfl rfl) q24 _ (@Tropic.spot_intro q12 q28 5 q24 45 rfl rfl) q3 _
     (Tropic.spot_intro q12 q28 14 q3 45 rfl rfl) (@Tropic.Op.subRow q12 q3 q24)) _ q77)
   have q132 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q24)
   have q133 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q12 q28 5 q24 45 rfl rfl) q132
   have q134 := Tropic.Lin.plus _ _ _ _ _ q131 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))) q133
   have q141 := fun (q139 : ¬Tropic.Good q12 true false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q12 true true q7) (Tropic.Op.ltNot q12 q24 q7) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q139)
   have q142 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q12 q28 15 q7 45 rfl rfl) (Classical.byContradiction q141)
   have q143 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 15)) q142 (Tropic.Pack.spot (Nat.pow 45 22)) (@Tropic.Lin.ofGood q12 q28 _ q26 _ _ _ (@Tropic.spot_intro q12 q28 22 _ 45 rfl rfl) (Classical.byContradiction q83))
   have q149 := fun (q130 : ¬Tropic.Good q12 false false q26) => have q136 := (fun (q135 : ¬Tropic.Good q12 false false (Tropic.Op.sub q12 q3 q24)) => q130 (Tropic.Op.maxComp q12 q24 q14 q135) :); have q137 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q136) :); have q138 := (Tropic.Lin.ofGood _ _ _ q26 _ _ _ (@Tropic.spot_intro q12 q28 25 _ 45 rfl rfl) q137 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 25))) q138 _ q143 :); have q147 := (fun (q145 : Tropic.Good q12 true true q26) => have q146 := (Tropic.Step.sign_zero _ q26 (Tropic.Op.maxY q12 q24 q14) q145 :); (q130 q146 :) :);
     (Tropic.Lin.finish q12 q28 true q26 true (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.spot_intro q12 q28 21 q26 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 45 25)) (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot
        (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 45 0))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15))
        (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q144) 0 (@Tropic.checked q12 q28 _ 45 rfl rfl) q147 :)
   have q150 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q149)
   have q151 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q12 q28 21 q26 45 rfl rfl) q150
   have q154 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q87)
   have q156 := fun (q128 : ¬Tropic.Cmp q12 q19 q3 q14) => have q129 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) q128 :); have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 0))) q129 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q151 :); have q153 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q28 _ q3 _ (@Tropic.Lin.radd q12 q28 q26 _
     (Tropic.spot_intro q12 q28 21 q26 45 rfl rfl) q14 _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) q3 _ (Tropic.spot_intro q12 q28 14 q3 45 rfl rfl) (@Tropic.Op.subRow q12 q3 q14))) _ q152 :);
     (Tropic.Lin.finish q12 q28 true q3 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q12 q28 14 q3 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot
        (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))))) q153 0
        (@Tropic.checked q12 q28 _ 45 rfl rfl) q154 :)
   have q157 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q28 14 q3 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) (Classical.byContradiction q156) (Tropic.Step.cmp_link _ q19 _ _ q88 q91) (Tropic.Mag.twoMark q12 q39)
   have q159 := Tropic.Lin.ofZero _ _ false q23 _ (@Tropic.Lin.rzNeg q12 q28 _ (@Tropic.Lin.radd q12 q28 q23 _ (Tropic.spot_intro q12 q28 4 q23 45 rfl rfl) q24 _ (Tropic.spot_intro q12 q28 5 q24 45 rfl rfl) q16 _
     (Tropic.spot_intro q12 q28 2 q16 45 rfl rfl) (@Tropic.Op.subRow q12 q16 q24)))
   have q160 := Tropic.Lin.ofGood _ _ false q23 false _ _ (Tropic.spot_intro q12 q28 5 q24 45 rfl rfl) rfl
   have q179 := Tropic.spot_intro q12 q28 19 (Scale.v q2.h) 45 rfl rfl
   have q180 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q28 20 _ 45 rfl rfl) (@Tropic.Mag.rightMark q12 q39 _ _ (@Tropic.Mag.rootMark q12 q39))
   have q181 := @Iff.mp _ (¬Tropic.Cmp q12 q25 (Scale.v q2.h) q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q49))
   have q182 := Tropic.Mag.weak _ _ _ q19 _ _ q179 _ _ (@Tropic.spot_intro q12 q28 20 _ 45 rfl rfl) (Tropic.Step.cost_lb q12 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q181) (Tropic.Mag.twoMark q12 q39)
   have q183 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q38) _ (Tropic.Mag.plus _ _ _ _ q180 _ q182)
   have q184 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) _ _ q179 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q49))) q51 _ q183 (@Tropic.checked q12 q28 _ 45 rfl rfl)
   have q185 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q38) _ (@Tropic.Mag.plus q12 q28 q39 _ (@Tropic.Mag.marked q12 q28 q39 q13 _ (@Tropic.spot_intro q12 q28 9 _ 45 rfl rfl) q70) _ (@Tropic.Mag.weak q12 q28 q39 q19 q13 _
     (Tropic.spot_intro q12 q28 10 q13 45 rfl rfl) _ _ (@Tropic.spot_intro q12 q28 9 _ 45 rfl rfl) (Tropic.Step.cost_lb q12 q13) (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.twoMark q12 q39)))
   have q186 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 10 q13 45 rfl rfl) q55 q51 _ q185 q63
   have q199 := fun (q197 : Tropic.Good q12 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q12 true true (Slot.t s)) (Tropic.Op.ltNot q12 q24 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q12 (Slot.t s) true q197)
   have q209 := Tropic.Lin.ofGood _ _ true (Slot.t s) false _ _ (@Tropic.spot_intro q12 q28 6 _ 45 rfl rfl) (Tropic.Op.minY q12 (Slot.t s) q5)
   have q229 := fun (q1 : ¬q9 = 0) => have q43 := (fun (q42 : Tropic.Good q12 false false q16) => q1 (@Iff.mpr _ _ (@RTrop.eq _ q9 _) q42) :); have q45 := (@Iff.mpr _ (¬Tropic.Good q12 false false q16) q44 q43 :);
     have q46 := (Tropic.Op.impApp _ _ (@Scale.R.gap q2.G q9 0) q45 :); have q48 := (fun (q41 : ¬Tropic.Cmp q12 q13 q14 q23) => @Iff.mp _ (¬¬Grow q13 1 q23) (@Iff.refl _) q46 (@Iff.mpr _ _ (@Iff.refl _) q41) :);
     have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 4 q23 45 rfl rfl) (Classical.byContradiction q48) q51 q70 :); have q75 := (Tropic.Mag.plus _ _ _ _ q40 _
     (Tropic.Mag.plus _ _ _ _ q71 _ q74) :); have q163 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q51 :); have q165 := (fun (q158 : ¬Tropic.Cmp q12 q19 q23 q16) => have q161 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q12 q28 2 q16 45 rfl rfl) q158 :); have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 5)) q160 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))) q161 :); (Tropic.Lin.finish q12 q28 false q23 true
     (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.spot_intro q12 q28 4 q23 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Lin.plus _ _ _ _ _ q159 _ q162) 0
     (@Tropic.checked q12 q28 _ 45 rfl rfl) q163 :) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q28 4 q23 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 2 q16 45 rfl rfl) (Classical.byContradiction q165) q163
     (Tropic.Mag.twoMark q12 q39) :); have q214 := (fun (q20 : Tropic.Cmp q12 q19 q16 q8) => have q97 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q96) _ (@Tropic.Mag.ofUnit q12 q28 q39 _ (@Tropic.Mag.ofMul q12 q28 q6 _
     (Tropic.spot_intro q12 q28 7 q6 45 rfl rfl) q7 _ (Tropic.spot_intro q12 q28 15 q7 45 rfl rfl) q8 _ (@Tropic.spot_intro q12 q28 1 q8 45 rfl rfl) rfl (@Tropic.Step.cmp_link q12 q19 q16 q8 q20 q43))) :);
     have q101 := (Tropic.Mag.plus _ _ _ _ q97 _ (Tropic.Mag.plus _ _ _ _ q98 _ q100) :); have q118 := (Tropic.Mag.plus _ _ _ _ q117 _ (@Tropic.Mag.plus q12 q28 q39 _ (@Tropic.Mag.weak q12 q28 q39 q19 q7 _
     (Tropic.spot_intro q12 q28 15 q7 45 rfl rfl) q25 _ (Tropic.spot_intro q12 q28 18 q25 45 rfl rfl) q115 q91 (Tropic.Mag.twoMark q12 q39)) _ (@Tropic.Mag.weak q12 q28 q39 q19 q16 _ (@Tropic.spot_intro q12 q28 2 q16 45 rfl rfl) q8 _
     (@Tropic.spot_intro q12 q28 1 q8 45 rfl rfl) q20 q43 (Tropic.Mag.twoMark q12 q39))) :); have q123 := (fun (q121 : Tropic.Good q12 false false q6) => Tropic.Step.cmp_link _ _ _ _ q20 q43 (Tropic.Step.prod_left q12 q6 q7 q8 rfl q121) :);
     have q127 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q28 2 q16 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 1 q8 45 rfl rfl) q20 q43 (Tropic.Mag.twoMark q12 q39) :); have q188 := (fun
     (q124 : ¬Tropic.Good q12 false false q22) => have q169 := (Tropic.Lin.ofGood _ _ false q6 false _ _ (@Tropic.spot_intro q12 q28 6 _ 45 rfl rfl) (Tropic.Op.minComp q12 (Slot.t s) q5 q124) :); have q173 := (fun
     (q167 : ¬Tropic.Cmp q12 q19 q6 q5) => have q168 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q28 8 q5 45 rfl rfl) q167 :); have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 8))) q168 (Tropic.Pack.spot (Nat.pow 45 6)) q169 :); have q171 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q28 _ q6 _ q31) _ q170 :); (Tropic.Lin.finish q12 q28 false q6 true (Tropic.Pack.spot (Nat.pow 45 7))
     (Tropic.spot_intro q12 q28 7 q6 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.spot (Nat.pow 45 6)))) q171 0 (@Tropic.checked q12 q28 _ 45 rfl rfl) q123 :) :); have q174 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q28 7 q6 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 8 q5 45 rfl rfl) (Classical.byContradiction q173) q123 (Tropic.Mag.twoMark q12 q39) :); have q175 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q127 _ q157) _ (Tropic.Mag.plus _ _ _ _ q166 _ q174) :); have q176 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q116 _ q126) _ q175 :); have q177 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q75 _ q101) _ q176 :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q28 11 _ 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 12 q4 45 rfl rfl) q72 q37 _ q177
     (@Tropic.checked q12 q28 _ 45 rfl rfl) :); have q187 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q178 q184) q186 :); (Tropic.Mag.finish _ _ q187 :) :); have q190 := (fun (q120 : Tropic.Cmp q12 q19 q6 q22) =>
     Tropic.Step.cmp_link _ _ _ _ q120 q123 (Classical.byContradiction q188) :); have q191 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q28 26 q22 45 rfl rfl) q190 :); have q195 := (fun (q119 : ¬Tropic.Cmp q12 q19 q6
     (Slot.t s)) => have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q29 q119) (Tropic.Pack.spot (Nat.pow 45 26)) q191 :);
     have q193 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q28 _ q6 _ (@Tropic.Lin.rzNeg q12 q28 _ q30)) _ q192 :); (Tropic.Lin.finish q12 q28 false q6 true (Tropic.Pack.spot (Nat.pow 45 7))
     (Tropic.spot_intro q12 q28 7 q6 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 26)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 27))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27))) (Tropic.Pack.spot (Nat.pow 45 26)))) q193 0 (@Tropic.checked q12 q28 _ 45 rfl rfl) q123 :) :); have q196 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q28 7 q6 45 rfl rfl) _ _ q29 (Classical.byContradiction q195) q123 (Tropic.Mag.twoMark q12 q39) :); have q205 := (fun (q33 : Tropic.Promo q12 true (Slot.t s) q5) =>
     have q200 := (Tropic.Mag.weak _ _ _ q19 _ _ q29 _ _ (Tropic.spot_intro q12 q28 8 q5 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q33) q199 (Tropic.Mag.twoMark q12 q39) :); have q201 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q196 _ q200) _ (@Tropic.Mag.plus q12 q28 q39 _ q157 _ q166) :); have q202 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q75 _ q101) _ (Tropic.Mag.plus _ _ _ _ q118 _ q201) :);
     have q203 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q28 11 _ 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 12 q4 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))) q37 _ q202
     (@Tropic.checked q12 q28 _ 45 rfl rfl) :); have q204 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q203 q184) q186 :); (Tropic.Mag.finish _ _ q204 :) :); have q206 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q12 q28 8 q5 45 rfl rfl) q205 :); have q207 := (Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))) q206 :); have q212 := (fun (q21 : ¬Tropic.Cmp q12 q19 (Slot.t s) q22) =>
     have q208 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q28 26 q22 45 rfl rfl) q21 :); have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 26))) q208 (Tropic.Pack.spot
     (Nat.pow 45 6)) q209 :); (Tropic.Lin.finish q12 q28 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 45 27)) (@Tropic.spot_intro q12 _ 27 _ 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 26)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6))
     (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 26))) (Tropic.Pack.spot
     (Nat.pow 45 6)))) (Tropic.Lin.plus _ _ _ _ _ q207 _ q210) 0 (@Tropic.checked q12 q28 _ 45 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 q24 (Slot.t s)) (Slot.t_pos s)) :) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q212) q199 (Classical.byContradiction q188) :) :); have q215 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q28 1 q8 45 rfl rfl) q214 :); have q220 := (fun
     (q18 : ¬Tropic.Cmp q12 q19 q16 q17) => have q216 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q28 3 q17 45 rfl rfl) q18 :); have q217 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 1)) q215
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) q216 :); have q218 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 _ _ q16 _ (@Tropic.Lin.radd q12 _ q17 _ (@Tropic.spot_intro q12 _ 3 q17 45 rfl rfl) q16 _
     (@Tropic.spot_intro q12 _ 2 q16 45 rfl rfl) q8 _ (@Tropic.spot_intro q12 _ 1 q8 45 rfl rfl) (@Tropic.Op.subRow q12 q8 q16))) _ q217 :); (Tropic.Lin.finish q12 q28 false q16 false (Tropic.Pack.spot (Nat.pow 45 2))
     (@Tropic.spot_intro q12 _ 2 q16 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))) q218 0 (@Tropic.checked q12 q28 _ 45 rfl rfl) q43 :) :); have q221 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q220) q43 :); have q222 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) _ _ (Tropic.spot_intro q12 q28 4 q23 45 rfl rfl) (Classical.byContradiction q48) q51
     (Tropic.Mag.rootMark q12 q13) :); have q223 := (Tropic.Mag.plus _ _ _ _ q222 _ (@Tropic.Mag.plus q12 q28 q13 _ (@Tropic.Mag.weak q12 q28 q13 q19 q16 _ (Tropic.spot_intro q12 q28 2 q16 45 rfl rfl) q17 _
     (Tropic.spot_intro q12 q28 3 q17 45 rfl rfl) (Classical.byContradiction q220) q43 (@Tropic.Mag.twoMark q12 q13)) _ (@Tropic.Mag.weak q12 q28 q13 q19 q23 _ (Tropic.spot_intro q12 q28 4 q23 45 rfl rfl) q16 _
     (Tropic.spot_intro q12 q28 2 q16 45 rfl rfl) (Classical.byContradiction q165) q163 (@Tropic.Mag.twoMark q12 q13))) :); have q225 := (fun (q15 : ¬Tropic.Cmp q12 q13 q14 q17) => have q224 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q12 _ 3 q17 45 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 0 q14 45 rfl rfl) q15 q221 _ q223 (@Tropic.checked q12 q28 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q224 :) :); have q227 := (fun
     (q10 : Tropic.Cmp q12 q13 q8 q14) => @Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q17) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx _ q8) q10) (Classical.byContradiction q225) :); have q228 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q8 45 rfl rfl) q227 q51 _ (@Tropic.Mag.plus q12 q28 q13 _ (@Tropic.Mag.weak q12 q28 q13 q13 q16 _ (Tropic.spot_intro q12 q28 2 q16 45 rfl rfl) q14 _
     (Tropic.spot_intro q12 q28 0 q14 45 rfl rfl) (@Scale.R.mod _ q9) q43 (Tropic.Mag.rootMark q12 q13)) _ (@Tropic.Mag.strong q12 q28 q13 q19 q8 _ (Tropic.spot_intro q12 q28 1 q8 45 rfl rfl) q16 _
     (Tropic.spot_intro q12 q28 2 q16 45 rfl rfl) q214 (@Tropic.Step.cmp_z q12 q13 q8 q14 q227))) (@Tropic.checked q12 q28 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q228 :)
   exact Classical.byContradiction q229)

end Params
end OAI.NumberTheory.RankCircuits.Square
