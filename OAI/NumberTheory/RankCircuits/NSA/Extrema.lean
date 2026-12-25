-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Between
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
public import OAI.NumberTheory.RankCircuits.NSA.Opack
public import OAI.NumberTheory.RankCircuits.NSA.Select

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth

/-!
# Extrema

Residue-valued legal families on nonempty testable domains attain
maxima. The selection works in legal families.
-/

theorem Scale.exists_tiny (G : Scale) : ∃ ε, 0 < ε ∧ G.Tiny ε := by
  let v := G.v
  have p : 1 < v := lt_of_lt_of_le (by norm_num) G.two_le
  refine ⟨(v ^ (idx+1))⁻¹, ?_, tiny_iff.mpr fun n => ?_⟩
  · change 0 < (G.v ^ _)⁻¹
    (suffices q0 : ∀ (capture : ℝ), (1 < capture) → ∀ (x6 : ℕ), @LT.lt ℝ _ 0 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℕ ℝ _ capture (@HAdd.hAdd ℕ ℕ ℕ _ x6 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q12 := Scale.v G ^ (idx + 1)
        have q13 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (Scale.v G) (idx + 1)
        have q29 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q27 := (fun
          (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (Scale.v G) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ v _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
          have q26 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 1 < q2 (q7.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q7.stage)
          (@Transfer.tr_std q7.stage ℝ 0) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Scale.v G) _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q24 := (fun
          (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q7.stage idx q9) => have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat idx 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ q9 (@Transfer.Prog.models_empty q7.stage) q10) (@Transfer.tr_std _ ℕ _)) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (idx + 1) _ (fun i => q9 i + 1) q14 q15 :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q12 _ (fun i => q2 (q7.run i) ^ (q9 i + 1)) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q16) :);
          have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q12) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q12⁻¹) _ (fun i => (q2 (q7.run i) ^ (q9 i + 1))⁻¹) q11 q18 :);
          have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q19 :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 _ (q8 q21) (q9 q21) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q20 q22) :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q24 :) :); (Transfer.dischargeProof _ _ _ p _ q6 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q27 :)
        exact Transfer.doneClose _ _ q29); clear p; intro capture p capture)
    positivity
  · change |(G.v ^ _)⁻¹| < _
    have h := idx_large n
    (suffices q0 : ∀ (capture : ℝ), (1 < capture) → ∀ (x8 : ℕ), (n ≤ x8) → @LT.lt ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (@Inv.inv ℝ _ (@HPow.hPow ℝ ℕ ℝ _ capture (@HAdd.hAdd ℕ ℕ ℕ _ x8 (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))))) ((capture ^ n)⁻¹) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        let q20 := Scale.v G ^ (idx + 1)
        let q21 := q20⁻¹
        have q26 := fun (q17 : ShelfModel.Stage) => have q24 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q17 q21 q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q21 _ q18 (@Transfer.Prog.models_empty q17) q19 :);
          have q23 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q22 (@Transfer.tr_std q17 Type ℝ) :); (Transfer.doneBase q17 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℝ) q24 :)
        have q27 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (Scale.v G) (idx + 1)
        have q37 := @instInvHy._proof_1 ℝ Real.instInv (Scale.v G ^ n)
        have q38 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow n (Scale.v G)
        have q51 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q49 := (fun (q2 : ShelfModel.Sample → ℝ)
          (q3 : Rep q1 (Scale.v G) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ v _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q48 := (fun (q8 : Reidx q1)
          (q9 : ∀ (i : ShelfModel.Sample), 1 < q2 (q8.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std n) _ (fun i => n) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage ℕ n) :);
          have q46 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q8.stage idx q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q10 q12 q11 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q13 :); have q45 := (fun (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample), n ≤ q10 (q15.run i)) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Scale.v G) _ (fun i => q2 (q8.run (q15.run i)))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat idx 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ _ _ _ q10 q11 q15)) (@Transfer.tr_std _ ℕ _)) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (idx + 1) _ (fun i => q10 (q15.run i) + 1) q28 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q20 _ (fun i => q2 (q8.run (q15.run i)) ^ (q10 (q15.run i) + 1)) (@Transfer.Prog.models_empty q15.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q30) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q20) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q21 _ (fun i => (q2
          (q8.run (q15.run i)) ^ (q10 (q15.run i) + 1))⁻¹) (@Transfer.Prog.models_empty q15.stage) q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q33 :); have q35 := (Transfer.rep_rewrite _ _ _
          (@internal_abs ℝ _ _ _) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q21|) _ (fun i => |(q2 (q8.run (q15.run i)) ^ (q10 (q15.run i) + 1))⁻¹|) (@Transfer.Prog.models_empty q15.stage) q35 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Scale.v G ^ n) _ (fun i => q2 (q8.run (q15.run i)) ^ n) (@Transfer.Prog.models_empty q15.stage) (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q28) :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ ((Scale.v G ^ n)⁻¹) _ (fun i => (q2 (q8.run (q15.run i)) ^ n)⁻¹) q36 (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q39) :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 < ρ.2) _ _ q40 :); have q43 := (fun (q42 : ShelfModel.Sample) => q0 _ (q9 (q15.run q42)) _ (q16 q42) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q41 q43) :) :); (Transfer.dischargeProof _ _ _ h _ q14 q45 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℕ) q46 :) :); (Transfer.dischargeProof _ _ _ p _ q7 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q49 :)
        exact Transfer.doneClose _ _ q51); clear p h; intro capture p capture h)
    rw [abs_of_pos (by positivity)]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (pow_lt_pow_right₀ p (by omega))



/- Near maximizers of bounded above internal functions -/

variable {I : Obj.{u}}

theorem nearMax_exists [e : Nonempty I] (f : I ⟶ᵢ ℝˢ) {ε : ℝˢ} (p : 0 < ε)
    (hb : ∃ b, ∀ x, f x ≤ b) :
    ∃ y, ∀ x, f x ≤ f y + ε := by
  (suffices q0 : ∀ {I : Type u} [e : Nonempty I] {ε : ℝ}, 0 < ε → ∀ (f : I → ℝ), (∃ b, ∀ (x : I), f x ≤ b) → ∃ y, ∀ (x : I), f x ≤ f y + ε from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := fixed ℝ
      have q82 := fun (q1 : ShelfModel.Stage) => have q80 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q78 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i))) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q76 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q4.stage ε q6) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ ε _ q6 q9 q7 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :); have q75 := (fun (q12 : Reidx q4.stage) (q13 : ∀ (i : ShelfModel.Sample), 0 < q6
        (q12.run i)) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q4) q12) :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q14 (@Transfer.tr_std q12.stage Type ℝ) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :);
        have q74 := (fun (q17 : Reidx q12.stage) (q18 : (i : ShelfModel.Sample) → q2 (q4.run (q12.run (q17.run i))) → ℝ) (q19 : Rep q17.stage f q18) => have q39 := (fun (q20 : Obj.El q8) (q21 : Reidx q17.stage) (q22 : ShelfModel.Sample → ℝ)
        (q23 : Rep q21.stage q20 q22) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q17) q21 :); have q37 := (fun (q25 : Obj.El I) (q26 : Reidx q21.stage) (q27 : (i : ShelfModel.Sample) → q2 (q4.run (q12.run
        (q17.run (q21.run (q26.run i)))))) (q28 : Rep q26.stage q25 q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q12.run (q17.run (q21.run (q26.run i))))))
        (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ I _ q24 q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q29 (@Transfer.tr_std q26.stage Type ℝ) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q8) _ f _ (fun i => q18 (q21.run (q26.run i))) q30 (Rep.reidx (@Rep.reidx _ _ _ f q18 q19 q21) q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q25 _ q27 q31 q28 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 f q25) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (ieval f q25) _ (fun i => q18 (q21.run (q26.run i))
        (q27 i)) (@Transfer.Prog.models_empty q26.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q20 _ (fun i => q22 (q26.run i)) q34 (Rep.reidx q23 q26) :); (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q35 :) :); (@Transfer.tr_all q21.stage I (fun i => q2 (q4.run (q12.run (q17.run (q21.run i))))) (fun x => ieval f x ≤ q20) (fun i x => q18 (q21.run i) x ≤ q22 i) q24 q37 :) :); have q40 := (Transfer.tr_ex _ _
        (fun b => ∀ (x : Obj.El I), ieval f x ≤ b) (fun i b => ∀ (x : q2 (q4.run (q12.run (q17.run i)))), q18 i x ≤ b) (@Transfer.tr_std q17.stage Type ℝ) q39 :); have q73 := (fun (q41 : Reidx q17.stage)
        (q42 : ∀ (i : ShelfModel.Sample), ∃ b, ∀ (x : q2 (q4.run (q12.run (q17.run (q41.run i))))), q18 (q41.run i) x ≤ b) => have q43 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q17) q41 :); have q67 := (fun (q44 : Obj.El I)
        (q45 : Reidx q41.stage) (q46 : (i : ShelfModel.Sample) → q2 (q4.run (q12.run (q17.run (q41.run (q45.run i)))))) (q47 : Rep q45.stage q44 q46) => have q58 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval f q44) ε :);
        have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q12) q17) q41) q45 :); have q65 := (fun (q48 : Obj.El I) (q49 : Reidx q45.stage) (q50 : (i : ShelfModel.Sample) → q2 (q4.run (q12.run (q17.run (q41.run (q45.run
        (q49.run i))))))) (q51 : Rep q49.stage q48 q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q12.run (q17.run (q41.run (q45.run (q49.run i)))))))
        (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q43 q45) q49) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q52
        (@Transfer.tr_std q49.stage Type ℝ) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q8) _ f _ (fun i => q18 (q41.run (q45.run (q49.run i)))) q53 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q18 q19 q41) q45) q49) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q48 _ q50 q54 q51 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 f q48) _ q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (ieval f q48) _ (fun i => q18 (q41.run (q45.run (q49.run i))) (q50 i)) (@Transfer.Prog.models_empty q49.stage) q56 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q8 f q44) _ (@Transfer.Prog.models_push _ _ _ I _ q44 _ _ q54 (@Rep.reidx _ I _ q44 q46 q47 q49)) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (ieval f q44) _ (fun i => q18 (q41.run (q45.run
        (q49.run i))) (q46 (q49.run i))) (@Transfer.Prog.models_empty q49.stage) q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ ε _ (fun i => q6 (q12.run (q17.run (q41.run (q45.run (q49.run i)))))) q60
        (Rep.reidx q61 q49) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (ieval f q44 + ε) _ (fun i => q18 (q41.run (q45.run (q49.run i))) (q46 (q49.run i)) + q6 (q12.run (q17.run (q41.run (q45.run (q49.run i)))))) q57
        (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q62) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q63 :) :); (@Transfer.tr_all q45.stage I (fun i => q2 (q4.run (q12.run (q17.run (q41.run (q45.run i)))))) (fun x =>
        ieval f x ≤ ieval f q44 + ε) (fun i x => q18 (q41.run (q45.run i)) x ≤ q18 (q41.run (q45.run i)) (q46 i) + q6 (q12.run (q17.run (q41.run (q45.run i))))) (@Rep.reidx _ _ _ I _ q43 q45) q65 :) :); have q68 := (Transfer.tr_ex _ _
        (fun y => ∀ (x : Obj.El I), ieval f x ≤ ieval f y + ε) (fun i y => ∀ (x : q2 (q4.run (q12.run (q17.run (q41.run i))))), q18 (q41.run i) x ≤ q18 (q41.run i) y + q6 (q12.run (q17.run (q41.run i)))) q43 q67 :); have q71 := (fun
        (q69 : ShelfModel.Sample) => @q0 _ (q5 (q12.run (q17.run (q41.run q69)))) _ (q13 (q17.run (q41.run q69))) _ (q42 q69) :); (Transfer.doneBase q41.stage _ (Transfer.finish _ _ q68 q71) :) :);
        (Transfer.dischargeProof _ _ _ hb _ q40 q73 :) :); (Transfer.discharge _ _ (Arr I q8) _ _ q16 q74 :) :); (Transfer.dischargeProof _ _ _ p _ q11 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q4.stage Type ℝ) q76 :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_nonempty _ _ q3) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q80 :)
      exact Transfer.doneClose _ _ q82); clear I nearMax_exists e f ε p hb; intro I e ε p f hb)
  have h : BddAbove (Set.range f) := by
    obtain ⟨b,h⟩ := hb
    exact ⟨b,by rintro _ ⟨x,rfl⟩; exact h _⟩
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f) (sub_lt_self _ p)
  exact ⟨y,fun x => (le_csSup h ⟨x,rfl⟩).trans (sub_lt_iff_lt_add.mp hy).le⟩



variable {G : Scale}

theorem mod_bdd {f : I → ℝˢ} (h : ∀ x, G.Mod (f x)) :
    ∃ b, ∀ x, f x ≤ b := by
  obtain ⟨ε,p,t⟩ := G.exists_tiny
  exact ⟨ε⁻¹,fun x => by (set_option backward.isDefEq.respectTransparency false in
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          have q8 := fun (q2 : Tropic.Good q4 false false ε) => have q5 := (Iff.mpr (Tropic.Step.inv_good q4 ε (ε⁻¹) rfl false false) q2 :); have q6 := (Iff.mp (Tropic.Step.inv_good q4 ε (ε⁻¹) rfl true true)
                            (Tropic.Step.of_zero q4 (ε⁻¹) true q5) :); (@Iff.mp (0 < ε) (¬Tropic.Good q4 true true ε) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) ε) p q6 :)
                          let q9 := Tropic.Step.one q4
                          let q10 := Tropic.Op.sub q4 (f x) ε⁻¹
                          let q11 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ε) fun h => q9) (Tropic.fork q4 2 (fun h => ε⁻¹) (Tropic.fork q4 3 (fun h => f x) fun h => q10)) }
                          have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 1 q9 11 rfl rfl)
                          have q13 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q12)
                          have q14 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q11 0 ε 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 (ε⁻¹) 11 rfl rfl) rfl q8
                          have q15 := Tropic.Mag.times _ _ _ _ q13 2
                          have q16 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q14
                          have q18 := Tropic.Lin.radd q4 q11 q10 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q4 q11 4 q10 11 rfl rfl) (ε⁻¹) (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q11 2 (ε⁻¹) 11 rfl rfl) (f x)
                            (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q4 q11 3 (f x) 11 rfl rfl) (Tropic.Op.subRow q4 (f x) (ε⁻¹))
                          have q19 := Tropic.Lin.rzNeg q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) q18
                          have q20 := Tropic.Lin.ofZero q4 q11 true (ε⁻¹) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 11 3))))) q19
                          have q29 := fun (q27 : Tropic.Good q4 true true ε⁻¹) => @Iff.mp (0 < ε) (¬Tropic.Good q4 true true ε) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) ε) p (@Iff.mp _ _ (Tropic.Step.inv_good q4 ε (ε⁻¹) rfl true true) q27)
                          have q35 := fun (q33 : Tropic.Good q4 false false ε⁻¹) => @Iff.mp (0 < ε) (¬Tropic.Good q4 true true ε) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) ε) p (@Iff.mp _ _ (Tropic.Step.inv_good q4 ε (ε⁻¹) rfl true true)
                            (@Tropic.Step.of_zero q4 _ _ q33))
                          have q40 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q9 ε) (Iff.refl (¬Grow (Scale.v G) 1 ε)) t
                          have q41 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
                          have q43 := fun (q1 : ¬f x ≤ ε⁻¹) => have q24 := (fun (q22 : ¬Tropic.Good q4 true false q10) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 q10 q22)) :);
                            have q25 := (Tropic.Lin.ofGood q4 q11 true (ε⁻¹) false q10 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q4 q11 4 q10 11 rfl rfl) (Classical.byContradiction q24) :); have q31 := (fun
                            (q17 : ¬Tropic.Promo q4 true ε⁻¹ (f x)) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 3 (f x) 11 rfl rfl) q17 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 11 3))) q21 (Tropic.Pack.spot (Nat.pow 11 4)) q25 :); (Tropic.Lin.finish q4 q11 true (ε⁻¹) true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q11 2 (ε⁻¹) 11 rfl rfl)
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q26) 0 (@Tropic.checked q4 q11 _ 11 rfl rfl) q29 :) :);
                            have q32 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31) :); have q36 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q32 q35 :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q4 q11 3 (f x) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q9 11 rfl rfl) (h x) q36 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q38 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _
                            (Tropic.spot_intro q4 q11 2 (ε⁻¹) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 (f x) 11 rfl rfl) q32 q35 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q39 := (Tropic.Mag.plus _ _ _ _
                            (Tropic.Mag.plus _ _ _ _ q15 _ q16) _ (Tropic.Mag.plus _ _ _ _ q37 _ q38) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 ε 11 rfl rfl) _ _
                            (Tropic.spot_intro q4 q11 1 q9 11 rfl rfl) q40 q8 _ q39 q41 :); (Tropic.Mag.finish _ _ q42 :)
                          exact Classical.byContradiction q43)⟩

theorem Legal.exists_mod_bound {f : I → ℝˢ} (hf : Legal f)
    (h : ∀ x, G.Mod (f x)) :
    ∃ b, G.Mod b ∧ 0 ≤ b ∧ ∀ x, |f x| ≤ b := by
  have p : 1 ≤ G.v := by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                          let q4 := Tropic.Step.one q3
                          have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q6 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Scale.v G)) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => 2)
                            fun h => Tropic.Op.sub q3 2 (Scale.v G))) }) 0 (Tropic.Op.sub q3 q4 (Scale.v G)) 13 rfl rfl
                          have q7 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Scale.v G)) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => 2)
                            fun h => Tropic.Op.sub q3 2 (Scale.v G))) }) 1 (Scale.v G) 13 rfl rfl
                          have q8 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Scale.v G)) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => 2)
                            fun h => Tropic.Op.sub q3 2 (Scale.v G))) }) 2 q4 13 rfl rfl
                          have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q3 q4 (Scale.v G))
                          have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 13 rfl rfl) q4 _ q8 1 2 (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 _ _ _
                            (@Tropic.spot_intro q3 _ 4 _ 13 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro q3 _ 3 _ 13 rfl rfl) (@Tropic.Op.subRow q3 _ _))
                          have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                          have q16 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Scale.v G)) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                            2) fun h => Tropic.Op.sub q3 2 (Scale.v G))) }) 4 (Tropic.Op.sub q3 2 (Scale.v G)) 13 rfl rfl
                          have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.v G))) (Tropic.Op.leSub q3 2 (Scale.v G)) (Scale.two_le G)
                          have q21 := fun (q1 : ¬1 ≤ Scale.v G) => have q14 := (fun (q12 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q4 (Scale.v G))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q4 _) (@Tropic.Step.sign_cover q3 _ q12)) :);
                            have q15 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q6 (Classical.byContradiction q14) :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 0)) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
                            (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q16 q17) :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q11) _ q18 :);
                            (Tropic.Lin.finish q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Scale.v G)) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => 2)
                               fun h => Tropic.Op.sub q3 2 (Scale.v G))) }) true q4 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                               (Tropic.Pack.spot (Nat.pow 13 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot
                               (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q19 0
                               (@Tropic.checked q3 _ _ 13 rfl rfl) (Tropic.Step.pos_one q3) :)
                          exact Classical.byContradiction q21)
  suffices t : ∃ n : ℕ, ∀ x, |f x| ≤ G.v ^ n by
    obtain ⟨n,k⟩ := t
    exact ⟨_,(show G.Mod G.v by (set_option backward.isDefEq.respectTransparency false in
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                 have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v G) fun h => Tropic.Step.cost q4 (Scale.v G)) }) 0
                                   (Tropic.Step.one q4) 7 rfl rfl
                                 have q8 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q7)
                                 have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v G) fun h => Tropic.Step.cost q4 (Scale.v G)) }) 2 (Tropic.Step.cost q4
                                   (Scale.v G)) 7 rfl rfl
                                 have q10 := Tropic.Mag.marked _ _ _ _ _ q9 (Tropic.Mag.rootMark q4 (Scale.v G))
                                 have q14 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v G) fun h => Tropic.Step.cost q4 (Scale.v G)) }) 1
                                   (Scale.v G) 7 rfl rfl
                                 have q15 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v G) fun h => Tropic.Step.cost q4 (Scale.v G)) }) (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                 have q17 := fun (q1 : ¬Scale.Mod G (Scale.v G)) => have q11 := (Tropic.Step.cmp_z q4 (Scale.v G) (Scale.v G) (Tropic.Step.one q4) q1 :); have q12 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _
                                   (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ _ q9 (Tropic.Step.cost_lb q4 (Scale.v G)) q11 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q13 := (Tropic.Mag.plus _ _ _ _ q8 _
                                   (Tropic.Mag.plus _ _ _ _ q10 _ q12) :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q14 q1 q6 _ q13 q15 :); (Tropic.Mag.finish _ _ q16 :)
                                 exact Classical.byContradiction q17)).pow n,pow_nonneg (zero_le_one.trans p) _,k⟩
  by_contra! ht
  obtain ⟨x,k⟩ := saturation (fun n x => G.v ^ n < |f x|) (by intro; (rename_i p4_1; exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (Scale.v G ^ p4_1)) J) (Plot.app (legal_abs J) (Plot.app (hf J) ‹Plot x›)))))
    (fun n => by obtain ⟨x,e⟩ := ht n; exact ⟨x,fun _ l => lt_of_le_of_lt (pow_le_pow_right₀ p l) e⟩)
  obtain ⟨n,e⟩ := Scale.mod_iff.mp (h x)
  exact (k n).not_ge e

theorem Legal.exists_tiny_bound [Testable I] {f : I → ℝˢ} (hf : Legal f)
    (h : ∀ x, G.Tiny (f x)) :
    ∃ b, G.Tiny b ∧ 0 < b ∧ ∀ x, |f x| ≤ b := by
  obtain ⟨ε,p,t⟩ := G.exists_tiny
  by_cases e : Nonempty I
  · let g := ipack fun x => |f x|
    have eg (x) : g x = |f x| := ipack_apply (by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_abs J) (Plot.app (hf J) ‹Plot x›)) x
    have m x : G.Tiny (g x) := eg x ▸ (h x).abs
    obtain ⟨y,hy⟩ := nearMax_exists g p (mod_bdd (fun x => (m x).mod))
    refine ⟨g y + ε, (m y).add t, by rw [eg]; positivity, fun x => ?_⟩
    rw [← eg]; exact hy _
  · exact ⟨ε,t,p,fun x => (e ⟨x⟩).elim⟩

theorem Legal.exists_max [Testable I] [Nonempty I] {f : I → G.R} (hf : Legal f) :
    ∃ y, ∀ x, f x ≤ f y := by
  obtain ⟨f,h,rfl⟩ := hf.liftRes
  obtain ⟨ε,p,t⟩ := G.exists_tiny
  obtain ⟨y,hy⟩ := nearMax_exists f p (mod_bdd h)
  exact ⟨y,fun x => by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := ieval f x
                        let q3 := Scale.res G q2
                        let q4 := ieval f y
                        let q5 := Scale.res G q4
                        have q6 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (h y)
                        have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                        let q9 := Tropic.Step.one q8
                        let q10 := Scale.R.val q5
                        let q11 := q4 - q10
                        have q12 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q11) (@Iff.refl _) q6
                        let q14 := Scale.R.val q3
                        let q15 := Tropic.Op.sub q8 q14 q10
                        let q16 := q4 + ε
                        let q17 := Tropic.Op.sub q8 q2 q16
                        let q18 := q2 - q14
                        let q19 : (Tropic.Basis q8) := { base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q9) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q10) fun h => q14)))
                                                           (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q4) (Tropic.fork q8 6 (fun h => ε) fun h => q16)) (Tropic.fork q8 8 (fun h => q17) (Tropic.fork q8 9 (fun h => q2) fun h => q18))) }
                        have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q19 2 q15 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 3 q10 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 4 q14 21 rfl rfl) (Tropic.Op.subRow q8 q14 q10)
                        have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q19 5 q4 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 6 ε 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 7 q16 21 rfl rfl) (@Eq.refl (Hy ℝ) q16)
                        have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
                        have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q19 8 q17 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 7 q16 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 9 q2 21 rfl rfl) (Tropic.Op.subRow q8 q2 q16)
                        have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q19 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 3 q10 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q4 21 rfl rfl) (Tropic.Op.subRow q8 q4 q10)
                        have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 q18 _ (@Tropic.spot_intro q8 q19 10 q18 21 rfl rfl) q14 _ (Tropic.spot_intro q8 q19 4 q14 21 rfl rfl) q2 _
                          (Tropic.spot_intro q8 q19 9 q2 21 rfl rfl) (@Tropic.Op.subRow q8 q2 q14))) _ q24
                        have q26 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
                        let q31 := Tropic.Step.two q8
                        have q47 := @Iff.mp _ (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q2 q16) (hy x)
                        have q48 := Tropic.Lin.ofGood q8 q19 true q15 true q17 (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.spot_intro q8 q19 8 q17 21 rfl rfl) q47
                        have q50 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (h x)
                        have q51 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q18) (@Iff.refl _) q50
                        have q54 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
                        have q68 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
                        have q70 := fun (q1 : ¬q3 ≤ q5) => have q30 := (fun (q28 : Tropic.Good q8 false false q15) => have q29 := (@Iff.mpr _ (Tropic.Good q8 true true q15) (Tropic.Op.leSub q8 q14 q10) (Tropic.Step.of_zero _ _ true q28) :);
                          (q1 (Iff.mpr (@RTrop.le G q3 q5) q29) :) :); have q37 := (fun (q34 : q14 = q10) => have q35 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q14 q10) q34) :); have q36 := (@Iff.mpr _
                          (Tropic.Good q8 true true q15) (Tropic.Op.leSub q8 q14 q10) q35 :); (q1 (Iff.mpr (@RTrop.le G q3 q5) q36) :) :); have q38 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q5) (Iff.mpr (@Iff.refl _) q37) :);
                          have q40 := (fun (q33 : ¬Tropic.Cmp q8 (Scale.v G) q9 q15) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q14 - q10)) (@Iff.refl _) q38 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                          (Tropic.spot_intro q8 q19 1 q9 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 2 q15 21 rfl rfl) (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q44 := (fun
                          (q27 : Tropic.Promo q8 true q15 ε) => have q32 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q27) q30 :); have q42 := (Tropic.Mag.weak _ _ _ q31 _ _
                          (Tropic.spot_intro q8 q19 2 q15 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 6 ε 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q27) q30 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _
                          (Tropic.spot_intro q8 q19 6 ε 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q9 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t) q32 _ (Tropic.Mag.plus _ _ _ _ q41 _ q42) (@Tropic.checked q8 q19 _ 21 rfl rfl) :);
                          (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 6 ε 21 rfl rfl) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q26)
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q45 :); have q56 := (fun (q49 : Tropic.Promo q8 false q15 q18) => have q52 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q49) q30 :);
                          have q53 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q8 q19 2 q15 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 10 q18 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q49) q30 (Tropic.Mag.twoMark q8
                          (Scale.v G)) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 10 q18 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q9 21 rfl rfl) q51 q52 _ (Tropic.Mag.plus _ _ _ _ q41 _ q53) q54 :);
                          (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Lin.ofNotPromo q8 q19 q15 false q18 (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q8 q19 10 q18 21 rfl rfl) q56 :); have q63 := (fun
                          (q61 : Tropic.Good q8 true true q15) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 q5) (@Iff.mpr _ _ (Tropic.Op.leSub q8 q14 q10) q61)) :); have q65 := (fun (q13 : ¬Tropic.Promo q8 true q15 q11) =>
                          have q58 := (Tropic.Lin.ofNotPromo q8 q19 q15 true q11 (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q8 q19 0 q11 21 rfl rfl) q13 :); have q59 := (Tropic.Lin.plus q8 q19 true q15 (Tropic.Pack.spot
                          (Nat.pow 21 10)) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q48 _ q59 :);
                          (Tropic.Lin.finish q8 q19 true q15 true (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q8 _ 2 q15 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot
                          (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 4)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 21 5))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q60) 0 (@Tropic.checked q8 q19 _ 21 rfl rfl) q63 :) :); have q66 := (Tropic.Step.promo_cmp _ _ _ _
                          (Classical.byContradiction q65) :); have q67 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q8 q19 2 q15 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 0 q11 21 rfl rfl) q66 q30 (Tropic.Mag.twoMark q8
                          (Scale.v G)) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q9 21 rfl rfl) q12 (Tropic.Step.cmp_link _ q31 _ _ q66 q30) _
                          (Tropic.Mag.plus _ _ _ _ q41 _ q67) q68 :); (Tropic.Mag.finish _ _ q69 :)
                        exact Classical.byContradiction q70)⟩

theorem Legal.exists_min [Testable I] [Nonempty I] {f : I → G.R} (hf : Legal f) :
    ∃ y, ∀ x, f y ≤ f x := by
  simpa using Legal.exists_max (f:=fun x => -f x) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Scale.legal_neg J) (Plot.app (hf J) ‹Plot x›))



variable {J : I → Obj.{v}} {f : ∀ i, J i → G.R}

def curryISigma {B : I ⟶ᵢ fixed (Type v)} {C : Obj.{w}}
    (g : ISigma B ⟶ᵢ C) (i : I) : B i ⟶ᵢ C :=
  Transfer.Prog.read ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) × (delta% (delta% ρ.1).2)) × Type w) × (Sigma (delta% (delta% (delta% ρ.1).1).2) → (delta% ρ.2))) (fun ρ =>
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) (fun ρ y => (delta% ρ.2) ⟨(delta% (delta% (delta% ρ.1).1).2), y⟩) (Transfer.Prog.push
    ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) × (delta% (delta% ρ.1).2)) × Type w) (fun ρ => Sigma (delta% (delta% (delta% ρ.1).1).2) → (delta% ρ.2)) (Arr (ISigma B) C) (Transfer.Prog.push
    ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) × (delta% (delta% ρ.1).2)) (fun ρ => Type w) (GermKit.U.standard (Type w)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) (fun ρ =>
    (delta% (delta% ρ.1).2)) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => (delta% ρ.2) → Type v) (Arr I (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
    (Type u)) Transfer.Prog.empty I) B) i) C) g) (Arr (ieval B i) C) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q4 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :);
         have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q44 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Type v) (q9 : Rep q7.stage B q8) => have q10 := (@Transfer.tr_std q7.stage
         (Type (w + 1)) (Type w) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ B _ q8 q13 q9 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _
         (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ (ISigma B) _ (fun i => Sigma (q8 i)) (@Transfer.Prog.models_empty q7.stage) q15 :); have q43 := (fun (q11 : ShelfModel.Sample → Type w) (q12 : Rep q7.stage C q11) =>
         have q17 := (Transfer.Prog.models_push _ (fun ρ => Type w) (GermKit.U.standard (Type w)) _ C _ q11 q16 q12 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q41 := (fun (q19 : Reidx q7.stage)
         (q20 : (i : ShelfModel.Sample) → Sigma (q8 (q19.run i)) → q11 (q19.run i)) (q21 : Rep q19.stage g q20) => have q39 := (fun (q22 : Reidx q19.stage) (q23 : (i : ShelfModel.Sample) → q2 (q7.run (q19.run (q22.run i))))
         (q24 : Rep q22.stage i q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q19.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx
         (Rep.reidx (Rep.reidx q3 q7) q19) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ B _ (fun i => q8 (q19.run (q22.run i))) q25 (Rep.reidx (Rep.reidx q9 q19) q22) :);
         have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q23 q26 q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type w) (GermKit.U.standard (Type w)) _ C _ (fun i => q11 (q19.run (q22.run i))) q27 (Rep.reidx
         (Rep.reidx q12 q19) q22) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Sigma ρ.1.1.2 → ρ.2) (Arr (ISigma B) C) _ g _ (fun i => q20 (q22.run i)) q28 (@Rep.reidx _ _ _ g q20 q21 q22) :);
         have q30 := (@Transfer.tr_std q22.stage (Type (v + 1)) (Type v) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q25 q30 :);
         have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed (Type v))) _ B _ (fun i => q8 (q19.run (q22.run i))) q31 (Rep.reidx (Rep.reidx q9 q19) q22) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.1.1.2) I _ i _ q23 q32 q24 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) B i) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _
         (ieval B i) _ (fun i => q8 (q19.run (q22.run i)) (q23 i)) (@Transfer.Prog.models_empty q22.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type w) (GermKit.U.standard (Type w)) _ C _ (fun i => q11 (q19.run
         (q22.run i))) q35 (Rep.reidx (Rep.reidx q12 q19) q22) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q38 := (@Transfer.Prog.fits q22.stage
         ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × Type w) × (Sigma ρ.1.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 ρ.1.1.2 → ρ.1.2) (fun ρ y => ρ.2 ⟨ρ.1.1.2, y⟩) (Transfer.Prog.push
         ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × Type w) (fun ρ => Sigma ρ.1.1.2 → ρ.2) (Arr (ISigma B) C) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => Type w)
         (GermKit.U.standard (Type w)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v)))
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) B) i) C) g) (Arr (ieval B i) C) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q19.run (q22.run i)))⟩, q8 (q19.run
         (q22.run i))⟩, q23 i⟩, q11 (q19.run (q22.run i))⟩, q20 (q22.run i)⟩) q29 q37 :); (Transfer.doneBase q22.stage _ q38 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q19) q39 :) :); (Transfer.discharge _ _ (Arr
         (ISigma B) C) _ _ q18 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ q10 q43 :) :); (Transfer.discharge _ _ (Arr I (fixed (Type v))) _ _ q6 q44 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q46 :)
       exact Transfer.doneClose _ _ q48))

variable [Testable I] [∀ i, Testable (J i)]

theorem Legal.approxRes2 (hf : Legal f) (hJ : Legal J) :
    ∃ g : ∀ i, J i ⟶ᵢ ℝˢ, Legal g ∧ ∀ i j, g i j =ₐ[G.v] (f i j).val := by
  obtain ⟨J,rfl⟩ := hJ.internal
  have l : Legal (fun p : ISigma J => f (ISigma.fst p) (ISigma.snd p)) := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (hf J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × Sigma ρ.2)
                                                                               (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.fst) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (legal_auto
                                                                               (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) (I ⟶ᵢ fixed (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
                                                                               (Type u)) Transfer.Prog.empty I) J) J_1) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × Sigma ρ.2) (fun ρ =>
    ρ.1.2 ρ.2.fst) (fun ρ => ρ.2.snd) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) (I ⟶ᵢ fixed (Type v))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_1) ‹Plot x›))
  obtain ⟨g,hg⟩ := l.approxRes
  refine ⟨curryISigma g, by exact fun I_1 => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × Type) × (Sigma ρ.1.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 ρ.1.1.2 → ρ.1.2)
                              (fun ρ y => ρ.2 ⟨ρ.1.1.2, y⟩) (Transfer.Prog.plot_push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × Type) (fun ρ => Sigma ρ.1.1.2 → ρ.2) (Transfer.Prog.plot_push
                              ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => Type) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
                              ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) (I ⟶ᵢ fixed (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_1) ‹Plot x›) (legal_auto
                              (fixed ℝ) J_1)) (legal_auto g J_1)), fun i j => ?_⟩
  have e : curryISigma g i j = g (ISigma.mk i j) := by (suffices q0 : ∀ {I : Type u} (J : I → Type v) (i : I) (g : Sigma J → ℝ) (j : J i), (fun y => g ⟨i, y⟩) j = g ⟨i, j⟩ from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           let q4 := GermKit.U.standard (Type u)
                                                           let q6 := GermKit.U.standard (Type v)
                                                           let q16 := Arr I (fixed (Type v))
                                                           let q19 := ISigma J
                                                           let q21 := GermKit.U.standard Type
                                                           let q22 := fixed ℝ
                                                           let q28 := Arr q19 q22
                                                           let q38 := ieval J i
                                                           let q69 := Arr q19 q22
                                                           have q96 := fun (q49 : ShelfModel.Stage) => have q94 := (fun (q50 : ShelfModel.Sample → Type u) (q51 : Rep q49 I q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ =>
                                                             Type u) q4 _ I _ q50 (@Transfer.Prog.models_empty q49) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed
                                                             (Type v)) _ (fun i => Type v) q52 (@Transfer.tr_std q49 (Type (v + 1)) (Type v)) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q93 := (fun
                                                             (q55 : Reidx q49) (q56 : (i : ShelfModel.Sample) → q50 (q55.run i) → Type v) (q57 : Rep q55.stage J q56) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _
                                                             (fun i => q50 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q51 q55) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
                                                             ρ.2 → Type v) q16 _ J _ q56 q60 q57 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type
                                                             (max v u)) (GermKit.U.standard (Type (max v u))) _ q19 _ (fun i => Sigma (q56 i)) (@Transfer.Prog.models_empty q55.stage) q62 :); have q91 := (fun (q58 : ShelfModel.Sample → Type)
                                                             (q59 : Rep q55.stage q22 q58) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q22 _ q58 q63 q59 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                             ρ.1.2 → ρ.2) _ _ q64 :); have q90 := (fun (q66 : Reidx q55.stage) (q67 : (i : ShelfModel.Sample) → Sigma (q56 (q66.run i)) → q58 (q66.run i)) (q68 : Rep q66.stage g q67) =>
                                                             have q88 := (fun (q70 : Reidx q66.stage) (q71 : (i : ShelfModel.Sample) → q50 (q55.run (q66.run (q70.run i)))) (q72 : Rep q70.stage i q71) => have q73 := (Rep.reidx (Rep.reidx
                                                             (Rep.reidx q51 q55) q66) q70 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q50 (q55.run (q66.run (q70.run i))))
                                                             (@Transfer.Prog.models_empty q70.stage) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q16 _ J _ (fun i => q56 (q66.run (q70.run i))) q74 (Rep.reidx
                                                             (Rep.reidx q57 q66) q70) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q71 q75 q72 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q22 _
                                                             (fun i => q58 (q66.run (q70.run i))) q76 (Rep.reidx (Rep.reidx q59 q66) q70) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Sigma ρ.1.1.2 → ρ.2) q69 _ g _ (fun i => q67
                                                             (q70.run i)) q77 (@Rep.reidx _ q69 _ g q67 q68 q70) :); have q79 := (@Transfer.tr_std q70.stage (Type (v + 1)) (Type v) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type
                                                             (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q74 q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ J _ (fun i =>
                                                             q56 (q66.run (q70.run i))) q80 (Rep.reidx (Rep.reidx q57 q66) q70) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q71 q81 q72 :);
                                                             have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) J i) _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type v) q6 _ q38 _ (fun i =>
                                                             q56 (q66.run (q70.run i)) (q71 i)) (@Transfer.Prog.models_empty q70.stage) q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q22 _ (fun i => q58 (q66.run
                                                             (q70.run i))) q84 (Rep.reidx (Rep.reidx q59 q66) q70) :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q87 := (@Transfer.Prog.fits q70.stage
                                                             ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × Type) × (Sigma ρ.1.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 ρ.1.1.2 → ρ.1.2) (fun ρ y => ρ.2 ⟨ρ.1.1.2, y⟩)
                                                             (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × Type) (fun ρ => Sigma ρ.1.1.2 → ρ.2) q69 (Transfer.Prog.push
                                                             ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => Type) q21 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I
                                                             (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty I) J) i) q22) g) (Arr q38 q22)
                                                             (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q50 (q55.run (q66.run (q70.run i)))⟩, q56 (q66.run (q70.run i))⟩, q71 i⟩, q58 (q66.run (q70.run i))⟩, q67 (q70.run i)⟩) q78 q86 :);
                                                             (Transfer.doneBase q70.stage _ q87 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q51 q55) q66) q88 :) :); (Transfer.discharge _ _ q69 _ _ q65 q90 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55.stage (Type 1) Type) q91 :) :); (Transfer.discharge _ _ q16 _ _ q54 q93 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type (u + 1)) (Type u)) q94 :)
                                                           have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                             Type u) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i =>
                                                             Type v) q5 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q120 := (fun (q9 : Reidx q1)
                                                             (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Type v) (q11 : Rep q9.stage J q10) => have q118 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → q2 (q9.run
                                                             (q12.run i))) (q14 : Rep q12.stage i q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q9.run (q12.run i)))
                                                             (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q16 _ J _ (fun i => q10
                                                             (q12.run i)) q15 (Rep.reidx q11 q12) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type
                                                             (max u v)) (GermKit.U.standard (Type (max u v))) _ q19 _ (fun i => Sigma (q10 (q12.run i))) (@Transfer.Prog.models_empty q12.stage) q18 :);
                                                             have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q22 _ (fun i => ℝ) q20 (@Transfer.tr_std q12.stage Type ℝ) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                             ρ.1.2 → ρ.2) _ _ q23 :); have q117 := (fun (q25 : Reidx q12.stage) (q26 : (i : ShelfModel.Sample) → Sigma (q10 (q12.run (q25.run i))) → ℝ) (q27 : Rep q25.stage g q26) =>
                                                             have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q9.run (q12.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx
                                                             (Rep.reidx q3 q9) q12) q25) :); have q30 := (@Transfer.tr_std q25.stage (Type (v + 1)) (Type v) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1))
                                                             (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q29 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q6) _ J _ (fun i => q10 (q12.run
                                                             (q25.run i))) q31 (Rep.reidx (Rep.reidx q11 q12) q25) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q13 (q25.run i)) q32
                                                             (Rep.reidx q14 q25) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q6 J i) _ q33 :); have q116 := (fun (q35 : Reidx q25.stage)
                                                             (q36 : (i : ShelfModel.Sample) → q10 (q12.run (q25.run (q35.run i))) (q13 (q25.run (q35.run i)))) (q37 : Rep q35.stage j q36) => have q39 := (@Transfer.tr_std q35.stage (Type
                                                             (v + 1)) (Type v) :); have q40 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q25) q35 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _
                                                             (fun i => q2 (q9.run (q12.run (q25.run (q35.run i))))) (@Transfer.Prog.models_empty q35.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1))
                                                             (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q41 q39 :); have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q12) q25) q35 :);
                                                             have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ J _ (fun i => q10 (q12.run (q25.run (q35.run i)))) q42 q43 :); have q45 := (Transfer.Prog.models_push _
                                                             (fun ρ => ρ.1.1.2) I _ i _ (fun i => q13 (q25.run (q35.run i))) q44 (Rep.reidx (Rep.reidx q14 q25) q35) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed
                                                             (Type v)) J i) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type v) q6 _ q38 _ (fun i => q10 (q12.run (q25.run (q35.run i))) (q13 (q25.run (q35.run i))))
                                                             (@Transfer.Prog.models_empty q35.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q22 _ (fun i => ℝ) q47 (@Transfer.tr_std q35.stage Type ℝ) :);
                                                             have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q16 _ J _ (fun i => q10 (q12.run (q25.run (q35.run i)))) q41 q43 :); have q98 := (Transfer.Prog.models_push _
                                                             (fun ρ => ρ.1.2) I _ i _ (fun i => q13 (q25.run (q35.run i))) q97 (Rep.reidx (Rep.reidx q14 q25) q35) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q22 _
                                                             (fun i => ℝ) q98 (@Transfer.tr_std q35.stage Type ℝ) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Sigma ρ.1.1.2 → ρ.2) q69 _ g _ (fun i => q26 (q35.run i)) q99
                                                             (Rep.reidx q27 q35) :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q96) _ q100 :); have q102 := (@Transfer.Prog.models_push q35.stage
                                                             ((_ : (_ : PUnit.{1}) × Type v) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q38 q22) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type) q21
                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q6 Transfer.Prog.empty q38) q22) (curryISigma g i) (fun i => ⟨⟨PUnit.unit, q10 (q12.run (q25.run (q35.run i))) (q13 (q25.run
                                                             (q35.run i)))⟩, ℝ⟩) (fun i y => q26 (q35.run i) ⟨q13 (q25.run (q35.run i)), y⟩) q48 q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
                                                             ρ.1.1.2) q38 _ j _ q36 q102 q37 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q38 q22 (curryISigma g i) j) _ q103 :);
                                                             have q105 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q19 _ (fun i => Sigma (q10 (q12.run (q25.run (q35.run i)))))
                                                             (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q97) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q22 _ (fun i => ℝ) q105
                                                             (@Transfer.tr_std q35.stage Type ℝ) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ g _ (fun i => q26 (q35.run i)) q106 (Rep.reidx q27 q35) :);
                                                             have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.mk._proof_1 I J i j) _ (@Transfer.Prog.models_push _ _ _ q38 _ j _ q36 q98 q37) :);
                                                             have q109 := (@Transfer.Prog.models_push q35.stage ((ρ : (_ : (_ : PUnit.{1}) × Type (max u v)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q19 (Transfer.Prog.push
                                                             ((_ : (_ : PUnit.{1}) × Type (max u v)) × Type) (fun ρ => ρ.1.2 → ρ.2) q28 (Transfer.Prog.push ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Type) q21
                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty q19) q22) g) (ISigma.mk i j) (fun i => ⟨⟨⟨PUnit.unit, Sigma (q10
                                                             (q12.run (q25.run (q35.run i))))⟩, ℝ⟩, q26 (q35.run i)⟩) (fun i => ⟨q13 (q25.run (q35.run i)), q36 i⟩) q107 q108 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _
                                                             (@ieval._proof_1 q19 q22 g (ISigma.mk i j)) _ q109 :); have q111 := (Transfer.tr_eq _ _ (ieval (curryISigma g i) j) (ieval g (ISigma.mk i j)) _ _ q104 q110 :); have q114 := (fun
                                                             (q112 : ShelfModel.Sample) => @q0 (q2 (q9.run (q12.run (q25.run (q35.run q112))))) (q10 (q12.run (q25.run (q35.run q112)))) (q13 (q25.run (q35.run q112))) (q26 (q35.run q112))
                                                             (q36 q112) :); (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q111 q114) :) :); (Transfer.discharge _ _ (ieval J i) _ _ q34 q116 :) :);
                                                             (Transfer.discharge _ _ q28 _ _ q24 q117 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q9) q118 :) :); (Transfer.discharge _ _ (Arr I q6) _ _ q8 q120 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q121 :)
                                                           exact Transfer.doneClose _ _ q123); rename_i qc1 qc0; clear I qc1 J f qc0 hf hJ l g hg i j; intro I J i g j); rfl
  rw [e]
  simpa only [ISigma.apply_mk] using hg (ISigma.mk i j)


theorem Legal.liftRes2 (hf : Legal f) (hJ : Legal J) :
    ∃ g : ∀ i, J i ⟶ᵢ ℝˢ, Legal g ∧ (∀ i j, G.Mod (g i j)) ∧
      f = fun i j => G.res (g i j) := by
  obtain ⟨g,lg,h⟩ := hf.approxRes2 hJ
  exact ⟨g,lg,fun i j => by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := ieval (g i) j
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := Tropic.Step.one q4
                             have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (q2 - Scale.R.val (f i j))) (@Iff.refl _) (h i j)
                             let q8 := Tropic.Step.two q4
                             have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i j)) fun h => Scale.R.val (f i j)) }) 2
                               (q2 - Scale.R.val (f i j)) 7 rfl rfl
                             have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i j)) fun h => Scale.R.val (f i j)) }) 3
                               (Scale.R.val (f i j)) 7 rfl rfl
                             have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i j)) fun h => Scale.R.val
                               (f i j)) }) 1 q2 7 rfl rfl
                             have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q4 q2 (Scale.R.val (f i j)))
                             have q13 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q12)
                             have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i j)) fun h => Scale.R.val
                               (f i j)) }) 0 q5 7 rfl rfl
                             have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i j)) fun h => Scale.R.val (f i j)) })
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                             have q27 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q14 : Tropic.Cmp q4 q8 q2 (Scale.R.val (f i j))) => have q15 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q10 q5 _
                               (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) (@Scale.R.mod G _) (@Tropic.Step.cmp_link q4 q8 q2 _ q14 (@Tropic.Step.cmp_z q4 _ q2 q5 q1)) (@Tropic.Mag.rootMark q4 _)) _
                               (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q10 q14 (@Tropic.Step.cmp_z q4 _ q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q11 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q15 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q16 :) :); have q20 := (fun (q7 : ¬Tropic.Cmp q4 q8 q2
                               (q2 - Scale.R.val (f i j))) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q17) (Tropic.Pack.spot (Nat.pow 7 2))
                               (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q7) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q4 _ _ 7 rfl rfl)
                               (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :); have q23 := (Tropic.Mag.strong _ _
                               (Scale.v G) _ _ _ q9 _ _ q22 q6 q21 :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q9 (Classical.byContradiction q20) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1)
                               (@Tropic.Mag.twoMark q4 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q11 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                             exact Classical.byContradiction q27),
    funext fun i => funext fun j => (Scale.res_eq (h i j)).symm⟩

def pickNear {K : Obj} (g : K ⟶ᵢ ℝˢ) (ε : ℝˢ)
    (h : ∃ y, ∀ x, g x ≤ g y + ε) : K := Transfer.Prog.read { ρ : (_ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → ℝ)) × ℝ // ∃ (y : (delta% (delta% (delta% ρ.1).1).2)), ∀ (x : (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% ρ.1).2) x ≤ (delta% (delta% ρ.1).2) y + (delta% ρ.2) } (fun
      (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → ℝ)) × ℝ // ∃ (y : (delta% (delta% (delta% ρ.1).1).2)), ∀ (x : (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% ρ.1).2) x ≤ (delta% (delta% ρ.1).2) y + (delta% ρ.2) }) =>
      (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun
      (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → ℝ)) × ℝ // ∃ (y : (delta% (delta% (delta% ρ.1).1).2)), ∀ (x : (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% ρ.1).2) x ≤ (delta% (delta% ρ.1).2) y + (delta% ρ.2) }) =>
      Exists.choose (((fun hpb0 => (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              exact @Subtype.property ((_ : (ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → ℝ)) × ℝ) (fun ρ =>
                                                ∃ y, ∀ (x : ρ.1.1.2), ρ.1.2 x ≤ ρ.1.2 y + ρ.2) hpb0))) : ∀ (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → ℝ)) × ℝ // ∃ (y : (delta% (delta% (delta% ρ.1).1).2)), ∀ (x : (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% ρ.1).2) x ≤ (delta% (delta% ρ.1).2) y + (delta% ρ.2) }), ∃ (y : (delta% (delta% (delta% (delta% ρ.1).1).1).2)), ∀ (x : (delta% (delta% (delta% (delta% ρ.1).1).1).2)), (delta% (delta% (delta% ρ.1).1).2) x ≤ (delta% (delta% (delta% ρ.1).1).2) y + (delta% (delta% ρ.1).2)) ρ)) (Transfer.Prog.assumeProof ((_ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → ℝ)) × ℝ) (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → ℝ)) × ℝ) => ∃ (y : (delta% (delta% (delta% ρ.1).1).2)), ∀ (x : (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% ρ.1).2) x ≤ (delta% (delta% ρ.1).2) y + (delta% ρ.2)) (∃ (y : Obj.El K), ∀ (x : Obj.El K), ieval g x ≤ ieval g y + ε) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → ℝ)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → ℝ)) => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun (ρ : (_ : PUnit.{1}) × Type _) => (delta% ρ.2) → ℝ) (Arr K (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty K) g) ε) h) K (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              let q5 := fixed ℝ
                                              have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 K q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                                (Type _)) _ K _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q4
                                                (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q47 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ℝ)
                                                (q10 : Rep q8.stage g q9) => have q45 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q8.stage ε q11) => have q35 := (fun (q13 : Obj.El K) (q14 : Reidx q8.stage)
                                                (q15 : (i : ShelfModel.Sample) → q2 (q8.run (q14.run i))) (q16 : Rep q14.stage q13 q15) => have q27 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval g q13) ε :); have q33 := (fun (q17 : Obj.El K)
                                                (q18 : Reidx q14.stage) (q19 : (i : ShelfModel.Sample) → q2 (q8.run (q14.run (q18.run i)))) (q20 : Rep q18.stage q17 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                                (GermKit.U.standard (Type _)) _ K _ (fun i => q2 (q8.run (q14.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q18) :);
                                                have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q21 (@Transfer.tr_std q18.stage Type ℝ) :); have q23 := (Transfer.Prog.models_push _
                                                (fun ρ => ρ.1.2 → ρ.2) (Arr K q5) _ g _ (fun i => q9 (q14.run (q18.run i))) q22 (Rep.reidx (Rep.reidx q10 q14) q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ρ.1.1.2) K _ q17 _ q19 q23 q20 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K q5 g q17) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _
                                                (ieval g q17) _ (fun i => q9 (q14.run (q18.run i)) (q19 i)) (@Transfer.Prog.models_empty q18.stage) q25 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K q5 g q13) _
                                                (@Transfer.Prog.models_push _ _ _ K _ q13 _ _ q23 (@Rep.reidx _ K _ q13 q15 q16 q18)) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval g q13) _ (fun i => q9 (q14.run
                                                (q18.run i)) (q15 (q18.run i))) (@Transfer.Prog.models_empty q18.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ ε _ (fun i => q11 (q14.run (q18.run i))) q29
                                                (Rep.reidx (Rep.reidx q12 q14) q18) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval g q13 + ε) _ (fun i => q9 (q14.run (q18.run i)) (q15 (q18.run i)) + q11 (q14.run
                                                (q18.run i))) q26 (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q30) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :) :); (Transfer.tr_all _ _ (fun x =>
                                                ieval g x ≤ ieval g q13 + ε) (fun i x => q9 (q14.run i) x ≤ q9 (q14.run i) (q15 i) + q11 (q14.run i)) (Rep.reidx (Rep.reidx q3 q8) q14) q33 :) :); have q36 := (Transfer.tr_ex _ _ (fun y =>
                                                ∀ (x : Obj.El K), ieval g x ≤ ieval g y + ε) (fun i y => ∀ (x : q2 (q8.run i)), q9 i x ≤ q9 i y + q11 i) (Rep.reidx q3 q8) q35 :); have q44 := (fun (q37 : Reidx q8.stage)
                                                (q38 : ∀ (i : ShelfModel.Sample), ∃ y, ∀ (x : q2 (q8.run (q37.run i))), q9 (q37.run i) x ≤ q9 (q37.run i) y + q11 (q37.run i)) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                                (GermKit.U.standard (Type _)) _ K _ (fun i => q2 (q8.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q3 q8) q37) :); have q40 := (Transfer.Prog.models_push _
                                                (fun ρ => ρ.2 → ℝ) (Arr K q5) _ g _ (fun i => q9 (q37.run i)) q39 (Rep.reidx q10 q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ ε _ (fun i => q11 (q37.run i)) q40
                                                (Rep.reidx q12 q37) :); have q42 := (@Transfer.Prog.models_assumeProof q37.stage ((_ : (ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → ℝ)) × ℝ) (fun ρ => ∃ y, ∀ (x : ρ.1.1.2), ρ.1.2 x ≤ ρ.1.2 y + ρ.2)
                                                (∃ y, ∀ (x : Obj.El K), ieval g x ≤ ieval g y + ε) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → ℝ)) (fun ρ => ℝ) q5 (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ =>
                                                ρ.2 → ℝ) (Arr K q5) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty K) g) ε) h (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q37.run i))⟩, q9
                                                (q37.run i)⟩, q11 (q37.run i)⟩) q38 q41 :); have q43 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.2) (fun ρ => Exists.choose ρ.2) _ K _ q42 (Rep.reidx (Rep.reidx q3 q8) q37) :);
                                                (Transfer.doneBase q37.stage _ q43 :) :); (Transfer.dischargeProof _ _ _ h _ q36 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q45 :) :);
                                                (Transfer.discharge _ _ (Arr K q5) _ _ q7 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q48 :)
                                              exact Transfer.doneClose _ _ q50))

theorem pickNear_spec {K : Obj} (g : K ⟶ᵢ ℝˢ) (ε : ℝˢ)
    (h : ∃ y, ∀ x, g x ≤ g y + ε) (x : K) :
    g x ≤ g (pickNear g ε h) + ε := by (suffices q0 : ∀ {K : Type u_1} (g : K → ℝ) (x : K) (ε : ℝ) (h : ∃ y, ∀ (x : K), g x ≤ g y + ε), g x ≤ g (Exists.choose (pickNear._proof_1 ⟨⟨⟨⟨PUnit.unit, K⟩, g⟩, ε⟩, h⟩)) + ε from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           let q4 := GermKit.U.standard (Type u_1)
                                           let q6 := fixed ℝ
                                           let q12 := Arr K q6
                                           let q52 := ieval g (pickNear g ε h)
                                           let q94 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → ℝ)) (fun ρ => ℝ) q6 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → ℝ) q12
                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty K) g) ε
                                           have q103 := fun (q53 : ShelfModel.Stage) => have q101 := (fun (q54 : ShelfModel.Sample → Type u_1) (q55 : Rep q53 K q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ =>
                                             Type u_1) q4 _ K _ q54 (@Transfer.Prog.models_empty q53) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => ℝ) q56
                                             (@Transfer.tr_std q53 Type ℝ) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :); have q100 := (fun (q59 : Reidx q53) (q60 : (i : ShelfModel.Sample) → q54
                                             (q59.run i) → ℝ) (q61 : Rep q59.stage g q60) => have q98 := (fun (q62 : ShelfModel.Sample → ℝ) (q63 : Rep q59.stage ε q62) => have q87 := (fun (q64 : Obj.El K) (q65 : Reidx q59.stage)
                                             (q66 : (i : ShelfModel.Sample) → q54 (q59.run (q65.run i))) (q67 : Rep q65.stage q64 q66) => have q79 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval g q64) ε :); have q85 := (fun (q68 : Obj.El K)
                                             (q69 : Reidx q65.stage) (q70 : (i : ShelfModel.Sample) → q54 (q59.run (q65.run (q69.run i)))) (q71 : Rep q69.stage q68 q70) => have q72 := (Rep.reidx (Rep.reidx (Rep.reidx q55 q59) q65) q69 :);
                                             have q73 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ K _ (fun i => q54 (q59.run (q65.run (q69.run i)))) (@Transfer.Prog.models_empty q69.stage) q72 :);
                                             have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => ℝ) q73 (@Transfer.tr_std q69.stage Type ℝ) :); have q75 := (Transfer.Prog.models_push _
                                             (fun ρ => ρ.1.2 → ρ.2) q12 _ g _ (fun i => q60 (q65.run (q69.run i))) q74 (Rep.reidx (Rep.reidx q61 q65) q69) :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
                                             ρ.1.1.2) K _ q68 _ q70 q75 q71 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K q6 g q68) _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (ieval g q68) _
                                             (fun i => q60 (q65.run (q69.run i)) (q70 i)) (@Transfer.Prog.models_empty q69.stage) q77 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K q6 g q64) _
                                             (@Transfer.Prog.models_push _ _ _ K _ q64 _ _ q75 (@Rep.reidx _ K _ q64 q66 q67 q69)) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (ieval g q64) _ (fun i => q60 (q65.run
                                             (q69.run i)) (q66 (q69.run i))) (@Transfer.Prog.models_empty q69.stage) q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ε _ (fun i => q62 (q65.run (q69.run i))) q81 (Rep.reidx
                                             (Rep.reidx q63 q65) q69) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (ieval g q64 + ε) _ (fun i => q60 (q65.run (q69.run i)) (q66 (q69.run i)) + q62 (q65.run (q69.run i))) q78
                                             (Transfer.Prog.rep_read _ _ _ _ _ q79 _ q82) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q83 :) :); (@Transfer.tr_all q65.stage K (fun i => q54 (q59.run (q65.run i))) (fun x =>
                                             ieval g x ≤ ieval g q64 + ε) (fun i x => q60 (q65.run i) x ≤ q60 (q65.run i) (q66 i) + q62 (q65.run i)) (Rep.reidx (Rep.reidx q55 q59) q65) q85 :) :); have q88 := (Transfer.tr_ex _ _ (fun y =>
                                             ∀ (x : Obj.El K), ieval g x ≤ ieval g y + ε) (fun i y => ∀ (x : q54 (q59.run i)), q60 i x ≤ q60 i y + q62 i) (Rep.reidx q55 q59) q87 :); have q97 := (fun (q89 : Reidx q59.stage)
                                             (q90 : ∀ (i : ShelfModel.Sample), ∃ y, ∀ (x : q54 (q59.run (q89.run i))), q60 (q89.run i) x ≤ q60 (q89.run i) y + q62 (q89.run i)) => have q91 := (Transfer.Prog.models_push _ (fun ρ =>
                                             Type u_1) q4 _ K _ (fun i => q54 (q59.run (q89.run i))) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx (Rep.reidx q55 q59) q89) :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
                                             ρ.2 → ℝ) q12 _ g _ (fun i => q60 (q89.run i)) q91 (Rep.reidx q61 q89) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ε _ (fun i => q62 (q89.run i)) q92 (Rep.reidx q63 q89) :);
                                             have q95 := (@Transfer.Prog.models_assumeProof q89.stage ((_ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → ℝ)) × ℝ) (fun ρ => ∃ y, ∀ (x : ρ.1.1.2), ρ.1.2 x ≤ ρ.1.2 y + ρ.2)
                                             (∃ y, ∀ (x : Obj.El K), ieval g x ≤ ieval g y + ε) q94 h (fun i => ⟨⟨⟨PUnit.unit, q54 (q59.run (q89.run i))⟩, q60 (q89.run i)⟩, q62 (q89.run i)⟩) q90 q93 :); have q96 := (Transfer.Prog.fits _
                                             (fun ρ => ρ.1.1.1.2) (fun ρ => Exists.choose ρ.2) _ K _ q95 (Rep.reidx (Rep.reidx q55 q59) q89) :); (Transfer.doneBase q89.stage _ q96 :) :); (Transfer.dischargeProof _ _ _ h _ q88 q97 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59.stage Type ℝ) q98 :) :); (Transfer.discharge _ _ q12 _ _ q58 q100 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 (Type (u_1 + 1)) (Type u_1)) q101 :)
                                           have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 K q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ K _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => ℝ) q5 (@Transfer.tr_std q1 Type ℝ) :);
                                             have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q120 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → ℝ) (q11 : Rep q9.stage g q10) =>
                                             have q118 := (fun (q13 : Reidx q9.stage) (q14 : (i : ShelfModel.Sample) → q2 (q9.run (q13.run i))) (q15 : Rep q13.stage x q14) => have q116 := (fun (q16 : ShelfModel.Sample → ℝ)
                                             (q17 : Rep q13.stage ε q16) => have q42 := (fun (q18 : Obj.El K) (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → q2 (q9.run (q13.run (q19.run i)))) (q21 : Rep q19.stage q18 q20) =>
                                             have q34 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval g q18) ε :); have q40 := (fun (q22 : Obj.El K) (q23 : Reidx q19.stage) (q24 : (i : ShelfModel.Sample) → q2 (q9.run (q13.run (q19.run
                                             (q23.run i))))) (q25 : Rep q23.stage q22 q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q13) q19) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                             Type u_1) q4 _ K _ (fun i => q2 (q9.run (q13.run (q19.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ q6 _ (fun i => ℝ) q27 (@Transfer.tr_std q23.stage Type ℝ) :); have q29 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q13) q19) q23 :);
                                             have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ g _ (fun i => q10 (q13.run (q19.run (q23.run i)))) q28 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                                             ρ.1.1.2) K _ q22 _ q24 q30 q25 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K q6 g q22) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (ieval g q22) _
                                             (fun i => q10 (q13.run (q19.run (q23.run i))) (q24 i)) (@Transfer.Prog.models_empty q23.stage) q32 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K q6 g q18) _
                                             (@Transfer.Prog.models_push _ _ _ K _ q18 _ _ q30 (@Rep.reidx _ K _ q18 q20 q21 q23)) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (ieval g q18) _ (fun i => q10 (q13.run
                                             (q19.run (q23.run i))) (q20 (q23.run i))) (@Transfer.Prog.models_empty q23.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ε _ (fun i => q16 (q19.run (q23.run i))) q36
                                             (Rep.reidx (Rep.reidx q17 q19) q23) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (ieval g q18 + ε) _ (fun i => q10 (q13.run (q19.run (q23.run i))) (q20 (q23.run i)) + q16
                                             (q19.run (q23.run i))) q33 (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q37) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q38 :) :); (@Transfer.tr_all q19.stage K (fun i => q2 (q9.run
                                             (q13.run (q19.run i)))) (fun x => ieval g x ≤ ieval g q18 + ε) (fun i x => q10 (q13.run (q19.run i)) x ≤ q10 (q13.run (q19.run i)) (q20 i) + q16 (q19.run i)) (Rep.reidx (Rep.reidx
                                             (Rep.reidx q3 q9) q13) q19) q40 :) :); have q43 := (Transfer.tr_ex _ _ (fun y => ∀ (x : Obj.El K), ieval g x ≤ ieval g y + ε) (fun i y => ∀ (x : q2 (q9.run (q13.run i))), q10 (q13.run i) x ≤ q10
                                             (q13.run i) y + q16 i) (Rep.reidx (Rep.reidx q3 q9) q13) q42 :); have q115 := (fun (q44 : Reidx q13.stage) (q45 : ∀ (i : ShelfModel.Sample), ∃ y, ∀ (x : q2 (q9.run (q13.run (q44.run i)))), q10
                                             (q13.run (q44.run i)) x ≤ q10 (q13.run (q44.run i)) y + q16 (q44.run i)) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ K _ (fun i => q2 (q9.run (q13.run (q44.run i))))
                                             (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q13) q44) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i =>
                                             ℝ) q46 (@Transfer.tr_std q44.stage Type ℝ) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ g _ (fun i => q10 (q13.run (q44.run i))) q47 (Rep.reidx
                                             (Rep.reidx q11 q13) q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) K _ x _ (fun i => q14 (q44.run i)) q48 (Rep.reidx q15 q44) :);
                                             have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K q6 g x) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (ieval g x) _ (fun i => q10 (q13.run (q44.run i))
                                             (q14 (q44.run i))) (@Transfer.Prog.models_empty q44.stage) q50 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q103) _
                                             (@Transfer.Prog.models_assumeProof _ _ _ _ q94 h _ q45 (@Transfer.Prog.models_push _ _ _ q6 _ ε _ _ (@Transfer.Prog.models_push _ _ _ q12 _ g _ _ q46 (Rep.reidx (Rep.reidx q11 q13) q44))
                                             (@Rep.reidx _ q6 _ ε q16 q17 q44))) :); have q105 := (@Transfer.Prog.models_push q44.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) K (Transfer.Prog.push
                                             ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type)
                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty K) q6) g) (pickNear g ε h) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q13.run (q44.run i)))⟩, ℝ⟩, q10 (q13.run (q44.run i))⟩)
                                             (fun (i : ShelfModel.Sample) => @Exists.choose (q2 (q9.run (q13.run (q44.run i)))) (fun y => ∀ (x : q2 (q9.run (q13.run (q44.run i)))), q10 (q13.run (q44.run i)) x ≤ q10 (q13.run
                                             (q44.run i)) y + q16 (q44.run i)) ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Real) fun
                                             (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Real) => Real) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
                                             (ρ : PUnit.{1}) => Type u_1) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) fun
                                             (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Real) => Real) => ∃ (y : ρ.1.1.2), ∀ (x : ρ.1.1.2), @LE.le Real Real.instLE (ρ.1.2 x) (@HAdd.hAdd Real Real Real
                                             (@instHAdd Real Real.instAdd) (ρ.1.2 y) ρ.2)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Real) (fun
                                             (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Real) => Real) (@Sigma.mk (@Sigma PUnit.{1} fun
                                             (ρ : PUnit.{1}) => Type u_1) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type u_1) PUnit.unit (q2 (@Reidx.run q1 q9
                                             (@Reidx.run (@Reidx.stage q1 q9) q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q9) q13) q44 i))))) (q10 (@Reidx.run (@Reidx.stage q1 q9) q13 (@Reidx.run (@Reidx.stage
                                             (@Reidx.stage q1 q9) q13) q44 i)))) (q16 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q9) q13) q44 i))) (q45 i)).2)) q48 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@ieval._proof_1 K q6 g (pickNear g ε h)) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q52 _ (fun (i : ShelfModel.Sample) => q10 (@Reidx.run (@Reidx.stage q1 q9) q13
                                             (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q9) q13) q44 i)) (@Exists.choose (q2 (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q13 (@Reidx.run (@Reidx.stage
                                             (@Reidx.stage q1 q9) q13) q44 i)))) (fun (y : q2 (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q9) q13) q44 i)))) => ∀ (x : q2
                                             (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q9) q13) q44 i)))), @LE.le Real Real.instLE (q10 (@Reidx.run (@Reidx.stage q1 q9) q13 (@Reidx.run
                                             (@Reidx.stage (@Reidx.stage q1 q9) q13) q44 i)) x) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (q10 (@Reidx.run (@Reidx.stage q1 q9) q13 (@Reidx.run (@Reidx.stage
                                             (@Reidx.stage q1 q9) q13) q44 i)) y) (q16 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q9) q13) q44 i)))) (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) fun
                                             (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                             Type u_1) => ρ.2 → Real) => Real) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Real) fun
                                             (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Real) => Real) =>
                                             ∃ (y : ρ.1.1.2), ∀ (x : ρ.1.1.2), @LE.le Real Real.instLE (ρ.1.2 x) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ρ.1.2 y) ρ.2)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
                                             (ρ : PUnit.{1}) => Type u_1) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Real) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) fun
                                             (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Real) => Real) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                             Type u_1) => ρ.2 → Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type u_1) PUnit.unit (q2 (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q13 (@Reidx.run (@Reidx.stage
                                             (@Reidx.stage q1 q9) q13) q44 i))))) (q10 (@Reidx.run (@Reidx.stage q1 q9) q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q9) q13) q44 i)))) (q16 (@Reidx.run (@Reidx.stage
                                             (@Reidx.stage q1 q9) q13) q44 i))) (q45 i)).2)) (@Transfer.Prog.models_empty q44.stage) q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ε _ (fun i => q16 (q44.run i)) q107
                                             (Rep.reidx q17 q44) :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q52 ε) _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _
                                             (q52 + ε) _ (fun (i : ShelfModel.Sample) => q10 (q13.run (q44.run i)) (Exists.choose (p := fun (y : q2 (q9.run (q13.run (q44.run i)))) => ∀ (x : q2 (q9.run (q13.run (q44.run i)))), q10 (q13.run
                                             (q44.run i)) x ≤ q10 (q13.run (q44.run i)) y + q16 (q44.run i)) (⟨Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → ℝ)) => ℝ) (Sigma.mk (β := fun
                                             (ρ : (_ : PUnit.{1}) × Type u_1) => ρ.2 → ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type u_1) PUnit.unit (q2 (q9.run (q13.run (q44.run i))))) (q10 (q13.run (q44.run i)))) (q16
                                             (q44.run i)), q45 i⟩ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → ℝ)) × ℝ // ∃ (y : ρ.1.1.2), ∀ (x : ρ.1.1.2), ρ.1.2 x ≤ HAdd.hAdd (α := ℝ) (ρ.1.2 y) ρ.2 }).2) + q16
                                             (q44.run i)) q51 q109 :); have q111 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q110 :); have q113 := (fun (q112 : ShelfModel.Sample) => q0 _ (q14 (q44.run q112)) _ (q45 q112) :);
                                             (Transfer.doneBase q44.stage _ (Transfer.finish _ _ q111 q113) :) :); (Transfer.dischargeProof _ _ _ h _ q43 q115 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                             (@Transfer.tr_std q13.stage Type ℝ) q116 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q9) q118 :) :); (Transfer.discharge _ _ q12 _ _ q8 q120 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q121 :)
                                           exact Transfer.doneClose _ _ q123); clear K g ε h x; intro K g x ε h); exact h.choose_spec x

theorem Legal.choose_max [∀ i, Nonempty (J i)] (hf : Legal f) (hJ : Legal J) :
    ∃ y : ∀ i, J i, Legal y ∧ ∀ i x, f i x ≤ f i (y i) := by
  obtain ⟨g,lg,h,rfl⟩ := hf.liftRes2 hJ
  obtain ⟨ε,p,t⟩ := G.exists_tiny
  have e i := nearMax_exists (g i) p (mod_bdd (h i))
  let y i := pickNear (g i) ε (e i)
  refine ⟨y,by exact fun (I_1 : Probe) => plot_fun fun (J_1 : Probe) (r : Obj.El (↑J_1 ⟶ᵢ ↑I_1)) (x : Obj.El ↑J_1 → Obj.El I) (a : Plot x) =>
                 Transfer.Prog.plot_read { ρ : (_ : (ρ : (_ : PUnit.{1}) × Type v) × (ρ.2 → ℝ)) × ℝ // ∃ (y : ρ.1.1.2), ∀ (x : ρ.1.1.2), ρ.1.2 x ≤ ρ.1.2 y + ρ.2 } (fun
                 (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Type v) × (ρ.2 → ℝ)) × ℝ // ∃ (y : ρ.1.1.2), ∀ (x : ρ.1.1.2), ρ.1.2 x ≤ ρ.1.2 y + ρ.2 }) => ρ.1.1.1.2) (fun
                 (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Type v) × (ρ.2 → ℝ)) × ℝ // ∃ (y : ρ.1.1.2), ∀ (x : ρ.1.1.2), ρ.1.2 x ≤ ρ.1.2 y + ρ.2 }) => Exists.choose ((fun
                 (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Type v) × (ρ.2 → ℝ)) × ℝ // ∃ (y : ρ.1.1.2), ∀ (x : ρ.1.1.2), ρ.1.2 x ≤ ρ.1.2 y + ρ.2 }) => ρ.2) ρ)) (Transfer.Prog.plot_assumeProof
                 ((_ : (ρ : (_ : PUnit.{1}) × Type v) × (ρ.2 → ℝ)) × ℝ) (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Type v) × (ρ.2 → ℝ)) × ℝ) => ∃ (y : ρ.1.1.2), ∀ (x : ρ.1.1.2), ρ.1.2 x ≤ ρ.1.2 y + ρ.2) (Transfer.Prog.plot_push
                 ((ρ : (_ : PUnit.{1}) × Type v) × (ρ.2 → ℝ)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type v) × (ρ.2 → ℝ)) => ℝ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type v) (fun (ρ : (_ : PUnit.{1}) × Type v) => ρ.2 → ℝ)
                 (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Type v) (legal_auto Transfer.Prog.empty J_1) (Plot.app (hJ J_1) ‹Plot x›)) (Plot.app (lg J_1) ‹Plot x›)) (legal_auto ε J_1))), fun i x => ?_⟩

  have a : g i x ≤ g i (y i) + ε := pickNear_spec ..
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ieval (g i) x
   let q3 := Scale.res G q2
   let q4 := ieval (g i) (y i)
   let q5 := Scale.res G q4
   have q6 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (h i (y i))
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   let q10 := Scale.R.val q5
   let q11 := q4 - q10
   have q12 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q11) (@Iff.refl _) q6
   let q14 := Scale.R.val q3
   let q15 := Tropic.Op.sub q8 q14 q10
   let q16 := q4 + ε
   let q17 := Tropic.Op.sub q8 q2 q16
   let q18 := q2 - q14
   let q19 : (Tropic.Basis q8) := { base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q9) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q10) fun h => q14))) (Tropic.fork q8 7
     (Tropic.fork q8 5 (fun h => q4) (Tropic.fork q8 6 (fun h => ε) fun h => q16)) (Tropic.fork q8 8 (fun h => q17) (Tropic.fork q8 9 (fun h => q2) fun h => q18))) }
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q19 2 q15 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 3 q10 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 4 q14 21 rfl rfl) (Tropic.Op.subRow q8 q14 q10)
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q19 5 q4 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 6 ε 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 7 q16 21 rfl rfl) (@Eq.refl (Hy ℝ) q16)
   have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q19 8 q17 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 7 q16 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 9 q2 21 rfl rfl) (Tropic.Op.subRow q8 q2 q16)
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q19 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 3 q10 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q4 21 rfl rfl) (Tropic.Op.subRow q8 q4 q10)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 q18 _ (@Tropic.spot_intro q8 q19 10 q18 21 rfl rfl) q14 _ (Tropic.spot_intro q8 q19 4 q14 21 rfl rfl) q2 _
     (Tropic.spot_intro q8 q19 9 q2 21 rfl rfl) (@Tropic.Op.subRow q8 q2 q14))) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
   let q31 := Tropic.Step.two q8
   have q47 := @Iff.mp _ (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q2 q16) a
   have q48 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q19 8 q17 21 rfl rfl) q47
   have q50 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (h i x)
   have q51 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q18) (@Iff.refl _) q50
   have q66 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q68 := fun (q1 : ¬q3 ≤ q5) => have q30 := (fun (q28 : Tropic.Good q8 false false q15) => have q29 := (@Iff.mpr _ (Tropic.Good q8 true true q15) (Tropic.Op.leSub q8 q14 q10) (Tropic.Step.of_zero _ _ true q28) :); (q1 (Iff.mpr
     (@RTrop.le G q3 q5) q29) :) :); have q37 := (fun (q34 : q14 = q10) => have q35 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q14 q10) q34) :); have q36 := (@Iff.mpr _ (Tropic.Good q8 true true q15)
     (Tropic.Op.leSub q8 q14 q10) q35 :); (q1 (Iff.mpr (@RTrop.le G q3 q5) q36) :) :); have q38 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q5) (Iff.mpr (@Iff.refl _) q37) :); have q40 := (fun (q33 : ¬Tropic.Cmp q8 (Scale.v G) q9 q15) =>
     @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q14 - q10)) (@Iff.refl _) q38 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q9 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 2 q15 21 rfl rfl)
     (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q44 := (fun (q27 : Tropic.Promo q8 true q15 ε) => have q32 := (Tropic.Step.cmp_link _ q31 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q27) q30 :); have q42 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q8 q19 2 q15 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 6 ε 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q27) q30
     (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 6 ε 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q9 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t) q32 _
     (Tropic.Mag.plus _ _ _ _ q41 _ q42) (@Tropic.checked q8 q19 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 6 ε 21 rfl rfl) q44 :);
     have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q45 :); have q54 := (fun (q49 : Tropic.Promo q8 false q15 q18) =>
     have q52 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q49) q30 :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 10 q18 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q9 21 rfl rfl) q51 q52 _
     (@Tropic.Mag.plus q8 q19 _ _ q41 _ (@Tropic.Mag.weak q8 q19 _ q31 q15 _ (Tropic.spot_intro q8 q19 2 q15 21 rfl rfl) q18 _ (Tropic.spot_intro q8 q19 10 q18 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q49) q30 (Tropic.Mag.twoMark q8
     (Scale.v G)))) (@Tropic.checked q8 q19 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :) :); have q55 := (Tropic.Lin.ofNotPromo q8 q19 q15 false q18 (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q8 q19 10 q18 21 rfl rfl) q54 :);
     have q61 := (fun (q59 : Tropic.Good q8 true true q15) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 q5) (@Iff.mpr _ _ (Tropic.Op.leSub q8 q14 q10) q59)) :); have q63 := (fun (q13 : ¬Tropic.Promo q8 true q15 q11) =>
     have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q11 21 rfl rfl) q13 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 10)) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q56 :);
     have q58 := (Tropic.Lin.plus q8 q19 true q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q48 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) q57 :);
     (Tropic.Lin.finish q8 q19 true q15 true (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q8 _ 2 q15 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot
     (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q58) 0 (@Tropic.checked q8 q19 _ 21 rfl rfl) q61 :) :);
     have q64 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63) :); have q65 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q8 q19 2 q15 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 0 q11 21 rfl rfl) q64 q30
     (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q9 21 rfl rfl) q12 (Tropic.Step.cmp_link _ q31 _ _ q64 q30) _
     (Tropic.Mag.plus _ _ _ _ q41 _ q65) q66 :); (Tropic.Mag.finish _ _ q67 :)
   exact Classical.byContradiction q68)

theorem Legal.choose_min [∀ i, Nonempty (J i)] (hf : Legal f) (hJ : Legal J) :
    ∃ y : ∀ i, J i, Legal y ∧ ∀ i x, f i (y i) ≤ f i x := by
  simpa using Legal.choose_max (f:=fun i j => -f i j) (by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (Scale.legal_neg J_2) (Plot.app (Plot.app (hf J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
    (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›)) hJ

end OAI.NumberTheory.RankCircuits.NSA
