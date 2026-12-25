-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Stable

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

abbrev Flip := Toss rounds
open scoped Classical

def choose (t) (p) (b : Bit) := if b = std false then left t p else rhs t p
theorem legal_choose : Legal choose := by unfold choose; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_2)
                                            (legal_auto Bit J_2)) ‹Plot x_2›) (legal_auto (std false) J_2)) (Plot.app (Plot.app (legal_left J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                            (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.app (legal_rhs J_2) (Plot.app
  (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))

theorem getRoad :
    ∃ R : fixed ℕ ⟶ᵢ Stream ⟶ᵢ Flip ⟶ᵢ Mask, ∀ t w b i,
      i ∈ R t w b ↔ i ∈ bulk ∨ ∃ j : Time, t ≤ hval j ∧ i ∈ choose (hval j) (w j) (b j) := by
  unfold choose left rhs
  (suffices q0 : ∀ (capture : ℕ), ∀ (x2 : ℕ), ∀ (x3 : ℕ), ∀ (x4 : Finset (Fin x3)), @Exists (ℕ → ((Fin capture) → @Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x2 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x2 (@OfNat.ofNat ℕ
     (nat_lit 1) One.toOfNat1)))) → (Fin capture → Bool) → Finset (Fin x3)) (fun (R : ℕ → ((Fin capture) → @Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x2 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x2 (@OfNat.ofNat ℕ
     (nat_lit 1) One.toOfNat1)))) → (Fin capture → Bool) → Finset (Fin x3)) => ∀ (t : ℕ), ∀ (w : (Fin capture) → @Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x2 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x2 (@OfNat.ofNat ℕ
     (nat_lit 1) One.toOfNat1)))), ∀ (b : Fin capture → Bool), ∀ (i : Fin x3), @Iff (i ∈ R t w b) (@Or (i ∈ x4) (@Exists (Fin capture) (fun (j : Fin capture) => @And (t ≤ j.val) (@Membership.mem (Fin x3) (Finset (Fin x3)) _ (@ite (Finset
     (Fin x3)) (b j = false) (Classical.propDecidable (b j = false)) ({i : Fin x3 | x2 + Nat.cast (nat_lit 2) * x2 * j.val ≤ i.val ∧ i.val < x2 + Nat.cast (nat_lit 2) * x2 * j.val + (w j).1.val})
     ({i : Fin x3 | x2 + Nat.cast (nat_lit 2) * x2 * j.val + x2 ≤ i.val ∧ i.val < x2 + Nat.cast (nat_lit 2) * x2 * j.val + x2 + (w j).2.val})) i))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := GermKit.U.standard Type
      let q17 := HFin rounds
      let q20 := short + 1
      let q34 := Arr Flip Mask
      let q37 := Arr Stream q34
      let q41 := Arr (fixed ℕ) q37
      let q135 := HFin q20
      let q154 := 2 * short
      have q225 := fun (q1 : ShelfModel.Stage) => have q223 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q221 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 short q4) => have q219 := (fun
        (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 cols q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q11 :);
        have q217 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Finset (Fin (q6 (q13.run i)))) (q15 : Rep q13.stage bulk q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℕ) _ (fun i => ℕ)
        (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type ℕ) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q17 _ (fun i => Fin (q2 (q13.run i))) (@Transfer.Prog.models_empty q13.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q2 q3 q13))) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat short 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q4 q5 q13))
        (@Transfer.tr_std _ ℕ _)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => q4 (q13.run i) + 1) (@Transfer.Prog.models_empty q13.stage) q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Size _ (fun i => Fin (q4 (q13.run i) + 1)) (@Transfer.Prog.models_empty q13.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ Size _ (fun i => Fin (q4 (q13.run i) + 1)) q23 q22 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Pair _ (fun i => Fin (q4
        (q13.run i) + 1) × Fin (q4 (q13.run i) + 1)) q18 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Stream _ (fun i => Fin (q2
        (q13.run i)) → Fin (q4 (q13.run i) + 1) × Fin (q4 (q13.run i) + 1)) (@Transfer.Prog.models_empty q13.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Flip _ (fun i => Fin (q2 (q13.run i)) → Bool)
        (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q18 (@Transfer.tr_std _ Type Bool))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _
        (fun i => Fin (q6 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage)
        (@Rep.reidx q1 _ _ _ q6 q7 q13))) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Mask _ (fun i => Finset (Fin (q6
        (q13.run i)))) q29 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q34 _ (fun i => (Fin (q2 (q13.run i)) → Bool) → Finset (Fin (q6
        (q13.run i)))) q28 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q37 _ (fun i => (Fin (q2 (q13.run i)) → Fin (q4
        (q13.run i) + 1) × Fin (q4 (q13.run i) + 1)) → (Fin (q2 (q13.run i)) → Bool) → Finset (Fin (q6 (q13.run i)))) q16 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q211 := (fun
        (q40 : NSA.Obj.El q41) (q42 : Reidx q13.stage) (q43 : (i : ShelfModel.Sample) → ℕ → (Fin (q2 (q13.run (q42.run i))) → Fin (q4 (q13.run (q42.run i)) + 1) × Fin (q4 (q13.run (q42.run i)) + 1)) → (Fin (q2 (q13.run
        (q42.run i))) → Bool) → Finset (Fin (q6 (q13.run (q42.run i))))) (q44 : Rep q42.stage q40 q43) => have q209 := (fun (q45 : NSA.Obj.El (fixed ℕ)) (q46 : Reidx q42.stage) (q47 : ShelfModel.Sample → ℕ) (q48 : Rep q46.stage q45 q47) =>
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q13.run (q42.run (q46.run i)))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q42) q46) :);
        have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q17 _ (fun i => Fin (q2 (q13.run (q42.run (q46.run i)))))
        (@Transfer.Prog.models_empty q46.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ (fun i => q4 (q13.run (q42.run (q46.run i)))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q5 q13) q42) q46) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q52 (@Transfer.tr_std q46.stage ℕ 1) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat short 1) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => q4 (q13.run (q42.run (q46.run i))) + 1) (@Transfer.Prog.models_empty q46.stage) q54 :);
        have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Size _ (fun i => Fin (q4 (q13.run (q42.run (q46.run i))) + 1))
        (@Transfer.Prog.models_empty q46.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Size _ (fun i => Fin (q4 (q13.run (q42.run (q46.run i))) + 1)) q57 q56 :); have q59 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Pair _ (fun i => Fin (q4 (q13.run (q42.run (q46.run i))) + 1) × Fin (q4 (q13.run (q42.run (q46.run i))) + 1)) q51 q59 :);
        have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q207 := (fun (q62 : NSA.Obj.El Stream) (q63 : Reidx q46.stage) (q64 : (i : ShelfModel.Sample) → Fin (q2 (q13.run (q42.run (q46.run
        (q63.run i))))) → Fin (q4 (q13.run (q42.run (q46.run (q63.run i)))) + 1) × Fin (q4 (q13.run (q42.run (q46.run (q63.run i)))) + 1)) (q65 : Rep q63.stage q62 q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q17 _
        (fun i => Fin (q2 (q13.run (q42.run (q46.run (q63.run i)))))) (@Transfer.Prog.models_empty q63.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q63.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q42) q46) q63))) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q66
        (@Transfer.tr_std q63.stage Type Bool) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :); have q73 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q42) q46) q63 :); have q205 := (fun
        (q69 : NSA.Obj.El Flip) (q70 : Reidx q63.stage) (q71 : (i : ShelfModel.Sample) → Fin (q2 (q13.run (q42.run (q46.run (q63.run (q70.run i)))))) → Bool) (q72 : Rep q70.stage q69 q71) => have q74 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q6 (q13.run (q42.run (q46.run (q63.run (q70.run i)))))) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx q73 q70) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q74 :); have q81 := (@ieval._proof_1 Flip Mask (ieval (ieval q40 q45) q62) q69 :); have q116 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q14 q15 q42) q46) q63) q70 :); have q203 := (fun
        (q76 : NSA.Obj.El Col) (q77 : Reidx q70.stage) (q78 : (i : ShelfModel.Sample) → Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))))) (q79 : Rep q77.stage q76 q78) => have q80 := (Transfer.Prog.models_push _
        (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))))) (@Transfer.Prog.models_empty q77.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q77.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q73 q70) q77))) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q13.run (q42.run (q46.run
        (q63.run (q70.run (q77.run i))))))) (@Transfer.Prog.models_empty q77.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q42) q46) q63) q70) q77) :);
        have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q17 _ (fun i => Fin (q2 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i))))))))
        (@Transfer.Prog.models_empty q77.stage) q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q84 (@Transfer.tr_std q77.stage Type Bool) :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Flip _ (fun i => Fin (q2 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i))))))) → Bool) (@Transfer.Prog.models_empty q77.stage) q86 :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Mask _ (fun i => Finset (Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i))))))))) q87 (@Transfer.Prog.rep_readType _ _ _ _ _ q80) :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ (fun i => q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i))))))) (@Transfer.Prog.models_empty q77.stage) (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q42) q46) q63) q70) q77) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q89
        (@Transfer.tr_std q77.stage ℕ 1) :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => q4 (q13.run
        (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) + 1) (@Transfer.Prog.models_empty q77.stage) q91 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ Size _ (fun i => Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) + 1)) (@Transfer.Prog.models_empty q77.stage) q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Size _ (fun i =>
        Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) + 1)) q94 q93 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ Pair _ (fun i => Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) + 1) × Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) + 1)) q84 q96 :);
        have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Stream _ (fun i => Fin (q2 (q13.run (q42.run (q46.run (q63.run (q70.run
        (q77.run i))))))) → Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) + 1) × Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) + 1)) (@Transfer.Prog.models_empty q77.stage) q98 :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q34 _ (fun i => (Fin (q2 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i))))))) → Bool) → Finset (Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run
        (q77.run i))))))))) q99 (@Transfer.Prog.rep_readType _ _ _ _ _ q88) :); have q101 := (Rep.reidx (@Rep.reidx _ q41 _ q40 _ (@Rep.reidx _ q41 _ q40 _ (@Rep.reidx _ q41 _ q40 q43 q44 q46) q63) q70) q77 :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q77.stage) (@Transfer.tr_std q77.stage Type ℕ) :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ q37 _ (fun i => (Fin (q2 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i))))))) → Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) + 1) × Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run
        (q77.run i)))))) + 1)) → (Fin (q2 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i))))))) → Bool) → Finset (Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i))))))))) q102
        (@Transfer.Prog.rep_readType _ _ _ _ _ q100) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q41 _ q40 _ (fun i => q43 (q46.run (q63.run (q70.run (q77.run i))))) q103 q101 :); have q105 := (Rep.reidx (Rep.reidx
        (Rep.reidx q48 q63) q70) q77 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q45 _ (fun i => q47 (q63.run (q70.run (q77.run i)))) q104 q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 (fixed ℕ) q37 q40 q45) _ q106 :); have q108 := (@Transfer.Prog.models_push q77.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q37 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Stream) q34) (ieval q40 q45) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i))))))) → Fin (q4 (q13.run (q42.run (q46.run
        (q63.run (q70.run (q77.run i)))))) + 1) × Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) + 1)⟩, (Fin (q2 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i))))))) → Bool) → Finset (Fin (q6 (q13.run
        (q42.run (q46.run (q63.run (q70.run (q77.run i))))))))⟩) (fun i => q43 (q46.run (q63.run (q70.run (q77.run i)))) (q47 (q63.run (q70.run (q77.run i))))) q100 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Stream _ q62 _ (fun i => q64 (q70.run (q77.run i))) q108 (@Rep.reidx _ _ _ q62 _ (@Rep.reidx _ _ _ q62 q64 q65 q70) q77) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Stream q34
        (ieval q40 q45) q62) _ q109 :); have q111 := (@Transfer.Prog.models_push q77.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q34 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Flip) Mask) (ieval (ieval q40 q45) q62) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i))))))) → Bool⟩, Finset (Fin (q6
        (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i))))))))⟩) (fun i => q43 (q46.run (q63.run (q70.run (q77.run i)))) (q47 (q63.run (q70.run (q77.run i)))) (q64 (q70.run (q77.run i)))) q88 q110 :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Flip _ q69 _ (fun i => q71 (q77.run i)) q111 (@Rep.reidx _ _ _ q69 q71 q72 q77) :); have q113 := (@Transfer.Prog.models_push q77.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Col) (ieval (ieval (ieval q40 q45) q62) q69) (fun i => ⟨PUnit.unit, Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run
        (q77.run i)))))))⟩) (fun i => q43 (q46.run (q63.run (q70.run (q77.run i)))) (q47 (q63.run (q70.run (q77.run i)))) (q64 (q70.run (q77.run i))) (q71 (q77.run i))) q80 (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q112) :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q76 _ q78 q113 q79 :); have q115 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q114 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
        (HFinset Col) _ bulk _ (fun i => q14 (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) q80 (Rep.reidx q116 q77) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q76 _ q78 q117 q79 :);
        have q119 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q118 :); have q200 : (∀ (q120 : NSA.Obj.El Time), ∀ (q121 : Reidx q77.stage), ∀ (q122 : (i : ShelfModel.Sample) → Fin (q2 (q13.run (q42.run (q46.run (q63.run
                                                                                        (q70.run (q77.run (q121.run i))))))))), (Rep q121.stage q120 q122) → @Transfer.Tr q121.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℕ) × ℕ)
                                                                                        (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push Unit (fun ρ => ℕ)
                                                                                        (fixed ℕ) Transfer.Prog.empty q45) (hval q120)) ∧ Transfer.Prog.readProp ((ρ : (ρ : (_ : Unit) × Type) × Finset ρ.snd) × ρ.fst.snd) (fun ρ =>
                                                                                        ρ.snd ∈ ρ.fst.snd) (Transfer.Prog.push ((ρ : (_ : Unit) × Type) × Finset ρ.snd) (fun ρ => ρ.fst.snd) Col (Transfer.Prog.push ((_ : Unit) × Type)
                                                                                        (fun ρ => Finset ρ.snd) (HFinset Col) (Transfer.Prog.push Unit (fun ρ => Type) q8 Transfer.Prog.empty Col) (if ieval q69 q120 = std false then span (off
                                                                                        (hval q120)) (off (hval q120) + hval (ifst (ieval q62 q120))) else span (off (hval q120) + short) (off (hval q120) + short + hval (isnd
                                                                                        (ieval q62 q120))))) q76)) (fun (i : ShelfModel.Sample) => @And (@LE.le ℕ _ (@Sigma.snd Unit (fun ρ => ℕ) (@Sigma.fst ((_ : Unit) × ℕ) (fun ρ => ℕ)
                                                                                        (⟨⟨(), q47 (q63.run (q70.run (q77.run (q121.run i))))⟩, (q122 i).val⟩))) (@Sigma.snd ((_ : Unit) × ℕ) (fun ρ => ℕ) (⟨⟨(), q47 (q63.run (q70.run (q77.run
                                                                                        (q121.run i))))⟩, (q122 i).val⟩))) (@Membership.mem (@Sigma.snd Unit (fun ρ => Type) (@Sigma.fst ((_ : Unit) × Type) (fun ρ => Finset ρ.snd) (@Sigma.fst
                                                                                        ((ρ : (_ : Unit) × Type) × Finset ρ.snd) (fun ρ => ρ.fst.snd) (@Sigma.mk ((ρ : (_ : Unit) × Type) × Finset ρ.snd) (fun ρ => ρ.fst.snd) (@Sigma.mk
                                                                                        ((_ : Unit) × Type) (fun ρ => Finset ρ.snd) (⟨(), Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))))⟩) (@ite (Finset (Fin
                                                                                        (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i)))))))))) (q71 (q77.run (q121.run i)) (q122 i) = false) (Classical.propDecidable
                                                                                        (q71 (q77.run (q121.run i)) (q122 i) = false)) ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4
                                                                                                                                           (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
                                                                                                                                           (q121.run i))))))) * (q122 i).val ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run (q46.run (q63.run
                                                                                                                                           (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run
                                                                                                                                           (q77.run (q121.run i))))))) * (q122 i).val + (q64 (q70.run (q77.run (q121.run i))) (q122 i)).1.val})
                                                                                        ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run
                                                                                            (q77.run (q121.run i))))))) * (q122 i).val + q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) ≤ i_1.val ∧ i_1.val < q4
                                                                                            (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
                                                                                            (q121.run i))))))) * (q122 i).val + q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + (q64 (q70.run (q77.run
                                                                                            (q121.run i))) (q122 i)).2.val}))) (q78 (q121.run i)))))) (@Finset (@Sigma.snd Unit (fun ρ => Type) (@Sigma.fst ((_ : Unit) × Type) (fun ρ =>
                                                                                        Finset ρ.snd) (@Sigma.fst ((ρ : (_ : Unit) × Type) × Finset ρ.snd) (fun ρ => ρ.fst.snd) (@Sigma.mk ((ρ : (_ : Unit) × Type) × Finset ρ.snd) (fun ρ =>
                                                                                        ρ.fst.snd) (@Sigma.mk ((_ : Unit) × Type) (fun ρ => Finset ρ.snd) (⟨(), Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
                                                                                        (q121.run i))))))))⟩) (@ite (Finset (Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i)))))))))) (q71 (q77.run (q121.run i))
                                                                                        (q122 i) = false) (Classical.propDecidable (q71 (q77.run (q121.run i)) (q122 i) = false))
                                                                                        ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run
                                                                                            (q77.run (q121.run i))))))) * (q122 i).val ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
                                                                                            (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val + (q64 (q70.run
                                                                                            (q77.run (q121.run i))) (q122 i)).1.val}) ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4
                                                                                                                                          (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val + q4 (q13.run
                                                                                                                                          (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) ≤ i_1.val ∧ i_1.val < q4 (q13.run
                                                                                                                                          (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run
                                                                                                                                          (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val + q4 (q13.run (q42.run (q46.run
                                                                                                                                          (q63.run (q70.run (q77.run (q121.run i))))))) + (q64 (q70.run (q77.run (q121.run i)))
                                                                                                                                          (q122 i)).2.val}))) (q78 (q121.run i))))))) _ (@Sigma.snd ((_ : Unit) × Type) (fun ρ => Finset ρ.snd)
                                                                                        (@Sigma.fst ((ρ : (_ : Unit) × Type) × Finset ρ.snd) (fun ρ => ρ.fst.snd) (@Sigma.mk ((ρ : (_ : Unit) × Type) × Finset ρ.snd) (fun ρ => ρ.fst.snd)
                                                                                        (@Sigma.mk ((_ : Unit) × Type) (fun ρ => Finset ρ.snd) (⟨(), Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))))⟩) (@ite
                                                                                        (Finset (Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i)))))))))) (q71 (q77.run (q121.run i)) (q122 i) = false)
                                                                                        (Classical.propDecidable (q71 (q77.run (q121.run i)) (q122 i) = false))
                                                                                        ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run
                                                                                            (q77.run (q121.run i))))))) * (q122 i).val ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
                                                                                            (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val + (q64 (q70.run
                                                                                            (q77.run (q121.run i))) (q122 i)).1.val}) ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4
                                                                                                                                          (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val + q4 (q13.run
                                                                                                                                          (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) ≤ i_1.val ∧ i_1.val < q4 (q13.run
                                                                                                                                          (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run
                                                                                                                                          (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val + q4 (q13.run (q42.run (q46.run
                                                                                                                                          (q63.run (q70.run (q77.run (q121.run i))))))) + (q64 (q70.run (q77.run (q121.run i)))
                                                                                                                                          (q122 i)).2.val}))) (q78 (q121.run i))))) (@Sigma.snd ((ρ : (_ : Unit) × Type) × Finset ρ.snd)
                                                                                        (fun ρ => ρ.fst.snd) (@Sigma.mk ((ρ : (_ : Unit) × Type) × Finset ρ.snd) (fun ρ => ρ.fst.snd) (@Sigma.mk ((_ : Unit) × Type) (fun ρ => Finset ρ.snd)
                                                                                        (⟨(), Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))))⟩) (@ite (Finset (Fin (q6 (q13.run (q42.run (q46.run (q63.run
                                                                                        (q70.run (q77.run (q121.run i)))))))))) (q71 (q77.run (q121.run i)) (q122 i) = false) (Classical.propDecidable (q71 (q77.run (q121.run i))
                                                                                        (q122 i) = false)) ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run
                                                                                                               (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run (q46.run (q63.run
                                                                                                               (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
                                                                                                               (q121.run i))))))) * (q122 i).val + (q64 (q70.run (q77.run (q121.run i))) (q122 i)).1.val})
                                                                                        ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run
                                                                                            (q77.run (q121.run i))))))) * (q122 i).val + q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) ≤ i_1.val ∧ i_1.val < q4
                                                                                            (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
                                                                                            (q121.run i))))))) * (q122 i).val + q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + (q64 (q70.run (q77.run
                                                                                            (q121.run i))) (q122 i)).2.val}))) (q78 (q121.run i))))))) := (fun (q120 : NSA.Obj.El Time) (q121 : Reidx q77.stage)
        (q122 : (i : ShelfModel.Sample) → Fin (q2 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))))) (q123 : Rep q121.stage q120 q122) => have q124 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q42) q46) q63) q70) q77) q121 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q13.run (q42.run (q46.run (q63.run (q70.run
        (q77.run (q121.run i)))))))) (@Transfer.Prog.models_empty q121.stage) q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q17 _ q120 _ q122 q125 q123 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 rounds q120) _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q45 _ (fun i => q47 (q63.run (q70.run (q77.run (q121.run i))))) (@Transfer.Prog.models_empty q121.stage)
        (Rep.reidx q105 q121) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q120) _ (fun i => (q122 i).val) q128 q127 :); have q130 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q129 :);
        have q131 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i)))))))) (@Transfer.Prog.models_empty q121.stage) (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q73 q70) q77) q121) :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q13.run
        (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))))) (@Transfer.Prog.models_empty q121.stage) q132 :); let q134 := (off (hval q120) :); let q136 := (ieval q62 q120 :); let q137 := (ifst q136 :);
        let q138 := (q134 + hval q137 :); let q139 := (span q134 q138 :); let q140 := (q134 + short :); let q141 := (isnd q136 :); let q142 := (q140 + hval q141 :); let q143 := (span q140 q142 :); have q144 := (@icond._proof_1 Mask
        (truthData (ieval q69 q120 = std false)) q139 q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q17 _ (fun i => Fin (q2 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i)))))))))
        (@Transfer.Prog.models_empty q121.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q125) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q145 (@Transfer.tr_std q121.stage Type Bool) :);
        have q147 := (Rep.reidx (@Rep.reidx _ _ _ q69 q71 q72 q77) q121 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q17 Bit) _ q69 _ (fun i => q71 (q77.run (q121.run i))) q146 q147 :);
        have q149 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q17 _ q120 _ q122 q148 q123 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q17 Bit q69 q120) _ q149 :); have q151 := (Transfer.tr_eq _ _
        (ieval q69 q120) _ _ _ q150 (@Transfer.tr_std q121.stage Bool false) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Mask _ (fun i => Finset (Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
        (q121.run i)))))))))) (@Transfer.Prog.models_empty q121.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q133) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (ieval q69 q120 = std false)) _
        (fun i => q71 (q77.run (q121.run i)) (q122 i) = false) q152 (Transfer.rep_truthData _ _ q151) :); have q155 := (@instAddHy._proof_1 ℕ instAddNat short (q154 * hval q120) :); have q156 := (Rep.reidx (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q42) q46) q63) q70) q77) q121 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ (fun i => q4 (q13.run (q42.run
        (q46.run (q63.run (q70.run (q77.run (q121.run i)))))))) (@Transfer.Prog.models_empty q121.stage) q156 :); have q158 := (@instMulHy._proof_1 ℕ instMulNat q154 (hval q120) :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat 2 short) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q121.stage) (@Transfer.tr_std _ ℕ _)) q156) :);
        have q160 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q154 _ (fun i => Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i)))))))) (@Transfer.Prog.models_empty q121.stage) q159 :);
        have q161 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q120) _ (fun i => (q122 i).val) q160 q127 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q154 * hval q120) _ (fun i => Nat.cast 2 * q4
        (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val) q157 (Transfer.Prog.rep_read _ _ _ _ _ q158 _ q161) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q134 _ (fun i => q4
        (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val) q131
        (Transfer.Prog.rep_read _ _ _ _ _ q155 _ q162) :); have q164 := (@instAddHy._proof_1 ℕ instAddNat q134 (hval q137) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => q4 (q13.run (q42.run (q46.run
        (q63.run (q70.run (q77.run (q121.run i))))))) + 1) (@Transfer.Prog.models_empty q121.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q157
        (@Transfer.tr_std _ ℕ _))) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Size _ (fun i => Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + 1))
        (@Transfer.Prog.models_empty q121.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q165) :); have q167 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q165 :); have q168 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ Size _ (fun i => Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + 1)) q166 q167 :); have q169 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q168 :);
        have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Pair _ (fun i => Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + 1) × Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
        (q121.run i))))))) + 1)) q145 q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q17 Pair) _ q62 _ (fun i => q64 (q70.run (q77.run (q121.run i)))) q170 (@Rep.reidx _ _ _ q62 _ (@Rep.reidx _ _ _ q62 _
        (@Rep.reidx _ _ _ q62 q64 q65 q70) q77) q121) :); have q172 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q17 _ q120 _ q122 q171 q123 :); have q173 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q17 Pair q62 q120) _ q172 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q135 _ (fun i => Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + 1))
        (@Transfer.Prog.models_empty q121.stage) q167 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Size _ (fun i => Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + 1)) q174 q167 :);
        have q176 := (@Transfer.Prog.models_push q121.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj q135 Size) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q135) Size) q136 (fun i => ⟨⟨PUnit.unit, Fin (q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + 1)⟩, Fin (q4 (q13.run (q42.run (q46.run
        (q63.run (q70.run (q77.run (q121.run i))))))) + 1)⟩) (fun i => q64 (q70.run (q77.run (q121.run i))) (q122 i)) q175 q173 :); have q177 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q135 Size q136) _ q176 :);
        have q178 := (@Transfer.Prog.models_push q121.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q135 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q20) q137 (fun i => ⟨PUnit.unit, q4 (q13.run (q42.run
        (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + 1⟩) (fun i => (q64 (q70.run (q77.run (q121.run i))) (q122 i)).1) q165 q177 :); have q179 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q20 q137) _ q178 :);
        have q180 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q134 _ (fun i => q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
        (q121.run i))))))) * (q122 i).val) (@Transfer.Prog.models_empty q121.stage) (Transfer.Prog.rep_read _ _ _ _ _ q155 _ q162) :); have q181 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q137) _ (fun i => (q64 (q70.run
        (q77.run (q121.run i))) (q122 i)).1.val) q180 q179 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q138 _ (fun i => q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4
        (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val + (q64 (q70.run (q77.run (q121.run i))) (q122 i)).1.val) q163 (Transfer.Prog.rep_read _ _ _ _ _ q164 _ q181) :);
        have q183 := (Transfer.Prog.rep_read _ _ _ _ _ (span._proof_1 q134 q138) _ q182 :); have q184 := (@Transfer.Prog.models_push ((q121.stage : ShelfModel.Stage) :) ((_ : (_ : PUnit.{1}) × Type) × Prop) (((fun ρ =>
        ρ.1.2) : ((_ : (_ : PUnit.{1}) × Type) × Prop → Type)) :) ((Mask : Obj) :) (((Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Mask)
        (truthData (ieval q69 q120 = std false))) : (Transfer.Prog.Env ((_ : (_ : PUnit.{1}) × Type) × Prop))) :) ((q139 : (NSA.Obj.El Mask)) :) (((fun i => ⟨⟨PUnit.unit, Finset (Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
        (q121.run i)))))))))⟩, q71 (q77.run (q121.run i)) (q122 i) = false⟩) : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Prop)) :) (((fun i =>
        {i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run
           (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val + (q64 (q70.run (q77.run (q121.run i)))
           (q122 i)).1.val}) : ((i : ShelfModel.Sample) → Finset (Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))))))) :) q153 q183 :); have q185 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat q134 short) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q180 q156) :); have q186 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q140 _ (fun i => q4 (q13.run (q42.run (q46.run (q63.run
        (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val + q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
        (q121.run i)))))))) q131 q185 :); have q187 := (@instAddHy._proof_1 ℕ instAddNat q140 (hval q141) :); have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Size q135 q136) _ (@Transfer.Prog.models_push _ _ _ _ _ q136 _ _
        (@Transfer.Prog.models_push _ _ _ q8 _ q135 _ _ q166 q167) q173) :); have q189 := (@Transfer.Prog.models_push q121.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q135 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty q20) q141 (fun i => ⟨PUnit.unit, q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + 1⟩) (fun i => (q64 (q70.run (q77.run (q121.run i))) (q122 i)).2) q165 q188 :);
        have q190 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q20 q141) _ q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q140 _ (fun i => q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
        (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val + q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))))
        (@Transfer.Prog.models_empty q121.stage) q185 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q141) _ (fun i => (q64 (q70.run (q77.run (q121.run i))) (q122 i)).2.val) q191 q190 :);
        have q193 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q142 _ (fun i => q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
        (q121.run i))))))) * (q122 i).val + q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + (q64 (q70.run (q77.run (q121.run i))) (q122 i)).2.val) q186 (Transfer.Prog.rep_read _ _ _ _ _ q187 _ q192) :);
        have q194 := (Transfer.Prog.rep_read _ _ _ _ _ (span._proof_1 q140 q142) _ q193 :); have q195 := (@Transfer.Prog.models_push ((q121.stage : ShelfModel.Stage) :) ((ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2) (((fun ρ =>
        ρ.1.1.2) : ((ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2 → Type)) :) ((Mask : Obj) :) (((Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun ρ => ρ.1.2) Mask (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Mask) (truthData (ieval q69 q120 = std false))) q139) : (Transfer.Prog.Env ((ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2))) :)
        ((q143 : (NSA.Obj.El Mask)) :) (((fun (i : ShelfModel.Sample) => @Sigma.mk.{1, 0} (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Prop) (fun
        (ρ : @Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Prop) => ρ.1.2) (@Sigma.mk.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun
        (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Prop) (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit.{1} (Finset.{0} (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i))))))))))) (@Eq.{1} Bool (q71 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)) (q122 i)) false)) (@Finset.filter.{0} (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i))))))))) (fun (i_1 : Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i))))))))) => And (@LE.le.{0} Nat instLENat
        (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (@HMul.hMul.{0, 0, 0} Nat Nat Nat
        (@instHMul.{0} Nat instMulNat) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)) (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))))
        (@Fin.val (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (q122 i)))) (@Fin.val (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) i_1)) (@LT.lt.{0} Nat instLTNat (@Fin.val (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) i_1)
        (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i))))))))
        (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)) (q4 (@Reidx.run q1 q13 (@Reidx.run
        (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i))))))))) (@Fin.val (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (q122 i)))) (@Fin.val
        (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (@OfNat.ofNat.{0} Nat (nat_lit 1)
        (@One.toOfNat1.{0} Nat Nat.instOne))) (@Prod.fst.{0, 0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i))))))))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne)))) (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i))))))))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne)))) (q64 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i))) (q122 i))))))) (fun (a : Fin (q6
        (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i))))))))) => @instDecidableAnd (@LE.le.{0} Nat instLENat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (q4 (@Reidx.run q1 q13
        (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
        (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)) (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i))))))))) (@Fin.val (q2 (@Reidx.run q1 q13
        (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (q122 i)))) (@Fin.val (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) a)) (@LT.lt.{0} Nat instLTNat (@Fin.val
        (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) a) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
        (@instHAdd.{0} Nat instAddNat) (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (@HMul.hMul.{0, 0, 0} Nat Nat Nat
        (@instHMul.{0} Nat instMulNat) (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)) (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i))))))))) (@Fin.val (q2 (@Reidx.run q1 q13
        (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (q122 i)))) (@Fin.val (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne))) (@Prod.fst.{0, 0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (q4
        (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne)))) (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne)))) (q64 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i))) (q122 i)))))) (Nat.decLe (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (q4 (@Reidx.run q1 q13 (@Reidx.run
        (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
        (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)) (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i))))))))) (@Fin.val (q2 (@Reidx.run q1 q13
        (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (q122 i)))) (@Fin.val (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) a)) (Nat.decLt (@Fin.val (q6
        (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) a) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (q4
        (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
        (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)) (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i))))))))) (@Fin.val (q2 (@Reidx.run q1 q13
        (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (q122 i)))) (@Fin.val (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne))) (@Prod.fst.{0, 0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (q4
        (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne)))) (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (q4 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne)))) (q64 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i))) (q122 i))))))) (@Finset.univ.{0} (Fin (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))))
        (Fin.fintype (q6 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q42) q46 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q42) q46) q63) q70) q77) q121 i)))))))))))) : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2)) :) (((fun i =>
        {i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val + q4 (q13.run (q42.run (q46.run (q63.run
           (q70.run (q77.run (q121.run i))))))) ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
           (q121.run i))))))) * (q122 i).val + q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + (q64 (q70.run (q77.run (q121.run i))) (q122 i)).2.val}) : ((i : ShelfModel.Sample) → Finset (Fin (q6 (q13.run
        (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))))))) :) q184 q194 :); have q196 := (Transfer.rep_rewrite _ _ _ (@ite_internal _ _ _ _ _) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q144 _ q195) :);
        have q197 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Col) _ (if ieval q69 q120 = std false then q139 else q143) _ (fun (i : ShelfModel.Sample) => @ite (Finset (Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run
        (q77.run (q121.run i)))))))))) (q71 (q77.run (q121.run i)) (q122 i) = false) (Classical.propDecidable (q71 (q77.run (q121.run i)) (q122 i) = false))
        ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run
            (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val + (q64 (q70.run (q77.run (q121.run i))) (q122 i)).1.val})
        ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) * (q122 i).val + q4 (q13.run (q42.run (q46.run (q63.run
            (q70.run (q77.run (q121.run i))))))) ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run
            (q121.run i))))))) * (q122 i).val + q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run (q121.run i))))))) + (q64 (q70.run (q77.run (q121.run i))) (q122 i)).2.val})) q133 q196 :); have q198 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) Col _ q76 _ (fun i => q78 (q121.run i)) q197 (@Rep.reidx _ _ _ q76 q78 q79 q121) :); have q199 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q198 :); (Transfer.tr_and _ _ _ _ q130 q199 :) :);
        have q201 := (@Transfer.tr_ex q77.stage Time (fun i => Fin (q2 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))))) (fun j => q45 ≤ hval j ∧ q76 ∈ if ieval q69 j = std false then span (off (hval j)) (off (hval j) + hval
        (ifst (ieval q62 j))) else span (off (hval j) + short) (off (hval j) + short + hval (isnd (ieval q62 j)))) (fun (i : ShelfModel.Sample) => fun (j : Fin (q2 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))))) => @And (q47
        (q63.run (q70.run (q77.run i))) ≤ j.val) (@Membership.mem (Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))))) (Finset (Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i))))))))) _ (@ite (Finset
        (Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i))))))))) (q71 (q77.run i) j = false) (Classical.propDecidable (q71 (q77.run i) j = false))
        ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) * j.val ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run (q46.run (q63.run (q70.run
            (q77.run i)))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) * j.val + (q64 (q70.run (q77.run i)) j).1.val})
        ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) * j.val + q4 (q13.run (q42.run (q46.run (q63.run (q70.run
            (q77.run i)))))) ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run (q77.run i)))))) * j.val + q4 (q13.run (q42.run (q46.run
            (q63.run (q70.run (q77.run i)))))) + (q64 (q70.run (q77.run i)) j).2.val})) (q78 i))) q83 q200 :); (Transfer.tr_iff _ _ _ _ q115 (Transfer.tr_or _ _ _ _ q119 q201) :) :); (@Transfer.tr_all q70.stage Col (fun i => Fin (q6
        (q13.run (q42.run (q46.run (q63.run (q70.run i))))))) (fun i => i ∈ ieval (ieval (ieval q40 q45) q62) q69 ↔ i ∈ bulk ∨ ∃ j, q45 ≤ hval j ∧ i ∈ if ieval q69 j = std false then span (off (hval j)) (off (hval j) + hval (ifst
        (ieval q62 j))) else span (off (hval j) + short) (off (hval j) + short + hval (isnd (ieval q62 j)))) (fun (i : ShelfModel.Sample) => fun (x83 : Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run i))))))) => @Iff (x83 ∈ q43
        (q46.run (q63.run (q70.run i))) (q47 (q63.run (q70.run i))) (q64 (q70.run i)) (q71 i)) (@Or (x83 ∈ q14 (q42.run (q46.run (q63.run (q70.run i))))) (@Exists (Fin (q2 (q13.run (q42.run (q46.run (q63.run (q70.run i))))))) (fun (j : Fin
        (q2 (q13.run (q42.run (q46.run (q63.run (q70.run i))))))) => @And (q47 (q63.run (q70.run i)) ≤ j.val) (@Membership.mem (Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run i))))))) (Finset (Fin (q6 (q13.run (q42.run (q46.run
        (q63.run (q70.run i)))))))) _ (@ite (Finset (Fin (q6 (q13.run (q42.run (q46.run (q63.run (q70.run i)))))))) (q71 i j = false) (Classical.propDecidable (q71 i j = false))
        ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run i))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run i))))) * j.val ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run (q46.run (q63.run
            (q70.run i))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run i))))) * j.val + (q64 (q70.run i) j).1.val})
        ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run (q70.run i))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run i))))) * j.val + q4 (q13.run (q42.run (q46.run (q63.run (q70.run i))))) ≤ i_1.val ∧ i_1.val < q4 (q13.run
            (q42.run (q46.run (q63.run (q70.run i))))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run (q70.run i))))) * j.val + q4 (q13.run (q42.run (q46.run (q63.run (q70.run i))))) + (q64
            (q70.run i) j).2.val})) x83))))) q75 q203 :) :); (@Transfer.tr_all q63.stage Flip (fun i => Fin (q2 (q13.run (q42.run (q46.run (q63.run i))))) → Bool) (fun b => ∀ (i : NSA.Obj.El Col), i ∈ ieval (ieval
        (ieval q40 q45) q62) b ↔ i ∈ bulk ∨ ∃ j, q45 ≤ hval j ∧ i ∈ if ieval b j = std false then span (off (hval j)) (off (hval j) + hval (ifst (ieval q62 j))) else span (off (hval j) + short) (off (hval j) + short + hval (isnd
        (ieval q62 j)))) (fun (i : ShelfModel.Sample) => fun (b : Fin (q2 (q13.run (q42.run (q46.run (q63.run i))))) → Bool) => ∀ (x76 : Fin (q6 (q13.run (q42.run (q46.run (q63.run i)))))), @Iff (x76 ∈ q43 (q46.run (q63.run i)) (q47
        (q63.run i)) (q64 i) b) (@Or (x76 ∈ q14 (q42.run (q46.run (q63.run i)))) (@Exists (Fin (q2 (q13.run (q42.run (q46.run (q63.run i)))))) (fun (j : Fin (q2 (q13.run (q42.run (q46.run (q63.run i)))))) => @And (q47 (q63.run i) ≤ j.val)
        (@Membership.mem (Fin (q6 (q13.run (q42.run (q46.run (q63.run i)))))) (Finset (Fin (q6 (q13.run (q42.run (q46.run (q63.run i))))))) _ (@ite (Finset (Fin (q6 (q13.run (q42.run (q46.run (q63.run i))))))) (b j = false)
        (Classical.propDecidable (b j = false)) ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run i)))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run i)))) * j.val ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run (q46.run
                                                    (q63.run i)))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run i)))) * j.val + (q64 i j).1.val})
        ({i_1 | q4 (q13.run (q42.run (q46.run (q63.run i)))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run i)))) * j.val + q4 (q13.run (q42.run (q46.run (q63.run i)))) ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run (q46.run
            (q63.run i)))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run (q63.run i)))) * j.val + q4 (q13.run (q42.run (q46.run (q63.run i)))) + (q64 i j).2.val})) x76))))) q68 q205 :) :); (@Transfer.tr_all q46.stage Stream (fun i => Fin (q2
        (q13.run (q42.run (q46.run i)))) → Fin (q4 (q13.run (q42.run (q46.run i))) + 1) × Fin (q4 (q13.run (q42.run (q46.run i))) + 1)) (fun w => ∀ (b : NSA.Obj.El Flip) (i : NSA.Obj.El Col), i ∈ ieval (ieval
        (ieval q40 q45) w) b ↔ i ∈ bulk ∨ ∃ j, q45 ≤ hval j ∧ i ∈ if ieval b j = std false then span (off (hval j)) (off (hval j) + hval (ifst (ieval w j))) else span (off (hval j) + short) (off (hval j) + short + hval (isnd (ieval w j))))
        (fun (i : ShelfModel.Sample) => fun (w : Fin (q2 (q13.run (q42.run (q46.run i)))) → Fin (q4 (q13.run (q42.run (q46.run i))) + 1) × Fin (q4 (q13.run (q42.run (q46.run i))) + 1)) => ∀ (b : Fin (q2 (q13.run (q42.run
        (q46.run i)))) → Bool), ∀ (x69 : Fin (q6 (q13.run (q42.run (q46.run i))))), @Iff (x69 ∈ q43 (q46.run i) (q47 i) w b) (@Or (x69 ∈ q14 (q42.run (q46.run i))) (@Exists (Fin (q2 (q13.run (q42.run (q46.run i))))) (fun (j : Fin (q2
        (q13.run (q42.run (q46.run i))))) => @And (q47 i ≤ j.val) (@Membership.mem (Fin (q6 (q13.run (q42.run (q46.run i))))) (Finset (Fin (q6 (q13.run (q42.run (q46.run i)))))) _ (@ite (Finset (Fin (q6 (q13.run (q42.run (q46.run i))))))
        (b j = false) (Classical.propDecidable (b j = false)) ({i_1 | q4 (q13.run (q42.run (q46.run i))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run i))) * j.val ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run (q46.run i))) + Nat.cast 2 * q4
                                                                  (q13.run (q42.run (q46.run i))) * j.val + (w j).1.val})
        ({i_1 | q4 (q13.run (q42.run (q46.run i))) + Nat.cast 2 * q4 (q13.run (q42.run (q46.run i))) * j.val + q4 (q13.run (q42.run (q46.run i))) ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run (q46.run i))) + Nat.cast 2 * q4 (q13.run (q42.run
            (q46.run i))) * j.val + q4 (q13.run (q42.run (q46.run i))) + (w j).2.val})) x69))))) q61 q207 :) :); (@Transfer.tr_all q42.stage (fixed ℕ) (fun i => ℕ) (fun t => ∀ (w : NSA.Obj.El Stream) (b : NSA.Obj.El Flip)
        (i : NSA.Obj.El Col), i ∈ ieval (ieval (ieval q40 t) w) b ↔ i ∈ bulk ∨ ∃ j, t ≤ hval j ∧ i ∈ if ieval b j = std false then span (off (hval j)) (off (hval j) + hval (ifst (ieval w j))) else span (off (hval j) + short) (off
        (hval j) + short + hval (isnd (ieval w j)))) (fun (i : ShelfModel.Sample) => fun (t : ℕ) => ∀ (w : Fin (q2 (q13.run (q42.run i))) → Fin (q4 (q13.run (q42.run i)) + 1) × Fin (q4 (q13.run (q42.run i)) + 1)), ∀ (b : Fin (q2 (q13.run
        (q42.run i))) → Bool), ∀ (x53 : Fin (q6 (q13.run (q42.run i)))), @Iff (x53 ∈ q43 i t w b) (@Or (x53 ∈ q14 (q42.run i)) (@Exists (Fin (q2 (q13.run (q42.run i)))) (fun (j : Fin (q2 (q13.run (q42.run i)))) => @And (t ≤ j.val)
        (@Membership.mem (Fin (q6 (q13.run (q42.run i)))) (Finset (Fin (q6 (q13.run (q42.run i))))) _ (@ite (Finset (Fin (q6 (q13.run (q42.run i))))) (b j = false) (Classical.propDecidable (b j = false))
        ({i_1 | q4 (q13.run (q42.run i)) + Nat.cast 2 * q4 (q13.run (q42.run i)) * j.val ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run i)) + Nat.cast 2 * q4 (q13.run (q42.run i)) * j.val + (w j).1.val})
        ({i_1 | q4 (q13.run (q42.run i)) + Nat.cast 2 * q4 (q13.run (q42.run i)) * j.val + q4 (q13.run (q42.run i)) ≤ i_1.val ∧ i_1.val < q4 (q13.run (q42.run i)) + Nat.cast 2 * q4 (q13.run (q42.run i)) * j.val + q4 (q13.run
            (q42.run i)) + (w j).2.val})) x53))))) (@Transfer.tr_std q42.stage Type ℕ) q209 :) :); have q212 := (Transfer.tr_ex q41 _ (fun R => ∀ (t : NSA.Obj.El (fixed ℕ)) (w : NSA.Obj.El Stream) (b : NSA.Obj.El Flip)
        (i : NSA.Obj.El Col), i ∈ ieval (ieval (ieval R t) w) b ↔ i ∈ bulk ∨ ∃ j, t ≤ hval j ∧ i ∈ if ieval b j = std false then span (off (hval j)) (off (hval j) + hval (ifst (ieval w j))) else span (off (hval j) + short) (off
        (hval j) + short + hval (isnd (ieval w j)))) (fun (i : ShelfModel.Sample) => fun (R : ℕ → (Fin (q2 (q13.run i)) → Fin (q4 (q13.run i) + 1) × Fin (q4 (q13.run i) + 1)) → (Fin (q2 (q13.run i)) → Bool) → Finset (Fin (q6
        (q13.run i)))) => ∀ (t : ℕ), ∀ (w : Fin (q2 (q13.run i)) → Fin (q4 (q13.run i) + 1) × Fin (q4 (q13.run i) + 1)), ∀ (b : Fin (q2 (q13.run i)) → Bool), ∀ (x50 : Fin (q6 (q13.run i))), @Iff (x50 ∈ R t w b) (@Or (x50 ∈ q14 i) (@Exists
        (Fin (q2 (q13.run i))) (fun (j : Fin (q2 (q13.run i))) => @And (t ≤ j.val) (@Membership.mem (Fin (q6 (q13.run i))) (Finset (Fin (q6 (q13.run i)))) _ (@ite (Finset (Fin (q6 (q13.run i)))) (b j = false) (Classical.propDecidable
        (b j = false)) ({i_1 | q4 (q13.run i) + Nat.cast 2 * q4 (q13.run i) * j.val ≤ i_1.val ∧ i_1.val < q4 (q13.run i) + Nat.cast 2 * q4 (q13.run i) * j.val + (w j).1.val})
        ({i_1 | q4 (q13.run i) + Nat.cast 2 * q4 (q13.run i) * j.val + q4 (q13.run i) ≤ i_1.val ∧ i_1.val < q4 (q13.run i) + Nat.cast 2 * q4 (q13.run i) * j.val + q4 (q13.run i) + (w j).2.val})) x50))))) q39 q211 :); have q215 := (fun
        (q213 : ShelfModel.Sample) => q0 (q2 (q13.run q213)) (q4 (q13.run q213)) (q6 (q13.run q213)) (q14 q213) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q212 q215) :) :); (Transfer.discharge _ _
        (HFinset Col) _ _ q12 q217 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q219 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q221 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q223 :)
      exact Transfer.doneClose _ _ q225); intro capture capture capture capture)
  exact ⟨fun t w b => Finset.univ.filter _,fun _ _ _ _ =>
    Finset.mem_filter.trans ((and_iff_right (Finset.mem_univ _)))⟩

/-- Bulk + a block from each round from t onwards (memoize choices in b). -/
def road (t : ℕˢ) (w : Stream) (b : Flip) := getRoad.choose t w b
theorem legal_road : Legal road := by unfold road; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_2) (legal_auto Flip J_2))
                                        (legal_auto Mask J_2)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_2) (legal_auto Stream J_2)) (legal_auto (Flip ⟶ᵢ Mask) J_2)) (Plot.app (legal_ieval_const (Exists.choose getRoad) J_2)
                                        (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                        (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›

theorem mem_road {t w b i} :
    i ∈ road t w b ↔ i ∈ bulk ∨ ∃ j : Time, t ≤ hval j ∧ i ∈ choose (hval j) (w j) (b j) :=
  getRoad.choose_spec ..

theorem bulk_road {t w b} : bulk ⊆ road t w b :=
  fun _ h => mem_road.mpr (.inl h)

theorem clear_road {t w b i} (m : t ≤ rounds) (h : i ∈ road t w b) :
    i ∉ deck ∧ i ∉ past t := by
  rcases mem_road.mp h with u | ⟨j,l,c⟩
  · exact ⟨fun e => not_bulk e u, fun e => bulk_clear u (past_mono m e)⟩
  obtain ⟨a,n⟩ := HFinset.mem_sdiff.mp (show i ∈ past (hval j+1) \ past (hval j) by
    unfold choose at c; split at c
    · exact (blocks ..).1 c
    · exact (blocks ..).2.1 c)
  exact ⟨fun e => deck_clear e _ a, fun e => n (past_mono l e)⟩

theorem road_congr {t} {w w' : Stream} {b b' : Flip}
    (hw : ∀ j, t ≤ hval j → w j = w' j)
    (hb : ∀ j, t ≤ hval j → b j = b' j) :
    road t w b = road t w' b' := by
  apply HFinset.ext; intro
  rw [mem_road,mem_road]
  refine or_congr Iff.rfl (exists_congr fun j => ?_)
  by_cases m : t ≤ hval j <;> simp [m,hw,hb]

theorem road_step (i : Time) (w b) :
    road (hval i) w b =
      road (hval i+1) w b ∪ choose (hval i) (w i) (b i) := by
  apply HFinset.ext; intro j
  rw [mem_road,HFinset.mem_union,mem_road]
  have a (k : Time) : hval i ≤ hval k ↔ hval i+1 ≤ hval k ∨ k = i := by (suffices q0 : ∀ (capture : ℕ), ∀ (x7 : Fin capture), ∀ (x8 : Fin capture), @Iff (x7.val ≤ x8.val) (@Or (@LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x7.val (@OfNat.ofNat ℕ
                                                                           (nat_lit 1) One.toOfNat1)) x8.val) (x8 = x7)) from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q29 := (fun (q4 : Reidx q1)
                                                                              (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage i q5) => have q27 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2
                                                                              (q4.run (q7.run i)))) (q9 : Rep q7.stage k q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run (q7.run i)))
                                                                              (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ i _
                                                                              (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 rounds i) _ q11 :);
                                                                              have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q5 (q7.run i)).val) (@Transfer.Prog.models_empty q7.stage) q12 :);
                                                                              have q14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ k _ q8 q10 q9 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                              (@hval._proof_1 rounds k) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval k) _ (fun i => (q8 i).val) q13 q15 :);
                                                                              have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat
                                                                              (hval i) 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q13 (@Transfer.tr_std _ ℕ _)) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                                              (hval i + 1) _ (fun i => (q5 (q7.run i)).val + 1) (@Transfer.Prog.models_empty q7.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                                              (hval k) _ (fun i => (q8 i).val) q19 q15 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q22 := (Transfer.tr_or _ _ _ _ q21
                                                                              (Transfer.tr_eq _ _ _ _ _ _ q9 (Rep.reidx q6 q7)) :); have q25 := (fun (q23 : ShelfModel.Sample) => q0 (q2 (q4.run (q7.run q23))) (q5 (q7.run q23)) (q8 q23) :);
                                                                              have q26 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q17 q22) q25 :); (Transfer.doneBase q7.stage _ q26 :) :); (Transfer.discharge _ _ Time _ _
                                                                              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
                                                                              (@Rep.reidx q1 _ _ _ q2 q3 q4))) q27 :) :); (Transfer.discharge _ _ Time _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                              (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :)
                                                                            exact Transfer.doneClose _ _ q33); clear i k; intro capture i k); omega
  simp only [a, or_and_right, exists_or, exists_eq_left, or_assoc]

theorem road_fresh (i : Time) (w b p) :
    road (hval i + 1) (put w i p) b = road (hval i + 1) w b := by
  apply road_congr _ (by simp)
  intro j l; exact put_other _ _ (by (suffices q0 : ∀ (capture : ℕ), ∀ (x8 : Fin capture), ∀ (x9 : Fin capture), (@LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x8.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x9.val) → ¬x9 = x8 from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2
                                           (q4.run i))) (q6 : Rep q4.stage i q5) => have q27 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage j q8) =>
                                           have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                           have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ i _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@hval._proof_1 rounds i) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q5 (q7.run i)).val) (@Transfer.Prog.models_empty q7.stage) q12 :);
                                           have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q13 (@Transfer.tr_std q7.stage ℕ 1) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _ (fun i => (q5 (q7.run i)).val + 1)
                                           (@Transfer.Prog.models_empty q7.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ j _ q8 q10 q9 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@hval._proof_1 rounds j) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q8 i).val) q16 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                           ρ.1.2 ≤ ρ.2) _ _ q19 :); have q26 := (fun (q21 : Reidx q7.stage) (q22 : ∀ (i : ShelfModel.Sample), (q5 (q7.run (q21.run i))).val + 1 ≤ (q8 (q21.run i)).val) => have q24 := (fun
                                           (q23 : ShelfModel.Sample) => q0 _ _ _ (q22 q23) :); have q25 := (Transfer.finish _ _ (@Transfer.tr_not _ _ _ (@Transfer.tr_eq _ _ _ j i _ _ (@Rep.reidx _ _ _ j q8 q9 q21) (@Rep.reidx _ _ _ i _
                                           (Rep.reidx q6 q7) q21))) q24 :); (Transfer.doneBase q21.stage _ q25 :) :); (Transfer.dischargeProof _ _ _ l _ q20 q26 :) :); (Transfer.discharge _ _ (HFin rounds) _ _
                                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q27 :) :);
                                           (Transfer.discharge _ _ Time _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q29 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :)
                                         exact Transfer.doneClose _ _ q33); clear i j l; intro capture i j l); omega)

theorem road_toss (i : Time) (w b p) :
    road (hval i) w (put b i p) =
      road (hval i + 1) w b ∪ choose (hval i) (w i) p := by
  rw [road_step,put_here]
  rw [show road (hval i+1) w (put b i p) = road (hval i+1) w b from
    road_congr (by simp) (fun j l => put_other _ _ (by (suffices q0 : ∀ (capture : ℕ), ∀ (x8 : Fin capture), ∀ (x9 : Fin capture), (@LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x8.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x9.val) → ¬x9 = x8 from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q29 := (fun (q4 : Reidx q1)
                                                             (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage i q5) => have q27 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run
                                                             (q7.run i)))) (q9 : Rep q7.stage j q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run (q7.run i)))
                                                             (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ i _ (fun i => q5
                                                             (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 rounds i) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                             (fixed ℕ) _ (hval i) _ (fun i => (q5 (q7.run i)).val) (@Transfer.Prog.models_empty q7.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _
                                                             (fun i => 1) q13 (@Transfer.tr_std q7.stage ℕ 1) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q14 :);
                                                             have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _ (fun i => (q5 (q7.run i)).val + 1) (@Transfer.Prog.models_empty q7.stage) q15 :);
                                                             have q17 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ j _ q8 q10 q9 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 rounds j) _ q17 :);
                                                             have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q8 i).val) q16 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                             ρ.1.2 ≤ ρ.2) _ _ q19 :); have q26 := (fun (q21 : Reidx q7.stage) (q22 : ∀ (i : ShelfModel.Sample), (q5 (q7.run (q21.run i))).val + 1 ≤ (q8 (q21.run i)).val) => have q24 := (fun
                                                             (q23 : ShelfModel.Sample) => q0 _ _ _ (q22 q23) :); have q25 := (Transfer.finish _ _ (@Transfer.tr_not _ _ _ (@Transfer.tr_eq _ _ _ j i _ _ (@Rep.reidx _ _ _ j q8 q9 q21)
                                                             (@Rep.reidx _ _ _ i _ (Rep.reidx q6 q7) q21))) q24 :); (Transfer.doneBase q21.stage _ q25 :) :); (Transfer.dischargeProof _ _ _ l _ q20 q26 :) :); (Transfer.discharge _ _
                                                             (HFin rounds) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
                                                             (@Rep.reidx q1 _ _ _ q2 q3 q4))) q27 :) :); (Transfer.discharge _ _ Time _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
                                                             (@Transfer.Prog.models_empty q1) q3)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :)
                                                           exact Transfer.doneClose _ _ q33); clear i j l; intro capture i j l); omega))]

theorem mean_toss (i : Time) (w : Stream) (d : Mask → G.R) (ld : Legal d) :
    ravg (fun b => d (road (hval i) w b)) =
    ravg (fun b => (d (road (hval i+1) w b ∪ left (hval i) (w i))
      + d (road (hval i+1) w b ∪ rhs (hval i) (w i)))/2) := by
  have n : (std true : Bit) ≠ std false := by (suffices q0 : ¬true = false from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                                  have q2 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                                  have q3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q2)
                                                  exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0))); decide
  rw [ravg_put (lf := by exact fun I => plot_fun fun J r x a => Plot.app (ld J) (Plot.app (Plot.app (Plot.app (legal_road J) (legal_auto (hval i) J)) (legal_auto w J)) ‹Plot x›)) i _]
  congr 1; funext
  rw [ravg_bit (h := by rename_i p4_1; exact fun I => plot_fun fun J r x a => Plot.app (ld J) (Plot.app (Plot.app (Plot.app (legal_road J) (legal_auto (hval i) J)) (legal_auto w J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) × ρ.1.1.2) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ => Function.update ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Time (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Time ⟶ᵢ Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Time) Bit) p4_1) i) J) ‹Plot x›)))) _]; simp [road_toss,choose,n]
