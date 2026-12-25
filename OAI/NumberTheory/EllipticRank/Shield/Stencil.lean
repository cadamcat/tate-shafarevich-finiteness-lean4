-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Shield.Lane
public import OAI.NumberTheory.EllipticRank.Shield.Rank

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

/-- Common observation pattern. A staircase-clock tells which bucket
to use at each lane index, and there's a depth to use at each bucket.
Both are weakly increasing. -/
structure Stencil where
  n : ℕˢ
  bucket : Line (fixed ℕ)
  time : Line (fixed ℕ)
  bucket_mono : Monotone (fun i : ℕˢ => bucket i)
  time_mono : Monotone (fun i : ℕˢ => time i)
  bound (i : ℕˢ) : bucket i < n

namespace Stencil
variable (a : Stencil)

abbrev I := HFin a.n

def atTime (i : a.I) : ℕˢ := a.time (hval i)

lemma at_mono {i j : a.I} (h : hval i ≤ hval j) : a.atTime i ≤ a.atTime j :=
  a.time_mono h

def depth (i : ℕˢ) : ℕˢ := a.time (a.bucket i)

def switch (i : a.I) : Button :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × (ℕ → ℕ)) × ℕ) × Fin (delta% ρ.2)) (fun ρ => ℕ → Bool) (fun ρ k => decide ((delta% (delta% (delta% ρ.1).1).2) k = (delta% ρ.2).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × (ℕ → ℕ)) × ℕ)
    (fun ρ => Fin (delta% ρ.2)) (I a) (Transfer.Prog.push ((_ : PUnit.{1}) × (ℕ → ℕ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) Transfer.Prog.empty (delta% a.2)) (delta% a.1)) i) Button (by
      (set_option backward.isDefEq.respectTransparency false in
       have q22 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
         have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q2 (@Transfer.tr_std q1 Type ℕ) :); have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :);
         have q20 := (fun (q5 : ShelfModel.Sample → ℕ → ℕ) (q6 : Rep q1 a.bucket q5) => have q18 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 a.n q7) => have q16 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Fin (q7
         (q9.run i))) (q11 : Rep q9.stage i q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ a.bucket _ (fun i => q5 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q6 q9) :);
         have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q7 (q9.run i)) q12 (Rep.reidx q8 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (I a) _ i _ q10 q13 q11 :);
         have q15 := (Transfer.Prog.fits _ (fun ρ => ℕ → Bool) (fun ρ k => decide (ρ.1.1.2 k = ρ.2.val)) _ Button _ q14 (@Transfer.tr_std q9.stage Type (ℕ → Bool)) :); (Transfer.doneBase q9.stage _ q15 :) :); (Transfer.discharge _ _
         (I a) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q7 (@Transfer.Prog.models_empty q1) q8)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :) :);
         (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q4 q20 :)
       exact Transfer.doneClose _ _ q22))

end Stencil

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

variable (a : Stencil)

abbrev tile (i : a.I) := select t.index (a.switch i)

def band (j : z.L) : ℕˢ := a.bucket (t.index j)

lemma selected {i : a.I} {j} :
    t.tile a i j = std true ↔ t.band a j = hval i := by
  (suffices q0 : ∀ (capture : Type) (capture_1 : ℕ → ℕ) (capture_2 : ℕ) {i : Fin capture_2} (capture_3 : capture → ℕ) {j : capture}, ((fun k => decide (capture_1 k = i.val)) ∘ capture_3) j = true ↔ capture_1 (capture_3 j) = i.val from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := z.L
      let q21 := Line q4
      have q48 := fun (q27 : ShelfModel.Stage) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q27) (@Transfer.tr_std q27 Type ℕ) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q28 (@Transfer.tr_std q27 Type ℕ) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :);
        have q46 := (fun (q31 : ShelfModel.Sample → ℕ → ℕ) (q32 : Rep q27 a.bucket q31) => have q44 := (fun (q33 : ShelfModel.Sample → ℕ) (q34 : Rep q27 a.n q33) => have q42 := (fun (q35 : Reidx q27) (q36 : (i : ShelfModel.Sample) → Fin
        (q33 (q35.run i))) (q37 : Rep q35.stage i q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ a.bucket _ (fun i => q31 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q32 q35) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q33 (q35.run i)) q38 (Rep.reidx q34 q35) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Stencil.I a) _ i _ q36 q39 q37 :);
        have q41 := (Transfer.Prog.fits _ (fun ρ => ℕ → Bool) (fun ρ k => decide (ρ.1.1.2 k = ρ.2.val)) _ Button _ q40 (@Transfer.tr_std q35.stage Type (ℕ → Bool)) :); (Transfer.doneBase q35.stage _ q41 :) :); (Transfer.discharge _ _
        (Stencil.I a) _ _ (@Transfer.Prog.rep_readType q27 _ _ _ _ (@Transfer.Prog.models_push q27 (PUnit.{1}) _ _ _ _ _ q33 (@Transfer.Prog.models_empty q27) q34)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q27 Type ℕ) q44 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q30 q46 :)
      have q61 := @ieval._proof_1 (fixed ℕ) (fixed ℕ) a.bucket (ieval t.index j)
      have q88 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q5 (@Transfer.tr_std q1 Type ℕ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
        have q86 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q84 := (fun (q8 : ShelfModel.Sample → ℕ → ℕ) (q9 : Rep q1 a.bucket q8) => have q82 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q1 a.n q10) =>
        have q80 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Fin (q10 (q12.run i))) (q14 : Rep q12.stage i q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2
        (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx q1 _ _ _ q2 q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q15
        (@Transfer.tr_std q12.stage Type ℕ) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q79 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → q2 (q12.run (q18.run i)) → ℕ)
        (q20 : Rep q18.stage t.index q19) => have q77 := (fun (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → q2 (q12.run (q18.run (q22.run i)))) (q24 : Rep q22.stage j q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q12.run (q18.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q12) q18) q22) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q25 (@Transfer.tr_std q22.stage Type Bool) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line
        (fixed ℕ)) _ a.bucket _ (fun i => q8 (q12.run (q18.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q9 q12) q18) q22) :); have q50 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q12) q18) q22 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q10 (q12.run (q18.run (q22.run i)))) q49 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Stencil.I a) _ i _ (fun i => q13
        (q18.run (q22.run i))) q51 (Rep.reidx (Rep.reidx q14 q18) q22) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _
        (Stencil.switch a i) _ (fun i k => decide (q8 (q12.run (q18.run (q22.run i))) k = (q13 (q18.run (q22.run i))).val)) q25 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q21 _ t.index _ (fun i => q19
        (q22.run i)) q54 (Rep.reidx q20 q22) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@select._proof_1 q4 t.index (Stencil.switch a i)) _ q55 :); have q57 := (@Transfer.Prog.models_push q22.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q4 (fixed Bool)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q4) (fixed Bool)) (tile t a i) (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q18.run (q22.run i)))⟩, Bool⟩) (fun i => (fun k => decide (q8 (q12.run (q18.run (q22.run i))) k = (q13 (q18.run
        (q22.run i))).val)) ∘ q19 (q22.run i)) q26 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ j _ q23 q57 q24 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 (fixed Bool)
        (tile t a i) j) _ q58 :); have q60 := (Transfer.tr_eq _ _ (ieval (tile t a i) j) _ _ _ q59 (@Transfer.tr_std q22.stage Bool true) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _
        (fun i => ℕ) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage Type ℕ) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q62
        (@Transfer.tr_std q22.stage Type ℕ) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) _ a.bucket _ (fun i => q8 (q12.run (q18.run (q22.run i)))) q63 (Rep.reidx (Rep.reidx
        (Rep.reidx q9 q12) q18) q22) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q25 (@Transfer.tr_std q22.stage Type ℕ) :); have q66 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr q4 (fixed ℕ)) _ t.index _ (fun i => q19 (q22.run i)) q65 (Rep.reidx q20 q22) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ j _ q23 q66 q24 :);
        have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 (fixed ℕ) t.index j) _ q67 :); have q69 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2)
        (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) a.bucket) (ieval t.index j) (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, q8 (q12.run (q18.run (q22.run i)))⟩) (fun i => q19
        (q22.run i) (q23 i)) q64 q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 a.n i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q22.stage) q50) (Rep.reidx (Rep.reidx q14 q18) q22)) :); have q71 := (Transfer.tr_eq _ _ (band t a j) (hval i) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q69) q70 :);
        have q75 : (∀ (q72 : ShelfModel.Sample), ((fun k => decide (q8 (q12.run (q18.run (q22.run q72))) k = (q13 (q18.run (q22.run q72))).val)) ∘ q19 (q22.run q72)) (q23 q72) = true ↔ q8 (q12.run (q18.run (q22.run q72))) (q19 (q22.run q72)
          (q23 q72)) = (q13 (q18.run (q22.run q72))).val) := (fun (q72 : ShelfModel.Sample) => let q73 := (q12.run (q18.run (q22.run q72)) :); (@q0 (q2 q73) (q8 q73) (q10 q73) (q13 (q18.run (q22.run q72))) (q19 (q22.run q72))
        (q23 q72) :) :); have q76 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q60 q71) q75 :); (Transfer.doneBase q22.stage _ q76 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx q1 _ _ _ q2 q3 q12) q18) q77 :) :); (Transfer.discharge _ _ q21 _ _ q17 q79 :) :); (Transfer.discharge _ _ (Stencil.I a) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ _ _ q10 (@Transfer.Prog.models_empty q1) q11)) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q82 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q7 q84 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q86 :)
      exact Transfer.doneClose _ _ q88); clear i j; intro capture capture capture i capture j); simp

lemma depth {i : a.I} {j} (h : t.tile a i j = std true) :
    a.depth (t.index j) = a.atTime i :=
  congrArg (fun k => a.time k) ((t.selected a).mp h)

abbrev P (s : Slot) (m : Mode) (i : a.I) := t.proj s m (t.tile a i)

lemma legal_P : Legal (t.P a) := by unfold P; exact fun I => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => plot_fun fun J_2 r_1 x_2 a_3 => Plot.app (Plot.app (Plot.app (legal_proj t J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2)
                                      (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
                                      (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → Bool) (fun ρ => ρ.1.2 ∘ ρ.2) (Transfer.Prog.plot_push
  ((_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) (fun ρ => ρ.1.2 → ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ → Bool) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty z.L) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × (ℕ → ℕ)) × ℕ) × Fin ρ.2) (fun ρ => ℕ → Bool) (fun ρ k => decide (ρ.1.1.2 k = ↑ρ.2)) (Transfer.Prog.plot_push
  ((_ : (_ : PUnit.{1}) × (ℕ → ℕ)) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × (ℕ → ℕ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ → ℕ) (Line
  (fixed ℕ)) Transfer.Prog.empty a.2) a.1) J_2) ‹Plot x_2›))) (legal_auto t.index J_2)))

variable [Pages z] {s : Slot} {m : Mode} (hs : z.Live s) (hm : z.Valid m)
include hs hm

lemma P_idem (i : a.I) : (t.P a s m i).comp (t.P a s m i) = t.P a s m i :=
  t.proj_idem hs hm _

lemma P_zero {i j : a.I} (h : hval i ≠ hval j) :
    (t.P a s m i).comp (t.P a s m j) = 0 := by
  unfold P proj
  rw [← t.lane_mul hs hm, ← t.lane_zero hs hm]
  congr 1
  (suffices q0 : ∀ (capture : ℕ), ∀ {x15 : Fin capture}, ∀ {x16 : Fin capture}, (¬x15.val = x16.val) → ∀ (x18 : Type), ∀ (x19 : Fintype x18), ∀ (x20 : DecidableEq x18), ∀ (x21 : ℕ → ℕ), ∀ (x22 : x18 → ℕ), @Eq (Matrix x18 x18 ℤ) (@HMul.hMul
     (Matrix x18 x18 ℤ) (Matrix x18 x18 ℤ) (Matrix x18 x18 ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x18 x18 x18 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (Matrix.diagonal fun s => if ((fun k => decide
     (x21 k = x15.val)) ∘ x22) s = true then 1 else 0) (Matrix.diagonal fun s => if ((fun k => decide (x21 k = x16.val)) ∘ x22) s = true then 1 else 0)) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q20 := z.L
      let q24 := FintObj q20
      let q39 := Line q20
      let q40 := tile t a i
      let q41 := tile t a j
      have q42 := @HMatrix.mul._proof_1 q20 q20 q20 ℤ Int.instSemiring qi1 (zMask q40) (zMask q41)
      have q47 := @select._proof_1 q20 t.index (Stencil.switch a i)
      have q69 := fun (q48 : ShelfModel.Stage) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q48) (@Transfer.tr_std q48 Type ℕ) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q49 (@Transfer.tr_std q48 Type ℕ) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :);
        have q67 := (fun (q52 : ShelfModel.Sample → ℕ → ℕ) (q53 : Rep q48 a.bucket q52) => have q65 := (fun (q54 : ShelfModel.Sample → ℕ) (q55 : Rep q48 a.n q54) => have q63 := (fun (q56 : Reidx q48) (q57 : (i : ShelfModel.Sample) → Fin
        (q54 (q56.run i))) (q58 : Rep q56.stage i q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ a.bucket _ (fun i => q52 (q56.run i)) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q53 q56) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q54 (q56.run i)) q59 (Rep.reidx q55 q56) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Stencil.I a) _ i _ q57 q60 q58 :);
        have q62 := (Transfer.Prog.fits _ (fun ρ => ℕ → Bool) (fun ρ k => decide (ρ.1.1.2 k = ρ.2.val)) _ Button _ q61 (@Transfer.tr_std q56.stage Type (ℕ → Bool)) :); (Transfer.doneBase q56.stage _ q62 :) :); (Transfer.discharge _ _
        (Stencil.I a) _ _ (@Transfer.Prog.rep_readType q48 _ _ _ _ (@Transfer.Prog.models_push q48 (PUnit.{1}) _ _ _ _ _ q54 (@Transfer.Prog.models_empty q48) q55)) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q48 Type ℕ) q65 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q51 q67 :)
      let q78 := Swatch q20
      let q82 := HMatrix q20 q20 ℤ
      have q84 := @select._proof_1 q20 t.index (Stencil.switch a j)
      have q106 := fun (q85 : ShelfModel.Stage) => have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q85) (@Transfer.tr_std q85 Type ℕ) :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q86 (@Transfer.tr_std q85 Type ℕ) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q87 :);
        have q104 := (fun (q89 : ShelfModel.Sample → ℕ → ℕ) (q90 : Rep q85 a.bucket q89) => have q102 := (fun (q91 : ShelfModel.Sample → ℕ) (q92 : Rep q85 a.n q91) => have q100 := (fun (q93 : Reidx q85) (q94 : (i : ShelfModel.Sample) → Fin
        (q91 (q93.run i))) (q95 : Rep q93.stage j q94) => have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ a.bucket _ (fun i => q89 (q93.run i)) (@Transfer.Prog.models_empty q93.stage) (Rep.reidx q90 q93) :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q91 (q93.run i)) q96 (Rep.reidx q92 q93) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Stencil.I a) _ j _ q94 q97 q95 :);
        have q99 := (Transfer.Prog.fits _ (fun ρ => ℕ → Bool) (fun ρ k => decide (ρ.1.1.2 k = ρ.2.val)) _ Button _ q98 (@Transfer.tr_std q93.stage Type (ℕ → Bool)) :); (Transfer.doneBase q93.stage _ q99 :) :); (Transfer.discharge _ _
        (Stencil.I a) _ _ (@Transfer.Prog.rep_readType q85 _ _ _ _ (@Transfer.Prog.models_push q85 (PUnit.{1}) _ _ _ _ _ q91 (@Transfer.Prog.models_empty q85) q92)) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q85 Type ℕ) q102 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q88 q104 :)
      have q115 := @HMatrix.instZeroEl._proof_1 q20 q20 ℤ instMulZeroClassOfSemiring.toZero
      have q137 := fun (q1 : ShelfModel.Stage) => have q135 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a.n q2) => have q133 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage i q5) =>
        have q131 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage j q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q2 (q4.run
        (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin a.n) _ i _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 a.n i) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin a.n) _ j _ q8 q10 q9 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 a.n j) _ q13 :); have q15 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ (hval i) (hval j) _ _ q12 q14) :); have q130 := (fun (q16 : Reidx q7.stage) (q17 : ∀ (i : ShelfModel.Sample), ¬(q5 (q7.run (q16.run i))).val = (q8
        (q16.run i)).val) => have q128 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q16.stage q20 q18) => have q126 := (fun (q21 : Reidx q16.stage) (q22 : (i : ShelfModel.Sample) → Fintype (q18 (q21.run i))) (q23 : Rep q21.stage
        (I := q24) (α := fun (i : ShelfModel.Sample) => Fintype (q18 (q21.run i))) idxFin q22) => have q124 := (fun (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → DecidableEq (q18 (q21.run (q25.run i)))) (q27 : Rep q25.stage
        (I := DecEqObj q20) (α := fun (i : ShelfModel.Sample) => DecidableEq (q18 (q21.run (q25.run i)))) idxDec q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ)
        (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage Type ℕ) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q28
        (@Transfer.tr_std q25.stage Type ℕ) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q21.run
        (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q18 q19 q21) q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q33
        (@Transfer.tr_std q25.stage Type ℕ) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q122 := (fun (q31 : ShelfModel.Sample → ℕ → ℕ) (q32 : Rep q25.stage a.bucket q31) => have q121 := (fun
        (q36 : Reidx q25.stage) (q37 : (i : ShelfModel.Sample) → q18 (q21.run (q25.run (q36.run i))) → ℕ) (q38 : Rep q36.stage t.index q37) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _
        (fun i => q18 (q21.run (q25.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q18 q19 q21) q25) q36) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q21.run (q25.run (q36.run i)))) q43 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q18 q19 q21) q25) q36) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q21.run (q25.run (q36.run i)))) q44 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q18 q19 q21) q25) q36) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        Fintype ρ.1.2) q24 _ idxFin _ (fun i => q22 (q25.run (q36.run i))) q45 (Rep.reidx (Rep.reidx q23 q25) q36) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ a.bucket _ (fun i => q31 (q36.run i))
        (@Transfer.Prog.models_empty q36.stage) (Rep.reidx q32 q36) :); have q71 := (Rep.reidx (@Rep.reidx _ _ _ a.n _ (@Rep.reidx _ _ _ a.n _ (@Rep.reidx _ _ _ a.n _ (Rep.reidx (Rep.reidx q3 q4) q7) q16) q21) q25) q36 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q2 (q4.run (q7.run (q16.run (q21.run (q25.run (q36.run i))))))) q70 q71 :); have q73 := (Rep.reidx (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _
        (@Rep.reidx _ _ _ i _ (Rep.reidx q6 q7) q16) q21) q25) q36 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Stencil.I a) _ i _ (fun i => q5 (q7.run (q16.run (q21.run (q25.run (q36.run i)))))) q72 q73 :);
        have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q69) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ (Stencil.switch a i) _ (fun i k => decide (q31 (q36.run i) k = (q5 (q7.run
        (q16.run (q21.run (q25.run (q36.run i)))))).val)) q43 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q39 _ t.index _ q37 q76 q38 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2)
        (DecEqObj q20) _ idxDec _ (fun i => q26 (q36.run i)) q43 (@Rep.reidx _ _ _ _ q26 q27 q36) :); have q80 := (@Transfer.Prog.models_push q36.stage ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) q78
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj q20) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q20) idxDec) q40 (fun i => ⟨⟨PUnit.unit, q18 (q21.run
        (q25.run (q36.run i)))⟩, q26 (q36.run i)⟩) (fun i => (fun k => decide (q31 (q36.run i) k = (q5 (q7.run (q16.run (q21.run (q25.run (q36.run i)))))).val)) ∘ q37 i) q79 (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q77) :);
        have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@zMask._proof_1 q20 qi1 q40) _ q80 :); have q83 := (@Transfer.Prog.models_push q36.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q82 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) q24 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q20) q20) q20) idxFin) (zMask q40) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q18 (q21.run (q25.run (q36.run i)))⟩, q18 (q21.run (q25.run (q36.run i)))⟩, q18 (q21.run (q25.run (q36.run i)))⟩, q22 (q25.run (q36.run i))⟩) (fun i => Matrix.diagonal fun s => if ((fun k => decide (q31
        (q36.run i) k = (q5 (q7.run (q16.run (q21.run (q25.run (q36.run i)))))).val)) ∘ q37 i) s = true then 1 else 0) q46 q81 :); have q107 := (Rep.reidx (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _
        (@Rep.reidx _ _ _ j q8 q9 q16) q21) q25) q36 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Stencil.I a) _ j _ (fun i => q8 (q16.run (q21.run (q25.run (q36.run i))))) q72 q107 :);
        have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q106) _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ (Stencil.switch a j) _ (fun i k => decide (q31 (q36.run i) k = (q8
        (q16.run (q21.run (q25.run (q36.run i))))).val)) q43 q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q39 _ t.index _ q37 q110 q38 :); have q112 := (@Transfer.Prog.models_push q36.stage
        ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) q78 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj q20) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q20) idxDec) q41 (fun i => ⟨⟨PUnit.unit, q18 (q21.run (q25.run (q36.run i)))⟩, q26 (q36.run i)⟩) (fun i => (fun k => decide (q31 (q36.run i) k = (q8 (q16.run (q21.run (q25.run
        (q36.run i))))).val)) ∘ q37 i) q79 (Transfer.Prog.rep_read _ _ _ _ _ q84 _ q111) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@zMask._proof_1 q20 qi1 q41) _ q112 :); have q114 := (@Transfer.Prog.models_push q36.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q82 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q82 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) q24
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q20) q20) q20) idxFin) (zMask q40)) (zMask q41) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q18 (q21.run (q25.run (q36.run i)))⟩, q18 (q21.run (q25.run (q36.run i)))⟩, q18 (q21.run (q25.run
        (q36.run i)))⟩, q22 (q25.run (q36.run i))⟩, Matrix.diagonal fun s => if ((fun k => decide (q31 (q36.run i) k = (q5 (q7.run (q16.run (q21.run (q25.run (q36.run i)))))).val)) ∘ q37 i) s = true then 1 else 0⟩) (fun i => Matrix.diagonal
        fun s => if ((fun k => decide (q31 (q36.run i) k = (q8 (q16.run (q21.run (q25.run (q36.run i))))).val)) ∘ q37 i) s = true then 1 else 0) q83 q113 :); have q116 := (Transfer.tr_eq _ _ (zMask q40 * zMask q41) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q114) (Transfer.Prog.rep_read _ _ _ _ _ q115 _ q44) :); have q119 := (fun (q117 : ShelfModel.Sample) => q0 _ (q17 (q21.run (q25.run (q36.run q117)))) (q18 (q21.run (q25.run (q36.run q117))))
        (q22 (q25.run (q36.run q117))) (q26 (q36.run q117)) (q31 (q36.run q117)) (q37 q117) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q116 q119) :) :); (Transfer.discharge _ _ q39 _ _ q35 q121 :) :);
        (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q30 q122 :) :); (Transfer.discharge _ _ (DecEqObj q20) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q20 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ q18 q19 q21))) q124 :) :); (Transfer.discharge _ _ q24 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q20 _ q18
        (@Transfer.Prog.models_empty _) q19)) q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage (Type 1) Type) q128 :) :); (Transfer.dischargeProof _ _ _ h _ q15 q130 :) :); (Transfer.discharge _ _ (Stencil.I a) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ a.n q2 q3 q4))) q131 :) :); (Transfer.discharge _ _ (Stencil.I a) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q135 :)
      exact Transfer.doneClose _ _ q137); clear i j h; intro capture i j h capture capture capture capture capture); ext k l
  simp [Matrix.diagonal_apply]
  grind

lemma mem_of_P [z.G.Small a.I] {V : (t.Y s m).Sub} {x : (t.Y s m).El ⊤}
    (h : ∀ i, t.P a s m i x ∈ₕ V) : x ∈ₕ V := by
  let U := ⋀ₕ i, (t.P a s m i).preimage V
  let c (k : ℕˢ) : Swatch z.L :=
    Transfer.Prog.read ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × ((delta% (delta% ρ.1).2) → ℕ)) × ℕ) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Bool) (fun ρ j => decide ((delta% (delta% (delta% ρ.1).1).2)
      ((delta% (delta% ρ.1).2) j) < (delta% ρ.2))) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × ((delta% (delta% ρ.1).2) → ℕ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ))
      (fun ρ => (delta% (delta% ρ.1).2) → ℕ) (Line z.L) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
      (delta% z.toSettings.12)) (delta% a.2)) (delta% t.5)) k) (Swatch z.L) (by
        (set_option backward.isDefEq.respectTransparency false in
         let q9 := z.L
         let q13 := Line q9
         have q32 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
           have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q2 (@Transfer.tr_std q1 Type ℕ) :); have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :);
           have q30 := (fun (q5 : ShelfModel.Sample → ℕ → ℕ) (q6 : Rep q1 a.bucket q5) => have q28 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 q9 q7) => have q26 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q7
           (q10.run i) → ℕ) (q12 : Rep q10.stage t.index q11) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q7 (q10.run i)) (@Transfer.Prog.models_empty q10.stage)
           (@Rep.reidx q1 _ _ _ q7 q8 q10) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ a.bucket _ (fun i => q5 (q10.run i)) q16 (Rep.reidx q6 q10) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
           ρ.1.2 → ℕ) q13 _ t.index _ q11 q17 q12 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => q7 (q10.run i)) (@Transfer.Prog.models_empty q10.stage)
           (@Rep.reidx q1 _ _ _ q7 q8 q10) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q20 (@Transfer.tr_std q10.stage Type Bool) :);
           have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q24 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q10.stage k q14) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
           (fixed ℕ) _ k _ q14 q18 q15 :); have q23 := (@Transfer.Prog.fits q10.stage ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × (ρ.1.2 → ℕ)) × ℕ) (fun ρ => ρ.1.1.1.2 → Bool) (fun ρ j => decide (ρ.1.1.2 (ρ.1.2 j) < ρ.2))
           (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × (ρ.1.2 → ℕ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) (fun ρ => ρ.1.2 → ℕ) q13 (Transfer.Prog.push
           ((_ : PUnit.{1}) × Type) (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q9) a.bucket) t.index) k) (Swatch q9) (fun i => ⟨⟨⟨⟨PUnit.unit, q7
           (q10.run i)⟩, q5 (q10.run i)⟩, q11 i⟩, q14 i⟩) q19 q22 :); (Transfer.doneBase q10.stage _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q24 :) :); (Transfer.discharge _ _ q13 _ _
           (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q9 _ q7 (@Transfer.Prog.models_empty q1) q8) (@Transfer.tr_std q1 Type ℕ))) q26 :) :);
           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q28 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q4 q30 :)
         exact Transfer.doneClose _ _ q32))
  let D k := U ⊓ (t.proj s m (c k)).preimage V
  have first : D 0 = U := by
    have e : t.proj s m (c 0) = 0 := by
      rw [show c 0 = iconst z.L (std false) by unfold c; (suffices q0 : ∀ (capture : Type), ∀ (x19 : ℕ → ℕ), ∀ (x20 : capture → ℕ), @Eq (capture → Bool) (fun (j : capture) => @decide (@LT.lt ℕ _ (x19 (x20 j)) (@OfNat.ofNat ℕ
                                                            (nat_lit 0) Zero.toOfNat0)) _) (fun x => false) from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             let q4 := z.L
                                                             let q13 := Line q4
                                                             have q43 := fun (q14 : ShelfModel.Stage) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ)
                                                               (@Transfer.Prog.models_empty q14) (@Transfer.tr_std q14 Type ℕ) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i =>
                                                               ℕ) q15 (@Transfer.tr_std q14 Type ℕ) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q41 := (fun (q18 : ShelfModel.Sample → ℕ → ℕ)
                                                               (q19 : Rep q14 a.bucket q18) => have q39 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q14 q4 q20) => have q37 := (fun (q22 : Reidx q14)
                                                               (q23 : (i : ShelfModel.Sample) → q20 (q22.run i) → ℕ) (q24 : Rep q22.stage t.index q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                               (GermKit.U.standard Type) _ z.L _ (fun i => q20 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx q14 _ _ _ q20 q21 q22) :);
                                                               have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ a.bucket _ (fun i => q18 (q22.run i)) q27 (Rep.reidx q19 q22) :);
                                                               have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q13 _ t.index _ q23 q28 q24 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                               (GermKit.U.standard Type) _ q4 _ (fun i => q20 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx q14 _ _ _ q20 q21 q22) :);
                                                               have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q31 (@Transfer.tr_std q22.stage Type Bool) :);
                                                               have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q35 := (fun (q25 : ShelfModel.Sample → ℕ) (q26 : @Rep q22.stage (fixed ℕ) (fun i =>
                                                               ℕ) 0 q25) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ q25 q29 q26 :); have q34 := (@Transfer.Prog.fits q22.stage
                                                               ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × (ρ.1.2 → ℕ)) × ℕ) (fun ρ => ρ.1.1.1.2 → Bool) (fun ρ j => decide (ρ.1.1.2 (ρ.1.2 j) < ρ.2)) (Transfer.Prog.push
                                                               ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × (ρ.1.2 → ℕ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) (fun ρ => ρ.1.2 → ℕ) q13
                                                               (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                               (GermKit.U.standard Type) Transfer.Prog.empty q4) a.bucket) t.index) 0) (Swatch q4) (fun i => ⟨⟨⟨⟨PUnit.unit, q20 (q22.run i)⟩, q18 (q22.run i)⟩, q23 i⟩, q25 i⟩) q30 q33 :);
                                                               (Transfer.doneBase q22.stage _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22.stage Type ℕ) q35 :) :); (Transfer.discharge _ _ q13 _ _
                                                               (@Transfer.Prog.rep_readType q14 _ _ _ _ (@Transfer.Prog.models_push q14 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q14 (PUnit.{1}) _ _ _ q4 _ q20
                                                               (@Transfer.Prog.models_empty q14) q21) (@Transfer.tr_std q14 Type ℕ))) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 1) Type) q39 :) :);
                                                               (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q17 q41 :)
                                                             have q64 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ)
                                                               (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q5
                                                               (@Transfer.tr_std q1 Type ℕ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q62 := (fun (q2 : ShelfModel.Sample → Type)
                                                               (q3 : Rep q1 q4 q2) => have q60 := (fun (q8 : ShelfModel.Sample → ℕ → ℕ) (q9 : Rep q1 a.bucket q8) => have q58 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2
                                                               (q10.run i) → ℕ) (q12 : Rep q10.stage t.index q11) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q10.run i))
                                                               (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx q1 _ _ _ q2 q3 q10) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ a.bucket _ (fun i => q8
                                                               (q10.run i)) q44 (Rep.reidx q9 q10) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q13 _ t.index _ q11 q45 q12 :); have q47 := (Transfer.Prog.models_push _
                                                               (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q46 (@Transfer.tr_std q10.stage ℕ 0) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q47 :);
                                                               have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage)
                                                               (@Rep.reidx q1 _ _ _ q2 q3 q10) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q49
                                                               (@Transfer.tr_std q10.stage Type Bool) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) (fixed Bool) _ (std false) _ (fun i => false) q50
                                                               (@Transfer.tr_std q10.stage Bool false) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 (fixed Bool) q4 (std false)) _ q51 :);
                                                               have q53 := (Transfer.tr_eq _ _ _ (iconst q4 (std false)) _ _ q48 q52 :); have q56 := (fun (q54 : ShelfModel.Sample) => q0 (q2 (q10.run q54)) (q8 (q10.run q54)) (q11 q54) :);
                                                               (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q53 q56) :) :); (Transfer.discharge _ _ q13 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                               (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)
                                                               (@Transfer.tr_std q1 Type ℕ))) q58 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q7 q60 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q62 :)
                                                             exact Transfer.doneClose _ _ q64); intro capture capture capture); simp]
      exact (t.covers hs hm).mask_false
    unfold D; rw [e]; ext; simp
  have last : D a.n = U ⊓ V := by
    have e : t.proj s m (c a.n) = 1 := by
      rw [show c a.n = iconst z.L (std true) by
        unfold c; have b := a.bound; (suffices q0 : ∀ (capture : ℕ → ℕ) (capture_1 : ℕ), (∀ (i : ℕ), capture i < capture_1) → ∀ (capture_2 : Type) (capture_3 : capture_2 → ℕ), (fun j => decide (capture (capture_3 j) < capture_1)) = fun x =>
                                        true from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         let q27 := z.L
                                         let q34 := Line q27
                                         have q64 := fun (q35 : ShelfModel.Stage) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q35)
                                           (@Transfer.tr_std q35 Type ℕ) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q36 (@Transfer.tr_std q35 Type ℕ) :);
                                           have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q62 := (fun (q39 : ShelfModel.Sample → ℕ → ℕ) (q40 : Rep q35 a.bucket q39) => have q60 := (fun
                                           (q41 : ShelfModel.Sample → Type) (q42 : Rep q35 q27 q41) => have q58 := (fun (q43 : Reidx q35) (q44 : (i : ShelfModel.Sample) → q41 (q43.run i) → ℕ) (q45 : Rep q43.stage t.index q44) =>
                                           have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q41 (q43.run i)) (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx q35 _ _ _ q41 q42 q43) :);
                                           have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ a.bucket _ (fun i => q39 (q43.run i)) q48 (Rep.reidx q40 q43) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
                                           ρ.1.2 → ℕ) q34 _ t.index _ q44 q49 q45 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ (fun i => q41 (q43.run i))
                                           (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx q35 _ _ _ q41 q42 q43) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i =>
                                           Bool) q52 (@Transfer.tr_std q43.stage Type Bool) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q56 := (fun (q46 : ShelfModel.Sample → ℕ)
                                           (q47 : Rep q43.stage a.n q46) => have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ q46 q50 q47 :); have q55 := (@Transfer.Prog.fits q43.stage
                                           ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × (ρ.1.2 → ℕ)) × ℕ) (fun ρ => ρ.1.1.1.2 → Bool) (fun ρ j => decide (ρ.1.1.2 (ρ.1.2 j) < ρ.2)) (Transfer.Prog.push
                                           ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × (ρ.1.2 → ℕ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) (fun ρ => ρ.1.2 → ℕ) q34 (Transfer.Prog.push
                                           ((_ : PUnit.{1}) × Type) (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q27) a.bucket) t.index) a.n) (Swatch q27)
                                           (fun i => ⟨⟨⟨⟨PUnit.unit, q41 (q43.run i)⟩, q39 (q43.run i)⟩, q44 i⟩, q46 i⟩) q51 q54 :); (Transfer.doneBase q43.stage _ q55 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                           (@Transfer.tr_std q43.stage Type ℕ) q56 :) :); (Transfer.discharge _ _ q34 _ _ (@Transfer.Prog.rep_readType q35 _ _ _ _ (@Transfer.Prog.models_push q35 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q35
                                           (PUnit.{1}) _ _ _ q27 _ q41 (@Transfer.Prog.models_empty q35) q42) (@Transfer.tr_std q35 Type ℕ))) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type 1) Type) q60 :) :);
                                           (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q38 q62 :)
                                         have q87 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1)
                                           (@Transfer.tr_std q1 Type ℕ) :); have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q2 (@Transfer.tr_std q1 Type ℕ) :);
                                           have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :); have q85 := (fun (q5 : ShelfModel.Sample → ℕ → ℕ) (q6 : Rep q1 a.bucket q5) => have q83 := (fun
                                           (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 a.n q7) => have q21 := (fun (q9 : NSA.Obj.El (fixed ℕ)) (q10 : Reidx q1) (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q10.stage q9 q11) =>
                                           have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Type ℕ) :);
                                           have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q13 (@Transfer.tr_std q10.stage Type ℕ) :); have q15 := (Transfer.Prog.models_push _
                                           (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) _ a.bucket _ (fun i => q5 (q10.run i)) q14 (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                                           (fixed ℕ) _ q9 _ q11 q15 q12 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) a.bucket q9) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                           (fixed ℕ) _ (ieval a.bucket q9) _ (fun i => q5 (q10.run i) (q11 i)) (@Transfer.Prog.models_empty q10.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i =>
                                           q7 (q10.run i)) q18 (Rep.reidx q8 q10) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q19 :) :); have q22 := (@Transfer.tr_all q1 (fixed ℕ) (fun i => ℕ) (fun i =>
                                           ieval a.bucket i < a.n) (fun i i_1 => q5 i i_1 < q7 i) (@Transfer.tr_std q1 Type ℕ) q21 :); have q82 := (fun (q23 : Reidx q1) (q24 : ∀ (i : ShelfModel.Sample) (i_1 : ℕ), q5 (q23.run i) i_1 < q7
                                           (q23.run i)) => have q80 := (fun (q25 : ShelfModel.Sample → Type) (q26 : Rep q23.stage q27 q25) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ q25
                                           (@Transfer.Prog.models_empty q23.stage) q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q28
                                           (@Transfer.tr_std q23.stage Type ℕ) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q79 := (fun (q31 : Reidx q23.stage) (q32 : (i : ShelfModel.Sample) → q25
                                           (q31.run i) → ℕ) (q33 : Rep q31.stage t.index q32) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q25 (q31.run i))
                                           (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ _ _ _ q25 q26 q31) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ a.bucket _ (fun i => q5 (q23.run
                                           (q31.run i))) q65 (Rep.reidx (Rep.reidx q6 q23) q31) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q34 _ t.index _ q32 q66 q33 :); have q68 := (Transfer.Prog.models_push _
                                           (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q7 (q23.run (q31.run i))) q67 (Rep.reidx (Rep.reidx q8 q23) q31) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q68 :);
                                           have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ (fun i => q25 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ _ _ _ q25 q26 q31) :);
                                           have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q70 (@Transfer.tr_std q31.stage Type Bool) :);
                                           have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) (fixed Bool) _ (std true) _ (fun i => true) q71 (@Transfer.tr_std q31.stage Bool true) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@iconst._proof_1 (fixed Bool) q27 (std true)) _ q72 :); have q74 := (Transfer.tr_eq _ _ _ (iconst q27 (std true)) _ _ q69 q73 :); have q77 := (fun (q75 : ShelfModel.Sample) => q0 _ _ (q24
                                           (q31.run q75)) (q25 (q31.run q75)) (q32 q75) :); (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q74 q77) :) :); (Transfer.discharge _ _ q34 _ _ q30 q79 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage (Type 1) Type) q80 :) :); (Transfer.dischargeProof _ _ _ b _ q22 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                           (@Transfer.tr_std q1 Type ℕ) q83 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q4 q85 :)
                                         exact Transfer.doneClose _ _ q87); clear b; intro capture capture b capture capture); simp [b]]
      exact (t.covers hs hm).mask_true
    unfold D; rw [e]; ext; simp
  have mono : (D 0).dim ≤ (D a.n).dim := by
    refine Legal.ascend (f := fun k => (D k).dim) (by unfold D c; exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Obj.Sub.legal_dim J) (legal_auto (Y t s m) J)) (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_inf J) (legal_auto
      (Y t s m) J)) (legal_auto U J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J) (legal_auto (Y t s m) J)) (legal_auto (Y t s m) J)) (Plot.app (Plot.app (Plot.app (legal_proj t J) (legal_auto s J)) (legal_auto m J))
      (Transfer.Prog.plot_read ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × (ρ.1.2 → ℕ)) × ℕ) (fun ρ => ρ.1.1.1.2 → Bool) (fun ρ j => decide (ρ.1.1.2 (ρ.1.2 j) < ρ.2)) (Transfer.Prog.plot_push
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × (ρ.1.2 → ℕ)) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) (fun ρ => ρ.1.2 → ℕ) (Line z.L) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
      ℕ → ℕ) (Line (fixed ℕ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty z.toSettings.12) a.2) t.5) J) ‹Plot x›)))) (legal_auto V J))))
      (by simpa only [Stencil.I,hcard_hFin] using z.G.small_mod a.I) ?_
    intro k hk
    obtain ⟨i,rfl⟩ : ∃ i : a.I, hval i = k := by
      (suffices q0 : ∀ (k capture : ℕ), k < capture → ∃ (i : Fin capture), i.val = k from (by
          set_option backward.isDefEq.respectTransparency false in
          have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q25 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 a.n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
            have q24 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q19 := (fun (q11 : NSA.Obj.El (Stencil.I a)) (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → Fin (q4 (q9.run
            (q12.run i)))) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q4 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
            (Rep.reidx q5 q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin a.n) _ q11 _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 a.n q11) _ q16 :); (Transfer.tr_eq _ _
            (hval q11) _ _ _ q17 (Rep.reidx (Rep.reidx q3 q9) q12) :) :); have q20 := (Transfer.tr_ex (Stencil.I a) _ (fun i => hval i = k) (fun i i_1 => i_1.val = q2 (q9.run i)) (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ a.n q4 q5 q9))) q19 :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 _ _ (q10 q21) :); (Transfer.doneBase q9.stage _
            (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeProof _ _ _ hk _ q8 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
          exact Transfer.doneClose _ _ q29); clear k hk; intro k capture hk); exact ⟨⟨k,hk⟩,rfl⟩
    have e : t.proj s m (c (hval i+1)) = t.proj s m (c (hval i)) + t.P a s m i := by
      unfold P proj; rw [← t.lane_add hs hm]
      congr 1
      unfold c; (suffices q0 : ∀ (capture : Type), ∀ (x25 : DecidableEq capture), ∀ (x26 : ℕ → ℕ), ∀ (x27 : capture → ℕ), ∀ (x28 : ℕ), ∀ (x29 : Fin x28), @Eq (Matrix capture capture ℤ) (@Matrix.diagonal capture ℤ _ _ (fun (x30 : capture) =>
                   @ite ℤ (@Eq Bool ((fun (j : capture) => @decide (@LT.lt Nat instLTNat (x26 (x27 j)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val x28 x29) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))
                   (Nat.decLt (x26 (x27 j)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val x28 x29) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))) x30) true) _ 1 0)) ((Matrix.diagonal fun s => if (fun j =>
                   decide (x26 (x27 j) < x29.val)) s = true then 1 else 0) + Matrix.diagonal fun s => if ((fun k => decide (x26 k = x29.val)) ∘ x27) s = true then 1 else 0) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 _ _
                    let q4 := z.L
                    let q8 := DecEqObj q4
                    let q14 := Line (fixed ℕ)
                    let q21 := Line q4
                    let q27 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) (fun ρ => ρ.1.2 → ℕ) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ → ℕ) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                      (GermKit.U.standard Type) Transfer.Prog.empty q4) a.bucket) t.index
                    let q28 := hval i + 1
                    let q29 := Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × (ρ.1.2 → ℕ)) (fun ρ => ℕ) (fixed ℕ) q27 q28
                    let q30 := Swatch q4
                    have q59 := fun (q31 : ShelfModel.Stage) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q31)
                      (@Transfer.tr_std q31 Type ℕ) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q32 (@Transfer.tr_std q31 Type ℕ) :);
                      have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q58 := (fun (q35 : ShelfModel.Sample → ℕ → ℕ) (q36 : Rep q31 a.bucket q35) => have q56 := (fun (q37 : ShelfModel.Sample → Type)
                      (q38 : Rep q31 q4 q37) => have q54 := (fun (q39 : Reidx q31) (q40 : (i : ShelfModel.Sample) → q37 (q39.run i) → ℕ) (q41 : Rep q39.stage t.index q40) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type)
                      (GermKit.U.standard Type) _ z.L _ (fun i => q37 (q39.run i)) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx q31 _ _ _ q37 q38 q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) q14 _ a.bucket _
                      (fun i => q35 (q39.run i)) q44 (Rep.reidx q36 q39) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q21 _ t.index _ q40 q45 q41 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type)
                      (GermKit.U.standard Type) _ q4 _ (fun i => q37 (q39.run i)) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx q31 _ _ _ q37 q38 q39) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type)
                      (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q48 (@Transfer.tr_std q39.stage Type Bool) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q49 :); have q52 := (fun
                      (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q39.stage q28 q42) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ q42 q46 q43 :); have q51 := (@Transfer.Prog.fits q39.stage
                      ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × (ρ.1.2 → ℕ)) × ℕ) (fun ρ => ρ.1.1.1.2 → Bool) (fun ρ j => decide (ρ.1.1.2 (ρ.1.2 j) < ρ.2)) q29 q30 (fun i => ⟨⟨⟨⟨PUnit.unit, q37 (q39.run i)⟩, q35
                      (q39.run i)⟩, q40 i⟩, q42 i⟩) q47 q50 :); (Transfer.doneBase q39.stage _ q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39.stage Type ℕ) q52 :) :); (Transfer.discharge _ _ q21 _ _
                      (@Transfer.Prog.rep_readType q31 _ _ _ _ (@Transfer.Prog.models_push q31 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q31 (PUnit.{1}) _ _ _ q4 _ q37 (@Transfer.Prog.models_empty q31) q38)
                      (@Transfer.tr_std q31 Type ℕ))) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 1) Type) q56 :) :); (Transfer.dischargeFixed _ _ q14 _ _ q34 q58 :)
                    have q60 := Transfer.doneClose _ _ q59
                    let q61 := Transfer.Prog.read ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × (ρ.1.2 → ℕ)) × ℕ) (fun ρ => ρ.1.1.1.2 → Bool) (fun ρ j => decide (ρ.1.1.2 (ρ.1.2 j) < ρ.2)) q29 q30 q60
                    let q76 := Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × (ρ.1.2 → ℕ)) (fun ρ => ℕ) (fixed ℕ) q27 (hval i)
                    have q105 := fun (q77 : ShelfModel.Stage) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q77)
                      (@Transfer.tr_std q77 Type ℕ) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q78 (@Transfer.tr_std q77 Type ℕ) :);
                      have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q104 := (fun (q81 : ShelfModel.Sample → ℕ → ℕ) (q82 : Rep q77 a.bucket q81) => have q102 := (fun (q83 : ShelfModel.Sample → Type)
                      (q84 : Rep q77 q4 q83) => have q100 := (fun (q85 : Reidx q77) (q86 : (i : ShelfModel.Sample) → q83 (q85.run i) → ℕ) (q87 : Rep q85.stage t.index q86) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type)
                      (GermKit.U.standard Type) _ z.L _ (fun i => q83 (q85.run i)) (@Transfer.Prog.models_empty q85.stage) (@Rep.reidx q77 _ _ _ q83 q84 q85) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) q14 _ a.bucket _
                      (fun i => q81 (q85.run i)) q90 (Rep.reidx q82 q85) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q21 _ t.index _ q86 q91 q87 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type)
                      (GermKit.U.standard Type) _ q4 _ (fun i => q83 (q85.run i)) (@Transfer.Prog.models_empty q85.stage) (@Rep.reidx q77 _ _ _ q83 q84 q85) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type)
                      (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q94 (@Transfer.tr_std q85.stage Type Bool) :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q95 :); have q98 := (fun
                      (q88 : ShelfModel.Sample → ℕ) (q89 : Rep q85.stage (hval i) q88) => have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ q88 q92 q89 :); have q97 := (@Transfer.Prog.fits q85.stage
                      ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × (ρ.1.2 → ℕ)) × ℕ) (fun ρ => ρ.1.1.1.2 → Bool) (fun ρ j => decide (ρ.1.1.2 (ρ.1.2 j) < ρ.2)) q76 q30 (fun i => ⟨⟨⟨⟨PUnit.unit, q83 (q85.run i)⟩, q81
                      (q85.run i)⟩, q86 i⟩, q88 i⟩) q93 q96 :); (Transfer.doneBase q85.stage _ q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85.stage Type ℕ) q98 :) :); (Transfer.discharge _ _ q21 _ _
                      (@Transfer.Prog.rep_readType q77 _ _ _ _ (@Transfer.Prog.models_push q77 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q77 (PUnit.{1}) _ _ _ q4 _ q83 (@Transfer.Prog.models_empty q77) q84)
                      (@Transfer.tr_std q77 Type ℕ))) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77 (Type 1) Type) q102 :) :); (Transfer.dischargeFixed _ _ q14 _ _ q80 q104 :)
                    have q106 := Transfer.doneClose _ _ q105
                    let q107 := Transfer.Prog.read ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → ℕ)) × (ρ.1.2 → ℕ)) × ℕ) (fun ρ => ρ.1.1.1.2 → Bool) (fun ρ j => decide (ρ.1.1.2 (ρ.1.2 j) < ρ.2)) q76 q30 q106
                    let q108 := zMask q107
                    have q109 := @HMatrix.instAddEl._proof_1 q4 q4 ℤ Int.instAdd q108 (zMask (tile t a i))
                    let q112 := HMatrix q4 q4 ℤ
                    have q134 := fun (q114 : ShelfModel.Stage) => have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q114)
                      (@Transfer.tr_std q114 Type ℕ) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q115 (@Transfer.tr_std q114 Type ℕ) :);
                      have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q116 :); have q133 := (fun (q118 : ShelfModel.Sample → ℕ → ℕ) (q119 : Rep q114 a.bucket q118) => have q131 := (fun (q120 : ShelfModel.Sample → ℕ)
                      (q121 : Rep q114 a.n q120) => have q129 := (fun (q122 : Reidx q114) (q123 : (i : ShelfModel.Sample) → Fin (q120 (q122.run i))) (q124 : Rep q122.stage i q123) => have q125 := (Transfer.Prog.models_push _ (fun ρ =>
                      ℕ → ℕ) q14 _ a.bucket _ (fun i => q118 (q122.run i)) (@Transfer.Prog.models_empty q122.stage) (Rep.reidx q119 q122) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q120
                      (q122.run i)) q125 (Rep.reidx q121 q122) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Stencil.I a) _ i _ q123 q126 q124 :); have q128 := (Transfer.Prog.fits _ (fun ρ => ℕ → Bool) (fun ρ k => decide
                      (ρ.1.1.2 k = ρ.2.val)) _ Button _ q127 (@Transfer.tr_std q122.stage Type (ℕ → Bool)) :); (Transfer.doneBase q122.stage _ q128 :) :); (Transfer.discharge _ _ (Stencil.I a) _ _ (@Transfer.Prog.rep_readType q114 _ _ _ _
                      (@Transfer.Prog.models_push q114 (PUnit.{1}) _ _ _ _ _ q120 (@Transfer.Prog.models_empty q114) q121)) q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q114 Type ℕ) q131 :) :);
                      (Transfer.dischargeFixed _ _ q14 _ _ q117 q133 :)
                    have q160 := fun (q1 : ShelfModel.Stage) => have q158 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q156 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run i)))
                      (q7 : Rep q5.stage (I := q8) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run i))) idxDec q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ)
                      (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage Type ℕ) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q9
                      (@Transfer.tr_std q5.stage Type ℕ) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2
                      (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 _ _ _ q2 q3 q5) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q15
                      (@Transfer.tr_std q5.stage Type ℕ) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q155 := (fun (q12 : ShelfModel.Sample → ℕ → ℕ) (q13 : Rep q5.stage a.bucket q12) =>
                      have q154 := (fun (q18 : Reidx q5.stage) (q19 : (i : ShelfModel.Sample) → q2 (q5.run (q18.run i)) → ℕ) (q20 : Rep q18.stage t.index q19) => have q152 := (fun (q22 : ShelfModel.Sample → ℕ)
                      (q23 : Rep q18.stage a.n q22) => have q150 := (fun (q24 : Reidx q18.stage) (q25 : (i : ShelfModel.Sample) → Fin (q22 (q24.run i))) (q26 : Rep q24.stage i q25) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type)
                      (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q18.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q5) q18) q24) :);
                      have q63 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) q8 _ idxDec _ (fun i => q6 (q18.run (q24.run i))) q62 (Rep.reidx (Rep.reidx q7 q18) q24) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type)
                      (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q5.run (q18.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q5) q18) q24) :);
                      have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) q14 _ a.bucket _ (fun i => q12 (q18.run (q24.run i))) q64 (Rep.reidx (Rep.reidx q13 q18) q24) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
                      ρ.1.2 → ℕ) q21 _ t.index _ (fun i => q19 (q24.run i)) q65 (Rep.reidx q20 q24) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q22 (q24.run i))
                      (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q23 q24) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin a.n) _ i _ q25 q67 q26 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@hval._proof_1 a.n i) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q25 i).val) (@Transfer.Prog.models_empty q24.stage) q69 :);
                      have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q70 (@Transfer.tr_std q24.stage ℕ 1) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat
                      (hval i) 1) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => (q25 i).val + 1) q66 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q30 _ q61 _
                      (fun i j => decide (q12 (q18.run (q24.run i)) (q19 (q24.run i) j) < (q25 i).val + 1)) q63 (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q73) :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@zMask._proof_1 q4 qi1 q61) _ q74 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q18.run (q24.run i)))) q62 (@Rep.reidx _ _ _ _ _
                      (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q5) q18) q24) :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@zMask._proof_1 q4 qi1 q107) _ (@Transfer.Prog.models_push _ _ _ q30 _ q107 _ _ q63
                      (@Transfer.Prog.rep_read _ _ _ _ q76 q30 q106 _ (@Transfer.Prog.models_push _ _ _ _ q27 _ _ _ q66 q69))) :); have q113 := (@Transfer.Prog.models_push q24.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                      Matrix ρ.1.2 ρ.2 ℤ) q112 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q108
                      (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q18.run (q24.run i)))⟩, q2 (q5.run (q18.run (q24.run i)))⟩) (fun i => Matrix.diagonal fun s => if decide (q12 (q18.run (q24.run i)) (q19
                      (q24.run i) s) < (q25 i).val) = true then 1 else 0) q110 q111 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) q14 _ a.bucket _ (fun i => q12 (q18.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage)
                      (Rep.reidx (Rep.reidx q13 q18) q24) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q22 (q24.run i)) q135 (Rep.reidx q23 q24) :); have q137 := (Transfer.Prog.models_push _
                      (fun ρ => Fin ρ.2) (Stencil.I a) _ i _ q25 q136 q26 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q134) _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _
                      (Stencil.switch a i) _ (fun i k => decide (q12 (q18.run (q24.run i)) k = (q25 i).val)) q62 q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q21 _ t.index _ (fun i => q19 (q24.run i)) q139
                      (Rep.reidx q20 q24) :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@select._proof_1 q4 t.index (Stencil.switch a i)) _ q140 :); have q142 := (@Transfer.Prog.models_push q24.stage
                      ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) q30 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                      (GermKit.U.standard Type) Transfer.Prog.empty q4) idxDec) (tile t a i) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q18.run (q24.run i)))⟩, q6 (q18.run (q24.run i))⟩) (fun i => (fun k => decide (q12 (q18.run
                      (q24.run i)) k = (q25 i).val)) ∘ q19 (q24.run i)) q63 q141 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@zMask._proof_1 q4 qi1 (tile t a i)) _ q142 :); have q144 := (@Transfer.Prog.models_push q24.stage
                      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ℤ) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ℤ) q112 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) q112 (Transfer.Prog.push
                      ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q108) (zMask (tile t a i)) (fun i =>
                      ⟨⟨⟨PUnit.unit, q2 (q5.run (q18.run (q24.run i)))⟩, q2 (q5.run (q18.run (q24.run i)))⟩, Matrix.diagonal fun s => if decide (q12 (q18.run (q24.run i)) (q19 (q24.run i) s) < (q25 i).val) = true then 1 else 0⟩) (fun i =>
                      Matrix.diagonal fun s => if ((fun k => decide (q12 (q18.run (q24.run i)) k = (q25 i).val)) ∘ q19 (q24.run i)) s = true then 1 else 0) q113 q143 :); have q145 := (Transfer.tr_eq _ _ (zMask q61) _ _ _ q75
                      (Transfer.Prog.rep_read _ _ _ _ _ q109 _ q144) :); have q148 := (fun (q146 : ShelfModel.Sample) => q0 (q2 (q5.run (q18.run (q24.run q146)))) (q6 (q18.run (q24.run q146))) (q12 (q18.run (q24.run q146))) (q19
                      (q24.run q146)) (q22 (q24.run q146)) (q25 q146) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q145 q148) :) :); (Transfer.discharge _ _ (Stencil.I a) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q22 (@Transfer.Prog.models_empty _) q23)) q150 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℕ) q152 :) :);
                      (Transfer.discharge _ _ q21 _ _ q17 q154 :) :); (Transfer.dischargeFixed _ _ q14 _ _ q11 q155 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                      (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q158 :)
                    exact Transfer.doneClose _ _ q160); clear i hk; intro capture capture capture capture capture i); ext; simp [Matrix.diagonal_apply]; split_ifs <;> omega
    refine Obj.Sub.dim_mono ?_
    rw [Obj.Sub.le_iff]
    intro y
    simp only [D, Obj.Sub.mem_inf, Hom.mem_preimage, e, Hom.add_apply]
    exact fun ⟨g,w⟩ => ⟨g, V.add_mem w (Hom.mem_preimage.mp (Obj.Sub.meet_le _ i g))⟩
  rw [first,last] at mono
  have k := Obj.Sub.eq_of_le_of_dim_ge inf_le_left mono
  have u : U ≤ V := by rw [← k]; exact inf_le_right
  apply u; rw [Obj.Sub.mem_meet (hU := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J) (legal_auto (Y t s m) J)) (legal_auto (Y t s m) J)) (Plot.app (Plot.app (Plot.app
                                            (legal_P t a J) (legal_auto s J)) (legal_auto m J)) ‹Plot x›)) (legal_auto V J))]; exact fun i => Hom.mem_preimage.mpr (h i)

lemma map_mem_of_P [z.G.Small a.I] {X : z.H.Obj}
    {f : t.Y s m ⟶ₕ X} {V : X.Sub} {x : (t.Y s m).El ⊤}
    (h : ∀ i, f (t.P a s m i x) ∈ₕ V) : f x ∈ₕ V :=
  Hom.mem_preimage.mp (t.mem_of_P a hs hm (fun i => Hom.mem_preimage.mpr (h i)))
