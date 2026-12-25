-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Shield.Triangle
public import OAI.NumberTheory.EllipticRank.Shield.Spin
public import OAI.NumberTheory.RankCircuits.HX.Leak

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

abbrev out (a : Stencil) (i : a.I) := t.cut (a.atTime i)
abbrev spot (a : Stencil) (i : a.I) := t.can (t.out a i)

abbrev twist := t.lane t.s .sep t.B
abbrev pull := t.twist.comp (t.hw t.s)
abbrev push := (t.gw t.s).comp t.encode

variable (a : Stencil)

abbrev row (f : t.Can.End) (i : a.I) : t.Can ⟶ₕ t.spot a i :=
  (t.trim (a.atTime i)).comp ((t.P a t.s .canon i).comp f)

lemma legal_out : Legal (t.out a) := by unfold out; exact fun I => plot_fun fun J r x a_1 => Plot.app (legal_cut t J) (Plot.app (legal_ieval_const a.time J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ)
  (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty a.n) J) ‹Plot x›)))
lemma legal_spot : Legal (t.spot a) := by unfold spot; exact fun I => plot_fun fun J r x a_1 => Plot.app (legal_can t J) (Plot.app (legal_out t a J) ‹Plot x›)
lemma legal_row : Legal (t.row a) := by unfold row; exact fun I => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_1) (legal_auto (Can t) J_1)) (legal_auto
                                          (Plates.Y z t.s t.p Mode.canon) J_1)) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_1) (Plot.app (legal_cut t J_1) (Plot.app (legal_ieval_const a.time J_1) (Transfer.Prog.plot_read
                                          ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                          (fixed ℕ) Transfer.Prog.empty a.n) J_1) ‹Plot x_1›))))) (legal_auto t.p J_1)) (legal_auto Mode.canon J_1))) (Plot.app (legal_trim t J_1) (Plot.app (legal_ieval_const a.time J_1)
                                          (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
                                          (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty a.n) J_1) ‹Plot x_1›))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_1) (legal_auto (Can t) J_1))
  (legal_auto (Y t t.s Mode.canon) J_1)) (legal_auto (Y t t.s Mode.canon) J_1)) (Plot.app (Plot.app (Plot.app (legal_P t a J_1) (legal_auto t.s J_1)) (legal_auto Mode.canon J_1)) ‹Plot x_1›)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
  (legal_ieval_const r J_1) (plot_id J_1))))

variable [z.G.Small a.I]

/-- Canonical probe. -/
def K : t.Can.Sub := (Hom.pi (t.row a 1)).ker

/-- Separated probe. -/
def Q : t.Sep.Sub := (t.R t.s).preimage (t.K a)

/-- Probe rank. -/
def scan (f : t.Can.End) : z.G.R := f.range.leak (t.K a)

abbrev vol := t.scan a 1
abbrev cost := t.scan a (t.walk t.s)

abbrev gated (s) := (t.lane s .canon t.B).comp (t.tilt s)

abbrev fee := t.scan a (t.gated t.s)

lemma mem_K {x : t.Can.El ⊤} :
    x ∈ₕ t.K a ↔ ∀ i, t.P a t.s .canon i x ∈ₕ t.tail (a.atTime i) := by
  rw [K, mem_pi_ker (hY := by exact fun I => legal_spot t a I) (hf := by exact fun I => Plot.app (legal_row t a I) (legal_auto 1 I))]
  simp [row, tail, Plates.tailY, trim, cut]

lemma scan_rank (f) : t.scan a f = (Hom.pi (t.row a f)).rank := by
  have ker : (Hom.pi (t.row a f)).ker = f.preimage (t.K a) := by
    ext
    rw [mem_pi_ker (hY := by exact fun I => legal_spot t a I) (hf := by exact fun I => Plot.app (legal_row t a I) (legal_auto f I)), Hom.mem_preimage, t.mem_K]
    simp [row, tail, Plates.tailY, trim, cut]
  rw [scan, Hom.range, Hom.leak_image, ← ker, Obj.Sub.top_leak]
  exact sub_eq_of_eq_add' (ker_rank _).symm

lemma dim_K : (t.K a).dim + t.vol a = t.Can.dim := by
  rw [vol,t.scan_rank]
  exact ker_rank _

variable [Pages z]

lemma mem_Q {x : t.Sep.El ⊤} :
    x ∈ₕ t.Q a ↔ ∀ i,
      t.R t.s (t.P a t.s .sep i x) ∈ₕ t.tail (a.atTime i) := by
  rw [Q, Hom.mem_preimage, t.mem_K]
  refine forall_congr' fun i => ?_
  rw [← Hom.comp_apply, ← t.R_lane le_rfl, Hom.comp_apply]

lemma K_mono {b : Stencil} [z.G.Small b.I] (h : ∀ k, a.depth k ≤ b.depth k) :
    t.K b ≤ t.K a := by
  rw [Obj.Sub.le_iff]
  intro x hx
  rw [t.mem_K] at hx ⊢
  intro i
  apply t.map_mem_of_P b t.live z.valid_canon
  intro j
  rcases le_or_gt (a.atTime i) (b.atTime j) with le | gt
  · exact t.tail_anti le (t.lane_tail _ (hx j))
  suffices (t.P a t.s .canon i).comp (t.P b t.s .canon j) = 0 by
    rw [← Hom.comp_apply, this]; simp
  have disj (k) : t.tile a i k = std true → t.tile b j k ≠ std true := by
    intro r l
    rw [← t.depth a r, ← t.depth b l] at gt
    exact gt.not_ge (h _)
  unfold P proj
  rw [← t.lane_mul t.live z.valid_canon, ← t.lane_zero t.live z.valid_canon]
  congr 1
  (suffices q0 : ∀ (capture : Type), ∀ (x19 : ℕ → ℕ), ∀ (x20 : ℕ), ∀ (x21 : Fin x20), ∀ (x22 : capture → ℕ), ∀ (x23 : ℕ → ℕ), ∀ (x24 : ℕ), ∀ (x25 : Fin x24), (∀ (k : capture), ((fun k => decide
     (x19 k = x21.val)) ∘ x22) k = true → ¬((fun k => decide (x23 k = x25.val)) ∘ x22) k = true) → ∀ (x27 : Fintype capture), ∀ (x28 : DecidableEq capture), @Eq (Matrix capture capture ℤ) (@HMul.hMul (Matrix capture capture ℤ)
     (Matrix capture capture ℤ) (Matrix capture capture ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (Matrix.diagonal fun s => if ((fun k =>
     decide (x19 k = x21.val)) ∘ x22) s = true then 1 else 0) (Matrix.diagonal fun s => if ((fun k => decide (x23 k = x25.val)) ∘ x22) s = true then 1 else 0)) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _ _
      let q4 := GermKit.U.standard Type
      let q5 := z.L
      let q11 := Line (fixed ℕ)
      let q23 := Line q5
      let q38 := tile t a i
      let q51 := Arr q5 (fixed Bool)
      let q52 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5
      let q53 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q52 (fixed Bool)
      let q58 := tile t b j
      let q81 := FintObj q5
      let q85 := DecEqObj q5
      let q86 := zMask q38
      have q87 := @HMatrix.mul._proof_1 q5 q5 q5 ℤ Int.instSemiring qi1 q86 (zMask q58)
      let q102 := Swatch q5
      let q103 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) q85 q52 idxDec
      let q106 := HMatrix q5 q5 ℤ
      let q107 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) q81 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q4 q52 q5) q5) idxFin
      have q121 := @HMatrix.instZeroEl._proof_1 q5 q5 ℤ instMulZeroClassOfSemiring.toZero
      have q144 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q6 (@Transfer.tr_std q1 Type ℕ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q142 := (fun
        (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q141 := (fun (q9 : ShelfModel.Sample → ℕ → ℕ) (q10 : Rep q1 a.bucket q9) => have q139 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q1 a.n q12) => have q137 := (fun
        (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Fin (q12 (q14.run i))) (q16 : Rep q14.stage i q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q14.run i))
        (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q17 (@Transfer.tr_std q14.stage Type ℕ) :);
        have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q136 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → q2 (q14.run (q20.run i)) → ℕ) (q22 : Rep q20.stage t.index q21) =>
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage Type ℕ) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (fixed ℕ) _ (fun i => ℕ) q24 (@Transfer.tr_std q20.stage Type ℕ) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q135 := (fun (q27 : ShelfModel.Sample → ℕ → ℕ)
        (q28 : Rep q20.stage b.bucket q27) => have q133 := (fun (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q20.stage b.n q29) => have q131 := (fun (q31 : Reidx q20.stage) (q32 : (i : ShelfModel.Sample) → Fin (q29 (q31.run i)))
        (q33 : Rep q31.stage j q32) => have q42 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q14) q20) q31 :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q14) q20) q31 :); have q71 := (fun (q34 : NSA.Obj.El q5) (q35 : Reidx q31.stage)
        (q36 : (i : ShelfModel.Sample) → q2 (q14.run (q20.run (q31.run (q35.run i))))) (q37 : Rep q35.stage q34 q36) => have q39 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx q1 q4 _ _ q2 q3 q14) q20) q31) q35 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q14.run (q20.run (q31.run (q35.run i))))) (@Transfer.Prog.models_empty q35.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (fixed Bool) _ (fun i => Bool) q40 (@Transfer.tr_std q35.stage Type Bool) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) q11 _ a.bucket _ (fun i => q9 (q14.run (q20.run (q31.run (q35.run i)))))
        (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q42 q35) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q12 (q14.run (q20.run (q31.run (q35.run i))))) q43 (Rep.reidx q44 q35) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Stencil.I a) _ i _ (fun i => q15 (q20.run (q31.run (q35.run i)))) q45 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q15 q16 q20) q31) q35) :);
        have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Stencil.switch._proof_1 a i) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ (Stencil.switch a i) _ (fun i k => decide (q9 (q14.run (q20.run (q31.run
        (q35.run i)))) k = (q15 (q20.run (q31.run (q35.run i)))).val)) q40 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q23 _ t.index _ (fun i => q21 (q31.run (q35.run i))) q48 (@Rep.reidx _ q23 _ t.index _
        (@Rep.reidx _ q23 _ t.index q21 q22 q31) q35) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@select._proof_1 q5 t.index (Stencil.switch a i)) _ q49 :); have q54 := (@Transfer.Prog.models_push q35.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q51 q53 q38 (fun i => ⟨⟨PUnit.unit, q2 (q14.run (q20.run (q31.run (q35.run i))))⟩, Bool⟩) (fun i => (fun k => decide (q9 (q14.run (q20.run (q31.run (q35.run i)))) k = (q15
        (q20.run (q31.run (q35.run i)))).val)) ∘ q21 (q31.run (q35.run i))) q41 q50 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q5 _ q34 _ q36 q54 q37 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5
        (fixed Bool) q38 q34) _ q55 :); have q57 := (Transfer.tr_eq _ _ (ieval q38 q34) _ _ _ q56 (@Transfer.tr_std q35.stage Bool true) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) q11 _ b.bucket _ (fun i => q27 (q31.run
        (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q28 q31) q35) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b.n _ (fun i => q29 (q31.run (q35.run i))) q59 (Rep.reidx
        (Rep.reidx q30 q31) q35) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Stencil.I b) _ j _ (fun i => q32 (q35.run i)) q60 (Rep.reidx q33 q35) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
        (Stencil.switch._proof_1 b j) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ (Stencil.switch b j) _ (fun i k => decide (q27 (q31.run (q35.run i)) k = (q32 (q35.run i)).val)) q40 q62 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q23 _ t.index _ (fun i => q21 (q31.run (q35.run i))) q63 (@Rep.reidx _ q23 _ t.index _ (@Rep.reidx _ q23 _ t.index q21 q22 q31) q35) :);
        have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@select._proof_1 q5 t.index (Stencil.switch b j)) _ q64 :); have q66 := (@Transfer.Prog.models_push q35.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q51 q53 q58
        (fun i => ⟨⟨PUnit.unit, q2 (q14.run (q20.run (q31.run (q35.run i))))⟩, Bool⟩) (fun i => (fun k => decide (q27 (q31.run (q35.run i)) k = (q32 (q35.run i)).val)) ∘ q21 (q31.run (q35.run i))) q41 q65 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q5 _ q34 _ q36 q66 q37 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 (fixed Bool) q58 q34) _ q67 :); have q69 := (Transfer.tr_eq _ _
        (ieval q58 q34) _ _ _ q68 (@Transfer.tr_std q35.stage Bool true) :); (Transfer.tr_arrow _ _ _ _ q57 (Transfer.tr_not _ _ q69) :) :); have q72 := (Transfer.tr_all _ _ (fun k => ieval q38 k = std true → ieval q58 k ≠ std true)
        (fun i k => ((fun k => decide (q9 (q14.run (q20.run (q31.run i))) k = (q15 (q20.run (q31.run i))).val)) ∘ q21 (q31.run i)) k = true → ¬((fun k => decide (q27 (q31.run i) k = (q32 i).val)) ∘ q21 (q31.run i)) k = true)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx q1 q4 _ _ q2 q3 q14) q20) q31) q71 :); have q130 := (fun (q73 : Reidx q31.stage) (q74 : ∀ (i : ShelfModel.Sample) (k : q2 (q14.run (q20.run (q31.run
        (q73.run i))))), ((fun k => decide (q9 (q14.run (q20.run (q31.run (q73.run i)))) k = (q15 (q20.run (q31.run (q73.run i)))).val)) ∘ q21 (q31.run (q73.run i))) k = true → ¬((fun k => decide (q27 (q31.run (q73.run i)) k = (q32
        (q73.run i)).val)) ∘ q21 (q31.run (q73.run i))) k = true) => have q75 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx q1 q4 _ _ q2 q3 q14) q20) q31) q73 :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q14.run (q20.run (q31.run (q73.run i))))) (@Transfer.Prog.models_empty q73.stage) q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Fintype ρ.2) _ _ q76 :); have q129 := (fun
        (q78 : Reidx q73.stage) (q79 : (i : ShelfModel.Sample) → Fintype (q2 (q14.run (q20.run (q31.run (q73.run (q78.run i))))))) (q80 : Rep q78.stage (I := q81) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q14.run (q20.run (q31.run
        (q73.run (q78.run i))))))) idxFin q79) => have q94 := (Rep.reidx (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q15 q16 q20) q31) q73) q78 :); have q109 := (Rep.reidx (Rep.reidx (Rep.reidx q28 q31) q73) q78 :);
        have q111 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q31) q73) q78 :); have q127 := (fun (q82 : Reidx q78.stage) (q83 : (i : ShelfModel.Sample) → DecidableEq (q2 (q14.run (q20.run (q31.run (q73.run (q78.run (q82.run i))))))))
        (q84 : Rep q82.stage (I := q85) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q14.run (q20.run (q31.run (q73.run (q78.run (q82.run i)))))))) idxDec q83) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q2 (q14.run (q20.run (q31.run (q73.run (q78.run (q82.run i))))))) (@Transfer.Prog.models_empty q82.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q75 q78) q82) :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q14.run (q20.run (q31.run (q73.run (q78.run (q82.run i))))))) q88 (Rep.reidx (@Rep.reidx _ q4 _ _ _ q75 q78) q82) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2
        (q14.run (q20.run (q31.run (q73.run (q78.run (q82.run i))))))) q89 (Rep.reidx (@Rep.reidx _ q4 _ _ _ q75 q78) q82) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) q81 _ idxFin _ (fun i => q79 (q82.run i)) q90
        (@Rep.reidx _ q81 _ _ q79 q80 q82) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) q11 _ a.bucket _ (fun i => q9 (q14.run (q20.run (q31.run (q73.run (q78.run (q82.run i))))))) (@Transfer.Prog.models_empty q82.stage)
        (@Rep.reidx _ q11 _ a.bucket _ (@Rep.reidx _ q11 _ a.bucket _ (@Rep.reidx _ q11 _ a.bucket _ q42 q73) q78) q82) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q12 (q14.run (q20.run (q31.run
        (q73.run (q78.run (q82.run i))))))) q92 (@Rep.reidx _ _ _ a.n _ (@Rep.reidx _ _ _ a.n _ (@Rep.reidx _ _ _ a.n _ q44 q73) q78) q82) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Stencil.I a) _ i _ (fun i => q15
        (q20.run (q31.run (q73.run (q78.run (q82.run i)))))) q93 (Rep.reidx q94 q82) :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Stencil.switch._proof_1 a i) _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ → Bool) Button _ (Stencil.switch a i) _ (fun i k => decide (q9 (q14.run (q20.run (q31.run (q73.run (q78.run (q82.run i)))))) k = (q15 (q20.run (q31.run (q73.run (q78.run (q82.run i)))))).val)) q88 q96 :); have q98 := (Rep.reidx
        (@Rep.reidx _ q23 _ t.index _ (@Rep.reidx _ q23 _ t.index _ (@Rep.reidx _ q23 _ t.index q21 q22 q31) q73) q78) q82 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q23 _ t.index _ (fun i => q21 (q31.run (q73.run
        (q78.run (q82.run i))))) q97 q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@select._proof_1 q5 t.index (Stencil.switch a i)) _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
        DecidableEq ρ.2) q85 _ idxDec _ q83 q88 q84 :); have q104 := (@Transfer.Prog.models_push q82.stage ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) q102 q103 q38 (fun i => ⟨⟨PUnit.unit, q2 (q14.run (q20.run
        (q31.run (q73.run (q78.run (q82.run i))))))⟩, q83 i⟩) (fun i => (fun k => decide (q9 (q14.run (q20.run (q31.run (q73.run (q78.run (q82.run i)))))) k = (q15 (q20.run (q31.run (q73.run (q78.run (q82.run i)))))).val)) ∘ q21 (q31.run
        (q73.run (q78.run (q82.run i))))) q101 q100 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@zMask._proof_1 q5 qi1 q38) _ q104 :); have q108 := (@Transfer.Prog.models_push q82.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q106 q107 q86 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q20.run (q31.run (q73.run (q78.run (q82.run i))))))⟩, q2 (q14.run
        (q20.run (q31.run (q73.run (q78.run (q82.run i))))))⟩, q2 (q14.run (q20.run (q31.run (q73.run (q78.run (q82.run i))))))⟩, q79 (q82.run i)⟩) (fun i => Matrix.diagonal fun s => if ((fun k => decide (q9 (q14.run (q20.run (q31.run
        (q73.run (q78.run (q82.run i)))))) k = (q15 (q20.run (q31.run (q73.run (q78.run (q82.run i)))))).val)) ∘ q21 (q31.run (q73.run (q78.run (q82.run i))))) s = true then 1 else 0) q91 q105 :); have q110 := (Transfer.Prog.models_push _
        (fun ρ => ℕ → ℕ) q11 _ b.bucket _ (fun i => q27 (q31.run (q73.run (q78.run (q82.run i))))) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx q109 q82) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b.n _
        (fun i => q29 (q31.run (q73.run (q78.run (q82.run i))))) q110 (Rep.reidx q111 q82) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Stencil.I b) _ j _ (fun i => q32 (q73.run (q78.run (q82.run i)))) q112
        (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q32 q33 q73) q78) q82) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (Stencil.switch._proof_1 b j) _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ → Bool) Button _ (Stencil.switch b j) _ (fun i k => decide (q27 (q31.run (q73.run (q78.run (q82.run i)))) k = (q32 (q73.run (q78.run (q82.run i)))).val)) q88 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℕ) q23 _ t.index _ (fun i => q21 (q31.run (q73.run (q78.run (q82.run i))))) q115 q98 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@select._proof_1 q5 t.index (Stencil.switch b j)) _ q116 :);
        have q118 := (@Transfer.Prog.models_push q82.stage ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) q102 q103 q58 (fun i => ⟨⟨PUnit.unit, q2 (q14.run (q20.run (q31.run (q73.run (q78.run
        (q82.run i))))))⟩, q83 i⟩) (fun i => (fun k => decide (q27 (q31.run (q73.run (q78.run (q82.run i)))) k = (q32 (q73.run (q78.run (q82.run i)))).val)) ∘ q21 (q31.run (q73.run (q78.run (q82.run i))))) q101 q117 :);
        have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@zMask._proof_1 q5 qi1 q58) _ q118 :); have q120 := (@Transfer.Prog.models_push q82.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q106 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q106 q107 q86) (zMask q58) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q20.run (q31.run (q73.run (q78.run
        (q82.run i))))))⟩, q2 (q14.run (q20.run (q31.run (q73.run (q78.run (q82.run i))))))⟩, q2 (q14.run (q20.run (q31.run (q73.run (q78.run (q82.run i))))))⟩, q79 (q82.run i)⟩, Matrix.diagonal fun s => if ((fun k => decide (q9 (q14.run
        (q20.run (q31.run (q73.run (q78.run (q82.run i)))))) k = (q15 (q20.run (q31.run (q73.run (q78.run (q82.run i)))))).val)) ∘ q21 (q31.run (q73.run (q78.run (q82.run i))))) s = true then 1 else 0⟩) (fun i => Matrix.diagonal fun s => if
        ((fun k => decide (q27 (q31.run (q73.run (q78.run (q82.run i)))) k = (q32 (q73.run (q78.run (q82.run i)))).val)) ∘ q21 (q31.run (q73.run (q78.run (q82.run i))))) s = true then 1 else 0) q108 q119 :); have q122 := (Transfer.tr_eq _ _
        (q86 * zMask q58) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q87 _ q120) (Transfer.Prog.rep_read _ _ _ _ _ q121 _ q89) :); have q125 := (fun (q123 : ShelfModel.Sample) => q0 _ _ _ _ _ _ _ _ (q74 (q78.run (q82.run q123))) (q79
        (q82.run q123)) (q83 q123) :); (Transfer.doneBase q82.stage _ (Transfer.finish _ _ q122 q125) :) :); (Transfer.discharge _ _ q85 _ _ (@Transfer.Prog.rep_readType _ _ _ q52 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ q75 q78))) q127 :) :); (Transfer.discharge _ _ q81 _ _ q77 q129 :) :); (Transfer.dischargeProof _ _ _ disj _ q72 q130 :) :); (Transfer.discharge _ _ (Stencil.I b) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q29 (@Transfer.Prog.models_empty q20.stage) q30)) q131 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q20.stage Type ℕ) q133 :) :); (Transfer.dischargeFixed _ _ q11 _ _ q26 q135 :) :); (Transfer.discharge _ _ q23 _ _ q19 q136 :) :); (Transfer.discharge _ _ (Stencil.I a) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q12 (@Transfer.Prog.models_empty q1) q13)) q137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q139 :) :);
        (Transfer.dischargeFixed _ _ q11 _ _ q8 q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q142 :)
      exact Transfer.doneClose _ _ q144); clear i j gt disj; intro capture capture capture i capture capture capture j disj capture capture); ext; simp [Matrix.diagonal_apply]; grind

lemma Q_mono {b : Stencil} [z.G.Small b.I] (h : ∀ k, a.depth k ≤ b.depth k) :
    t.Q b ≤ t.Q a :=
  Hom.preimage_mono _ (t.K_mono a h)

lemma scan_mono {b : Stencil} [z.G.Small b.I] (h : ∀ k, a.depth k ≤ b.depth k)
    (f) : t.scan a f ≤ t.scan b f :=
  Obj.Sub.leak_anti_right _ (t.K_mono a h)

lemma dim_gap {b : Stencil} [z.G.Small b.I] (h : ∀ k, a.depth k ≤ b.depth k) :
    (t.Q a).dim - (t.Q b).dim ≤ t.vol b - t.vol a := by
  have d : (t.Q a).leak (t.Q b) ≤ (t.K a).leak (t.K b) :=
    Hom.leak_preimage_le ..
  rw [Obj.Sub.leak, Obj.Sub.leak, inf_eq_right.mpr (t.Q_mono a h),
    inf_eq_right.mpr (t.K_mono a h)] at d
  linarith only [d, t.dim_K a, t.dim_K b]

lemma vert_Q {M} (g : z.k.IntegralAt t.p M) (h : (t.vert M).Bijective)
    (cross : ∀ i, (t.P a t.s .canon i).comp (t.vv t.s .canon M) =
      (t.vv t.s .canon M).comp (t.P a t.s .canon i)) :
    (t.vert M).image (t.Q a) = t.Q a := by
  refine invariant_set h ?_
  rw [Hom.image_le_iff]
  intro x
  rw [Q, Hom.mem_preimage, Hom.mem_preimage, t.mem_K, t.mem_K,
    ← Hom.comp_apply (t.R t.s), t.R_v le_rfl g, Hom.comp_apply]
  intro hx i
  rw [← Hom.comp_apply, cross, Hom.comp_apply]
  exact t.v_tail _ g (hx i)

lemma W_Q : (t.lane t.s .sep t.W).image (t.Q a) = t.Q a :=
  t.vert_Q a ((z.ok_fromInt _).integralAt _) (t.W_bij t.live z.valid_sep)
    (fun _ => (t.W_lane t.live z.valid_canon _).symm)

lemma U_Q : (t.lane t.s .sep t.U).image (t.Q a) = t.Q a := by
  refine invariant_set (t.U_bij t.live z.valid_sep) ?_
  rw [Hom.image_le_iff]
  intro x
  rw [Q, Hom.mem_preimage, Hom.mem_preimage, t.mem_K, t.mem_K,
    ← Hom.comp_apply (t.R t.s), t.R_lane le_rfl, Hom.comp_apply]
  intro hx i
  rw [← Hom.comp_apply]
  apply t.map_mem_of_P a t.live z.valid_canon
  intro j
  rcases lt_or_ge (hval j) (hval i) with d | d
  · rw [← Hom.comp_apply, Hom.comp_assoc, t.U_zero t.live z.valid_canon a d]
    simp
  · rw [Hom.comp_apply]
    exact t.lane_tail _ (t.lane_tail _ (t.tail_anti (a.at_mono d) (hx j)))

lemma pull_push : t.pull.image (t.push.image (t.Q a)) = t.Q a := by
  nth_rw 1 [← t.U_Q a]
  change ((t.lane _ _ _).comp _).image (((t.gw _).comp (t.lane _ _ _)).image _) = _
  rw [Hom.image_comp (t.gw _), ← Hom.image_comp (t.lane ..), t.EU t.live z.valid_sep,
    ← Hom.image_comp _ (t.gw _), Hom.comp_assoc, t.hw_gw t.live, Hom.comp_id,
    ← Hom.image_comp, t.BN t.live z.valid_sep, t.W_Q a]

lemma cost_eq : t.cost a = t.wall.leak (t.Q a) := by
  rw [cost, scan, ← t.R_change le_rfl, Hom.range, Hom.image_comp, Hom.leak_image]
  rfl

lemma fee_eq : t.fee a = (t.pull.image t.wall).leak (t.Q a) := by
  have e : t.gated t.s = (t.R t.s).comp (t.pull.comp (t.change t.s)) := by
    rw [gated, tilt, ← Hom.comp_assoc, ← t.R_lane le_rfl, Hom.comp_assoc, pull, Hom.comp_assoc]
  rw [fee, scan, e, Hom.range, Hom.image_comp, Hom.image_comp, Hom.leak_image]
  rfl

lemma plain_loss :
    (t.Q a).leak t.wall = t.cost a + (t.Q a).dim - t.wall.dim := by
  rw [t.cost_eq, Obj.Sub.leak, Obj.Sub.leak, inf_comm]
  ring

lemma gated_loss :
    (t.push.image (t.Q a)).leak t.wall = t.fee a + (t.Q a).dim - t.wall.dim := by
  have h : t.pull.Injective :=
    (t.B_bij t.live z.valid_sep).1.comp (t.hw_bij t.live).1
  rw [t.fee_eq, ← h.leak_image, t.pull_push, Obj.Sub.leak, Obj.Sub.leak, inf_comm,
    h.dim_image]
  ring
