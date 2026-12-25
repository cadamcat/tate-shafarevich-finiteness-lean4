-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Basin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Params
variable [PrismAPI] {z : Params} {p : HPrime} {c : z.Cell p} {I J : NSA.Obj.{0}}

/-- Agreement modulo land. -/
def Same (X : z.Land p I) (x y : z.vec c I) : Prop :=
  x - y ∈ₗ X

namespace Same
variable {X Y : z.Land p I} {x y x' y' : z.vec c I}

lemma diff (h : Same X x y) : x - y ∈ₗ X := h

lemma refl : Same X x x := by simp [Same]

lemma symm (h : Same X x y) : Same X y x := by
  simpa [Same] using Land.holds_zero.sub h.diff

lemma trans (h : Same X x y) (k : Same X y y') : Same X x y' := by
  simpa [Same] using h.diff.add k.diff

lemma mono (h : Same X x y) (l : X ≤ Y) : Same Y x y := h.diff.mono l

lemma sub (h : Same X x y) (k : Same X x' y') : Same X (x-x') (y-y') := by
  rw [Same,sub_sub_sub_comm]
  exact h.diff.sub k.diff

lemma hit {r : z.Rod p I J} {V : z.Land p J}
    (h : Same X x y) (l : r.Sends X V) : Same V (r.hit x) (r.hit y) := by
  rw [Same,← Rod.hit_sub]
  exact l h.diff

lemma holds (h : Same X x y) : x ∈ₗ X ↔ y ∈ₗ X :=
  ⟨fun m => by simpa using h.symm.diff.add m,
   fun m => by simpa using h.diff.add m⟩

lemma zip {x y u v : z.yarn c} (h : Same z.sea x y) (k : Same z.sea u v) :
    Same z.sea (z.zip x u) (z.zip y v) := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2)
     (capture_4 : Type) {c : Atlas.Chip (capture_3 p)} {x y : Atlas.Chip.Vec c capture_4}, Atlas.landHas (Atlas.sea (capture_3 p) capture_4) (Atlas.vecSub x y) → ∀ {u v : Atlas.Chip.Vec c capture_4}, Atlas.landHas (Atlas.sea
     (capture_3 p) capture_4) (Atlas.vecSub u v) → Atlas.landHas (Atlas.sea (capture_3 p) (capture_4 ⊕ capture_4)) (Atlas.vecSub (Atlas.zip x u) (Atlas.zip y v)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q10 := fixed ℝ
      let q18 := atlases z
      let q19 := maps z
      let q22 := GermKit.U.standard Type
      let q23 := z.L
      let q33 := chip z p
      let q45 := yarn z c
      have q127 := @instSubElVec._proof_1 qi1 z p (twin z) c (Params.zip z x u) (Params.zip z y v)
      have q128 := @_root_.OAI.NumberTheory.RankCircuits.Square.Params.zip._proof_1 z qi1 p c x u
      have q135 := @_root_.OAI.NumberTheory.RankCircuits.Square.Params.zip._proof_1 z qi1 p c y v
      have q164 := fun (q1 : ShelfModel.Stage) => have q162 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q160 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q158 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q156 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q155 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
        (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (Rep.reidx q3 q15) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q24 (Rep.reidx q5 q15) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q15.run i)) q25 (Rep.reidx q7 q15) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q26 (Rep.reidx q9 q15) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q27 q17 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q28 :); have q153 := (fun (q20 : ShelfModel.Sample → Type)
        (q21 : Rep q15.stage q23 q20) => have q152 := (fun (q30 : Reidx q15.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q30.run i) (q4 (q15.run (q30.run i))))) (q32 : Rep q30.stage c q31) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q15) q30) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q30.run i))) q34 (Rep.reidx (Rep.reidx q5 q15) q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q15.run (q30.run i))) q35 (Rep.reidx (Rep.reidx q7 q15) q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q30.run i))) q36 (Rep.reidx (Rep.reidx q9 q15) q30) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q30.run i)) q37 (@Rep.reidx _ q18 _ q19 q16 q17 q30) :); have q39 := (Transfer.Prog.models_push _
        (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q33 _ c _ q31 q38 q32 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q23 _ (fun i => q20 (q30.run i)) q39 (Rep.reidx q21 q30) :); have q41 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q40 :); have q151 := (fun (q42 : Reidx q30.stage) (q43 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q31 (q42.run i)) (q20 (q30.run (q42.run i)))) (q44 : Rep q42.stage x q43) =>
        have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q30.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q15) q30) q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q30.run (q42.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q30) q42) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q30.run (q42.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q30) q42) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q30.run (q42.run i)))) q48 (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q30) q42) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _
        (fun i => q16 (q30.run (q42.run i))) q49 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q30) q42) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q33 _ c _ (fun i => q31 (q42.run i)) q50
        (@Rep.reidx _ q33 _ c q31 q32 q42) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q23 _ (fun i => q20 (q30.run (q42.run i))) q51 (Rep.reidx (Rep.reidx q21 q30) q42) :); have q53 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q52 :); have q150 := (fun (q54 : Reidx q42.stage) (q55 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q31 (q42.run (q54.run i))) (q20 (q30.run (q42.run (q54.run i)))))
        (q56 : Rep q54.stage y q55) => have q57 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q30) q42) q54 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q30) q42) q54 :); have q59 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q15) q30) q42) q54 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q30.run (q42.run (q54.run i)))))
        (@Transfer.Prog.models_empty q54.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q30.run (q42.run (q54.run i))))) q60 q58 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q30.run (q42.run (q54.run i))))) q61 q57 :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q30) q42) q54 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q30.run (q42.run (q54.run i))))) q62 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q30.run (q42.run (q54.run i)))) q64 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q30) q42) q54) :);
        have q66 := (Rep.reidx (Rep.reidx (Rep.reidx q21 q30) q42) q54 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q23 _ (fun i => q20 (q30.run (q42.run (q54.run i)))) q65 q66 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33 _ c _ (fun i => q31 (q42.run (q54.run i))) q67 (@Rep.reidx _ q33 _ c _ (@Rep.reidx _ q33 _ c q31 q32 q42) q54) :);
        have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@sea._proof_1 qi1 z p q23) _ q67 :); have q70 := (@Transfer.Prog.models_push q54.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel z p q23) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q22 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) q23) c) (sea z) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q42.run (q54.run i))))⟩, q4 (q15.run (q30.run (q42.run (q54.run i))))⟩, q6 (q15.run (q30.run
        (q42.run (q54.run i))))⟩, q8 (q15.run (q30.run (q42.run (q54.run i))))⟩, q16 (q30.run (q42.run (q54.run i)))⟩, q20 (q30.run (q42.run (q54.run i)))⟩, q31 (q42.run (q54.run i))⟩) (fun i => Atlas.sea (q16 (q30.run (q42.run
        (q54.run i))) (q4 (q15.run (q30.run (q42.run (q54.run i)))))) (q20 (q30.run (q42.run (q54.run i))))) q68 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubElVec._proof_1 qi1 z p q23 c x y) _
        (@Transfer.Prog.models_push _ _ _ _ _ y _ q55 (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q68 (@Rep.reidx _ q45 _ x q43 q44 q54)) q56) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2)
        (vec z c q23) _ (x - y) _ (fun i => Atlas.vecSub (q43 (q54.run i)) (q55 i)) q70 q71 :); have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q72 :); have q149 := (fun (q74 : Reidx q54.stage)
        (q75 : ∀ (i : ShelfModel.Sample), Atlas.landHas (Atlas.sea (q16 (q30.run (q42.run (q54.run (q74.run i)))) (q4 (q15.run (q30.run (q42.run (q54.run (q74.run i))))))) (q20 (q30.run (q42.run (q54.run (q74.run i)))))) (Atlas.vecSub (q43
        (q54.run (q74.run i))) (q55 (q74.run i)))) => have q76 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q30.run (q42.run (q54.run (q74.run i))))))
        (@Transfer.Prog.models_empty q74.stage) (@Rep.reidx _ _ _ _ _ q59 q74) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q30.run (q42.run (q54.run (q74.run i)))))) q76
        (Rep.reidx q58 q74) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q30.run (q42.run (q54.run (q74.run i)))))) q77 (Rep.reidx q57 q74) :); have q79 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q30.run (q42.run (q54.run (q74.run i)))))) q78 (@Rep.reidx _ q10 _ _ _ q63 q74) :); have q80 := (Rep.reidx (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _
        (@Rep.reidx _ q18 _ q19 q16 q17 q30) q42) q54) q74 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q30.run (q42.run (q54.run
        (q74.run i))))) q79 q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q33 _ c _ (fun i => q31 (q42.run (q54.run (q74.run i)))) q81 (@Rep.reidx _ q33 _ c _ (@Rep.reidx _ q33 _ c _
        (@Rep.reidx _ q33 _ c q31 q32 q42) q54) q74) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q23 _ (fun i => q20 (q30.run (q42.run (q54.run (q74.run i))))) q82 (Rep.reidx q66 q74) :);
        have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q83 :); have q148 := (fun (q85 : Reidx q74.stage) (q86 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q31 (q42.run (q54.run (q74.run (q85.run i))))) (q20
        (q30.run (q42.run (q54.run (q74.run (q85.run i))))))) (q87 : Rep q85.stage u q86) => have q88 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q30.run (q42.run (q54.run
        (q74.run (q85.run i))))))) (@Transfer.Prog.models_empty q85.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q59 q74) q85) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run
        (q30.run (q42.run (q54.run (q74.run (q85.run i))))))) q88 (Rep.reidx (Rep.reidx q58 q74) q85) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q30.run (q42.run (q54.run (q74.run
        (q85.run i))))))) q89 (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q74) q85) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run i))))))) q90
        (@Rep.reidx _ q10 _ _ _ (@Rep.reidx _ q10 _ _ _ q63 q74) q85) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q30.run (q42.run (q54.run (q74.run
        (q85.run i)))))) q91 (@Rep.reidx _ q18 _ q19 _ q80 q85) :); have q93 := (Rep.reidx (@Rep.reidx _ q33 _ c _ (@Rep.reidx _ q33 _ c _ (@Rep.reidx _ q33 _ c q31 q32 q42) q54) q74) q85 :); have q94 := (Transfer.Prog.models_push _
        (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q33 _ c _ (fun i => q31 (q42.run (q54.run (q74.run (q85.run i))))) q92 q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q23 _ (fun i => q20 (q30.run (q42.run (q54.run
        (q74.run (q85.run i)))))) q94 (@Rep.reidx _ q22 _ _ _ (Rep.reidx q66 q74) q85) :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q95 :); have q147 := (fun (q97 : Reidx q85.stage)
        (q98 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q31 (q42.run (q54.run (q74.run (q85.run (q97.run i)))))) (q20 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run i)))))))) (q99 : Rep q97.stage v q98) =>
        have q100 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run i)))))))) (@Transfer.Prog.models_empty q97.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q59 q74) q85) q97) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q30.run (q42.run (q54.run (q74.run
        (q85.run (q97.run i)))))))) q100 (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q58 q74) q85) q97) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q30.run (q42.run (q54.run (q74.run
        (q85.run (q97.run i)))))))) q101 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q74) q85) q97) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q30.run (q42.run (q54.run
        (q74.run (q85.run (q97.run i)))))))) q102 (@Rep.reidx _ q10 _ _ _ (@Rep.reidx _ q10 _ _ _ (@Rep.reidx _ q10 _ _ _ q63 q74) q85) q97) :); have q104 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run i))))))) q103 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _ q80 q85) q97) :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q23 _ (fun i => q20 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run i))))))) q104 (@Rep.reidx _ q22 _ _ _ (@Rep.reidx _ q22 _ _ _
        (Rep.reidx q66 q74) q85) q97) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33 _ c _ (fun i => q31 (q42.run (q54.run (q74.run (q85.run (q97.run i)))))) q105
        (@Rep.reidx _ q33 _ c _ q93 q97) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@sea._proof_1 qi1 z p q23) _ q105 :); have q108 := (@Transfer.Prog.models_push q97.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel z p q23) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q22 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) q23) c) (sea z) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run i)))))))⟩, q4 (q15.run (q30.run (q42.run (q54.run
        (q74.run (q85.run (q97.run i)))))))⟩, q6 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run i)))))))⟩, q8 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run i)))))))⟩, q16 (q30.run (q42.run (q54.run (q74.run
        (q85.run (q97.run i))))))⟩, q20 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run i))))))⟩, q31 (q42.run (q54.run (q74.run (q85.run (q97.run i)))))⟩) (fun i => Atlas.sea (q16 (q30.run (q42.run (q54.run (q74.run (q85.run
        (q97.run i)))))) (q4 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run i))))))))) (q20 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run i)))))))) q106 q107 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instSubElVec._proof_1 qi1 z p q23 c u v) _ (@Transfer.Prog.models_push _ _ _ _ _ v _ q98 (@Transfer.Prog.models_push _ _ _ _ _ u _ _ q106 (@Rep.reidx _ q45 _ u q86 q87 q97)) q99) :); have q110 := (Transfer.Prog.models_push _
        (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (vec z c q23) _ (u - v) _ (fun i => Atlas.vecSub (q86 (q97.run i)) (q98 i)) q108 q109 :); have q111 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q110 :);
        have q131 := (Rep.reidx (@Rep.reidx _ q45 _ x _ (@Rep.reidx _ q45 _ x _ (@Rep.reidx _ q45 _ x q43 q44 q54) q74) q85) q97 :); have q146 := (fun (q112 : Reidx q97.stage) (q113 : ∀ (i : ShelfModel.Sample), Atlas.landHas (Atlas.sea (q16
        (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))) (q4 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i)))))))))) (q20 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run
        (q112.run i))))))))) (Atlas.vecSub (q86 (q97.run (q112.run i))) (q98 (q112.run i)))) => have q114 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q59 q74) q85) q97) q112 :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i)))))))))
        (@Transfer.Prog.models_empty q112.stage) q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))))) q115
        (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q58 q74) q85) q97) q112) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q30.run (q42.run (q54.run (q74.run
        (q85.run (q97.run (q112.run i))))))))) q116 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q74) q85) q97) q112) :); have q118 := (Rep.reidx (@Rep.reidx _ q10 _ _ _ (@Rep.reidx _ q10 _ _ _
        (@Rep.reidx _ q10 _ _ _ q63 q74) q85) q97) q112 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))))) q117 q118 :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i)))))))) q119 (@Rep.reidx _ q18 _ q19 _
        (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _ q80 q85) q97) q112) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ z.L _ (fun i => q20 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run
        (q112.run i)))))))) (@Transfer.Prog.models_empty q112.stage) (@Rep.reidx _ q22 _ _ _ (@Rep.reidx _ q22 _ _ _ (@Rep.reidx _ q22 _ _ _ (Rep.reidx q66 q74) q85) q97) q112) :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.2 ⊕ ρ.2) _ _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ (twin z) _ (fun i => q20 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))) ⊕ q20 (q30.run (q42.run (q54.run (q74.run
        (q85.run (q97.run (q112.run i)))))))) q120 q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33 _ c _ (fun i => q31 (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))) q123
        (@Rep.reidx _ q33 _ c _ (@Rep.reidx _ q33 _ c _ q93 q97) q112) :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (@sea._proof_1 qi1 z p (twin z)) _ q123 :); have q126 := (@Transfer.Prog.models_push q112.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel z p (twin z)) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q22 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) (twin z)) c) (sea z) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))))⟩, q4 (q15.run (q30.run
        (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))))⟩, q6 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))))⟩, q8 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run
        (q112.run i))))))))⟩, q16 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i)))))))⟩, q20 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))) ⊕ q20 (q30.run (q42.run (q54.run (q74.run (q85.run
        (q97.run (q112.run i)))))))⟩, q31 (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))⟩) (fun i => Atlas.sea (q16 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))) (q4 (q15.run (q30.run (q42.run
        (q54.run (q74.run (q85.run (q97.run (q112.run i)))))))))) (q20 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))) ⊕ q20 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))))) q124 q125 :);
        have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ z.L _ (fun i => q20 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i)))))))) q120 (@Rep.reidx _ q22 _ _ _ (@Rep.reidx _ q22 _ _ _
        (@Rep.reidx _ q22 _ _ _ (Rep.reidx q66 q74) q85) q97) q112) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33 _ c _ (fun i => q31 (q42.run (q54.run (q74.run (q85.run (q97.run
        (q112.run i))))))) q129 (@Rep.reidx _ q33 _ c _ (@Rep.reidx _ q33 _ c _ q93 q97) q112) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.2) q45 _ x _ (fun i => q43 (q54.run (q74.run (q85.run (q97.run
        (q112.run i)))))) q130 (Rep.reidx q131 q112) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q45 _ u _ (fun i => q86 (q97.run (q112.run i))) q132 (@Rep.reidx _ q45 _ u _
        (@Rep.reidx _ q45 _ u q86 q87 q97) q112) :); have q134 := (@Transfer.Prog.models_push q112.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.2) (vec z c
        (twin z)) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q22 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) (twin z)) c) (Params.zip z x u) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))))⟩, q4 (q15.run
        (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))))⟩, q6 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))))⟩, q8 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run
        (q112.run i))))))))⟩, q16 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i)))))))⟩, q20 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))) ⊕ q20 (q30.run (q42.run (q54.run (q74.run (q85.run
        (q97.run (q112.run i)))))))⟩, q31 (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))⟩) (fun i => Atlas.zip (q43 (q54.run (q74.run (q85.run (q97.run (q112.run i)))))) (q86 (q97.run (q112.run i)))) q124
        (Transfer.Prog.rep_read _ _ _ _ _ q128 _ q133) :); have q136 := (Rep.reidx (@Rep.reidx _ q45 _ y _ (@Rep.reidx _ q45 _ y _ (@Rep.reidx _ q45 _ y q55 q56 q74) q85) q97) q112 :); have q137 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Chip.Vec ρ.2 ρ.1.2) q45 _ y _ (fun i => q55 (q74.run (q85.run (q97.run (q112.run i))))) q130 q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q45 _ v _ (fun i => q98 (q112.run i)) q137
        (@Rep.reidx _ q45 _ v q98 q99 q112) :); have q139 := (@Transfer.Prog.models_push q112.stage
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) × Atlas.Chip.Vec ρ.2 ρ.1.2) (fun ρ =>
        Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (vec z c (twin z)) (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip
        (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.2) (vec z c (twin z)) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q22 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) (twin z)) c) (Params.zip z x u)) (Params.zip z y v) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run
        (q112.run i))))))))⟩, q4 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))))⟩, q6 (q15.run (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))))⟩, q8 (q15.run (q30.run (q42.run
        (q54.run (q74.run (q85.run (q97.run (q112.run i))))))))⟩, q16 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i)))))))⟩, q20 (q30.run (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))) ⊕ q20 (q30.run
        (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i)))))))⟩, q31 (q42.run (q54.run (q74.run (q85.run (q97.run (q112.run i))))))⟩, Atlas.zip (q43 (q54.run (q74.run (q85.run (q97.run (q112.run i)))))) (q86 (q97.run
        (q112.run i)))⟩) (fun i => Atlas.zip (q55 (q74.run (q85.run (q97.run (q112.run i))))) (q98 (q112.run i))) q134 (Transfer.Prog.rep_read _ _ _ _ _ q135 _ q138) :); have q140 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (vec z c (twin z)) _ (Params.zip z x u - Params.zip z y v) _ (fun i => Atlas.vecSub (Atlas.zip (q43 (q54.run (q74.run (q85.run (q97.run (q112.run i)))))) (q86 (q97.run (q112.run i)))) (Atlas.zip (q55
        (q74.run (q85.run (q97.run (q112.run i))))) (q98 (q112.run i)))) q126 (Transfer.Prog.rep_read _ _ _ _ _ q127 _ q139) :); have q141 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q140 :); have q144 := (fun
        (q142 : ShelfModel.Sample) => q0 _ _ _ _ _ (q75 (q85.run (q97.run (q112.run q142)))) (q113 q142) :); have q145 := (Transfer.finish (Same (sea z) (Params.zip z x u) (Params.zip z y v)) _ q141 q144 :);
        (Transfer.doneBase q112.stage _ q145 :) :); (Transfer.dischargeProof _ _ _ k _ q111 q146 :) :); (Transfer.discharge _ _ q45 _ _ q96 q147 :) :); (Transfer.discharge _ _ q45 _ _ q84 q148 :) :);
        (Transfer.dischargeProof _ _ _ h _ q73 q149 :) :); (Transfer.discharge _ _ q45 _ _ q53 q150 :) :); (Transfer.discharge _ _ q45 _ _ q41 q151 :) :); (Transfer.discharge _ _ q33 _ _ q29 q152 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q15.stage (Type 1) Type) q153 :) :); (Transfer.discharge _ _ q18 _ _ q14 q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q156 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q158 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q162 :)
      exact Transfer.doneClose _ _ q164); clear p c zip x y u v h k; intro capture p capture capture capture capture c x y h u v k)
  rw [Atlas.landHas,Atlas.sea,WPrism.mem_lanes]
  rintro (i|i)
  · exact WPrism.mem_lanes.mp h i
  · exact WPrism.mem_lanes.mp k i

end Same

end OAI.NumberTheory.EllipticRank.Casting
