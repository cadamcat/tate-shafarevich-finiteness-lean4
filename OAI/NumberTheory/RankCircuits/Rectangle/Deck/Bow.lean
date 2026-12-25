-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.BowGrid
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Paints

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

open HX.Obj
variable {o : Obs z.G} {x y : z.Bit o}
variable {z} {X Y Z : z.Stage} {K L M N P Q : z.soil p}

lemma Paints.range_dim {f : X.obj ⟶ₕ Y.obj} {r : z.Pen p}
    (h : Paints X Y f N r)
    (source : Model X K L) (target : Model Y N P)
    (low : r.Sends K N) (high : r.Sends L P) :
    (f.range.dim / z.unit).val =ₐ[z.G.v] z.vol N (r.send L) := by
  rw [← z.vol_sup]
  exact target.dim (h.range source target low high) le_sup_left (sup_le target.le high.send)

variable {a b c d : ℝˢ} {f g : X.obj ⟶ₕ X.obj}
namespace Paints

lemma bow_comp {g : Y.obj ⟶ₕ X.obj} {r}
    (h : Paints X X f K (z.bow a b)) (k : Paints Y X g K r) :
    Paints Y X (f.comp g) K (z.bow a b * r) :=
  h.comp k (z.bow_sends ..)

lemma bow_zero (h : Paints X X f K (z.bow a a)) (s : Fits X K L) : f = 0 :=
  h.eq_same (s.paints_zero X) s (z.bow_zero a)

lemma bow_mono (h : Paints X X f K (z.bow a b)) (k : Paints X X g K (z.bow c d))
    (s : Fits X K L) (l : a ≤ c) (u : d ≤ b) :
    f.comp g = g :=
  (h.bow_comp k).eq_same k s (z.bow_mono l u)

lemma bow_proj (h : Paints X X f K (z.bow a b)) (s : Fits X K L) :
    f.Projector := h.bow_mono h s le_rfl le_rfl

lemma bow_comm {r : z.Pen p} {g : Y.obj ⟶ₕ Y.obj} {t : Y.obj ⟶ₕ X.obj}
    (h : Paints X X f K (z.bow a b)) (k : Paints Y Y g N (z.bow a b))
    (e : Paints Y X t K r) (s : Fits X K L) (low : r.Sends N K) :
    f.comp t = t.comp g :=
  (h.bow_comp e).eq_same (e.comp k low) s (z.bow_comm ..)

lemma bow_dim (h : Paints X X f K (z.bow a b)) (m : Model X K L)
    (ha : 0 < a) (l : a ≤ b) (u : b ≤ a*p.num) (md : z.G.Mod d)
    (on : ∀ c ∈ z.fog a b, z.density K L c =ₐ[z.G.v] d) :
    (f.range.dim / z.unit).val =ₐ[z.G.v] d * hlog (b/a) := by
  refine (h.range_dim m m (z.bow_sends ..) (z.bow_sends ..)).trans
    (z.integrate_shade m.hp ha l u md _ (by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2)
                                               (capture_4 : Type) {K : Atlas.Land (capture_3 p) capture_4} {a b : ℝ} {L : Atlas.Land (capture_3 p) capture_4}, ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip
                                               (capture_3 p)), Atlas.len K (Atlas.Rod.send (Atlas.prune (Atlas.Fog (capture_3 p) a b)) L) i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
                                               (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = f' i from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 _
                                                let q4 := z.toParams
                                                let q5 := q4.k
                                                let q10 := q4.toSettings
                                                let q11 := q10.n
                                                let q14 := fixed ℝ
                                                let q22 := atlases q4
                                                let q23 := Params.maps q4
                                                let q26 := q10.L
                                                let q37 := parcel q4 p q26
                                                let q58 := chip q4 p
                                                let q63 := Arr q58 q14
                                                let q80 : (Pen q4 p) := bow q4 a b
                                                let q81 := Rod.send q80 L
                                                let q85 := area q4
                                                let q98 : (NSA.Obj.El (Params.Flag q4 p)) := fog q4 a b
                                                let q119 := ent q4
                                                let q120 : (Hy ℝ) := hnatCast q11
                                                let q121 := NF.dg q5
                                                let q122 := hcard q26
                                                let q123 : (Hy ℝ) := hnatCast q122
                                                let q124 := q121 * q123
                                                have q173 := fun (q1 : ShelfModel.Stage) => have q171 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                  (fixed StationField) _ q4.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q169 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q167 := (fun
                                                  (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q11 q8) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10.n _ q8 q15 q9 :); have q165 := (fun (q12 : ShelfModel.Sample → ℝ)
                                                  (q13 : Rep q1 q10.bar q12) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q10.bar _ q12 q16 q13 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                  (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q17 :); have q164 := (fun (q19 : Reidx q1) (q20 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q19.run i)) p (q8 (q19.run i))
                                                  (q12 (q19.run i))) (q21 : Rep q19.stage q23 q20) => have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q19.run i))
                                                  (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx q1 _ _ _ q2 q3 q19) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q19.run i)) q27
                                                  (Rep.reidx q7 q19) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10.n _ (fun i => q8 (q19.run i)) q28 (Rep.reidx q9 q19) :); have q30 := (Transfer.Prog.models_push _
                                                  (fun ρ => ℝ) q14 _ q10.bar _ (fun i => q12 (q19.run i)) q29 (@Rep.reidx q1 q14 _ _ q12 q13 q19) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q22 _ q23 _ q20 q30 q21 :); have q162 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q19.stage q26 q24) =>
                                                  have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q26 _ q24 q31 q25 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
                                                  (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q32 :); have q161 := (fun (q34 : Reidx q19.stage) (q35 : (i : ShelfModel.Sample) → Atlas.Land (q20 (q34.run i) (q6 (q19.run (q34.run i)))) (q24 (q34.run i)))
                                                  (q36 : Rep q34.stage K q35) => have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q19.run (q34.run i)))
                                                  (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q19) q34) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
                                                  q6 (q19.run (q34.run i))) q42 (Rep.reidx (Rep.reidx q7 q19) q34) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10.n _ (fun i => q8 (q19.run (q34.run i))) q43
                                                  (@Rep.reidx _ _ _ _ _ (Rep.reidx q9 q19) q34) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q10.bar _ (fun i => q12 (q19.run (q34.run i))) q44 (@Rep.reidx _ q14 _ _ _
                                                  (@Rep.reidx q1 q14 _ _ q12 q13 q19) q34) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q22 _ q23 _ (fun i => q20 (q34.run i)) q45
                                                  (@Rep.reidx _ q22 _ q23 q20 q21 q34) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q26 _ (fun i => q24 (q34.run i)) q46
                                                  (@Rep.reidx _ _ _ _ q24 q25 q34) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q47 :); have q159 := (fun (q38 : ShelfModel.Sample → ℝ)
                                                  (q39 : Rep q34.stage a q38) => have q157 := (fun (q40 : ShelfModel.Sample → ℝ) (q41 : Rep q34.stage b q40) => have q156 := (fun (q49 : Reidx q34.stage)
                                                  (q50 : (i : ShelfModel.Sample) → Atlas.Land (q20 (q34.run (q49.run i)) (q6 (q19.run (q34.run (q49.run i))))) (q24 (q34.run (q49.run i)))) (q51 : Rep q49.stage L q50) =>
                                                  have q52 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q19.run (q34.run (q49.run i)))) (@Transfer.Prog.models_empty q49.stage)
                                                  (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q19) q34) q49) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q19.run
                                                  (q34.run (q49.run i)))) q52 (Rep.reidx (Rep.reidx (Rep.reidx q7 q19) q34) q49) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10.n _ (fun i => q8 (q19.run (q34.run
                                                  (q49.run i)))) q53 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q9 q19) q34) q49) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q10.bar _ (fun i => q12 (q19.run
                                                  (q34.run (q49.run i)))) q54 (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ _ (@Rep.reidx q1 q14 _ _ q12 q13 q19) q34) q49) :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q22 _ q23 _ (fun i => q20 (q34.run (q49.run i))) q55 (@Rep.reidx _ q22 _ q23 _ (@Rep.reidx _ q22 _ q23 q20 q21 q34) q49) :);
                                                  have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q56 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q58 _
                                                  (fun i => Atlas.Chip (q20 (q34.run (q49.run i)) (q6 (q19.run (q34.run (q49.run i)))))) (@Transfer.Prog.models_empty q49.stage) q57 :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  Type) (GermKit.U.standard Type) _ q14 _ (fun i => ℝ) q59 (@Transfer.tr_std q49.stage Type ℝ) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :);
                                                  have q148 := (fun (q62 : NSA.Obj.El q63) (q64 : Reidx q49.stage) (q65 : (i : ShelfModel.Sample) → Atlas.Chip (q20 (q34.run (q49.run (q64.run i))) (q6 (q19.run (q34.run (q49.run
                                                  (q64.run i)))))) → ℝ) (q66 : Rep q64.stage q62 q65) => have q67 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q19) q34) q49) q64 :);
                                                  have q68 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q19.run (q34.run (q49.run (q64.run i)))))
                                                  (@Transfer.Prog.models_empty q64.stage) q67 :); have q69 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q19) q34) q49) q64 :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  Nat.Primes) hPrimes _ p _ (fun i => q6 (q19.run (q34.run (q49.run (q64.run i))))) q68 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10.n _ (fun i => q8 (q19.run
                                                  (q34.run (q49.run (q64.run i))))) q70 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q9 q19) q34) q49) q64) :); have q72 := (Rep.reidx (@Rep.reidx _ q14 _ _ _
                                                  (@Rep.reidx _ q14 _ _ _ (@Rep.reidx q1 q14 _ _ q12 q13 q19) q34) q49) q64 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q10.bar _ (fun i => q12 (q19.run (q34.run (q49.run
                                                  (q64.run i))))) q71 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q22 _ q23 _ (fun i => q20 (q34.run (q49.run (q64.run i)))) q73
                                                  (@Rep.reidx _ q22 _ q23 _ (@Rep.reidx _ q22 _ q23 _ (@Rep.reidx _ q22 _ q23 q20 q21 q34) q49) q64) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                                                  (ρ.2 ρ.1.1.1.2)) _ _ q74 :); have q146 : (∀ (q76 : NSA.Obj.El q58) (q77 : Reidx q64.stage) (q78 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q19.run (q34.run (q49.run (q64.run
                                                                                 (q77.run i)))))) (p := q6 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))) (q20 (q34.run (q49.run (q64.run (q77.run i)))) (q6 (q19.run (q34.run (q49.run
                                                                                 (q64.run (q77.run i)))))))), Rep q77.stage (α := fun (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q19.run (q34.run (q49.run (q64.run (q77.run i))))))
                                                                                 (p := q6 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))) (q20 (q34.run (q49.run (q64.run (q77.run i)))) (q6 (q19.run (q34.run (q49.run (q64.run
                                                                                 (q77.run i)))))))) q76 q78 → Transfer.Tr q77.stage (density q4 K q81 q76 = ieval q62 q76) fun (i : ShelfModel.Sample) => HDiv.hDiv (α := ℝ) (Sigma.mk (β := fun
                                                                                 (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (q35 (q49.run (q64.run (q77.run i)))) (Atlas.Rod.send (Atlas.prune (Atlas.Fog
                                                                                 (q20 (q34.run (q49.run (q64.run (q77.run i)))) (q6 (q19.run (q34.run (q49.run (q64.run (q77.run i))))))) (q38 (q49.run (q64.run (q77.run i)))) (q40 (q49.run
                                                                                 (q64.run (q77.run i)))))) (q50 (q64.run (q77.run i)))) (q78 i) / (Atlas.Chip.cell (q78 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q19.run
                                                                                 (q34.run (q49.run (q64.run (q77.run i)))))).K)) (Nat.cast (Nat.card (q24 (q34.run (q49.run (q64.run (q77.run i))))))) * Nat.cast (q8 (q19.run (q34.run (q49.run
                                                                                 (q64.run (q77.run i)))))) * Nat.cast (q8 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))))).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk
                                                                                 (β := fun (ρ : Unit) => ℝ) () (Atlas.len (q35 (q49.run (q64.run (q77.run i)))) (Atlas.Rod.send (Atlas.prune (Atlas.Fog (q20 (q34.run (q49.run (q64.run
                                                                                 (q77.run i)))) (q6 (q19.run (q34.run (q49.run (q64.run (q77.run i))))))) (q38 (q49.run (q64.run (q77.run i)))) (q40 (q49.run (q64.run (q77.run i)))))) (q50
                                                                                 (q64.run (q77.run i)))) (q78 i) / (Atlas.Chip.cell (q78 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q19.run (q34.run (q49.run (q64.run
                                                                                 (q77.run i)))))).K)) (Nat.cast (Nat.card (q24 (q34.run (q49.run (q64.run (q77.run i))))))) * Nat.cast (q8 (q19.run (q34.run (q49.run (q64.run
                                                                                 (q77.run i)))))) * Nat.cast (q8 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))))).2 = (Sigma.mk (β := fun
                                                                                 (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                                 (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                                 (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type))
                                                                                 (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd
                                                                                 (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip
                                                                                 (k₀ := q2 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))) (p := q6 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))) (q20 (q34.run (q49.run (q64.run
                                                                                 (q77.run i)))) (q6 (q19.run (q34.run (q49.run (q64.run (q77.run i))))))))) ℝ) (q65 (q77.run i))) (q78 i) : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst
                                                                                 (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) × ρ.fst (β := fun
                                                                                 (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                                 (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)).1.2 (Sigma.mk (β := fun
                                                                                 (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                                 (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                                 (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type))
                                                                                 (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd
                                                                                 (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip
                                                                                 (k₀ := q2 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))) (p := q6 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))) (q20 (q34.run (q49.run (q64.run
                                                                                 (q77.run i)))) (q6 (q19.run (q34.run (q49.run (q64.run (q77.run i))))))))) ℝ) (q65 (q77.run i))) (q78 i)).2) := (fun (q76 : NSA.Obj.El q58)
                                                  (q77 : Reidx q64.stage) (q78 : (i : ShelfModel.Sample) → Atlas.Chip (q20 (q34.run (q49.run (q64.run (q77.run i)))) (q6 (q19.run (q34.run (q49.run (q64.run (q77.run i))))))))
                                                  (q79 : Rep q77.stage q76 q78) => have q82 := (@density._proof_1 qi1 q4 p q26 K q81 q76 :); let q83 := (Transfer.Prog.read
                                                  ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                  (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                  ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                  (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q58 (Transfer.Prog.push
                                                  ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2)
                                                  (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q37 (Transfer.Prog.push
                                                  ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
                                                  (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q37 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ =>
                                                  Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q22
                                                  (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q14 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ)
                                                  (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                  (fixed StationField) Transfer.Prog.empty q5) p) q11) q10.bar) q23) q26) K) q81) q76) q14 q82 :); let q84 := (q83 / Cell.freq q76 :);
                                                  have q86 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q84 q85 :); have q87 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q83 (Cell.freq q76) :); have q88 := (Rep.reidx
                                                  (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q9 q19) q34) q49) q64) q77 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                  (fixed StationField) _ q4.k _ (fun i => q2 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))) (@Transfer.Prog.models_empty q77.stage) (@Rep.reidx _ _ _ _ _ q67 q77) :);
                                                  have q90 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))) q89 (Rep.reidx q69 q77) :);
                                                  have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10.n _ (fun i => q8 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))) q90 q88 :);
                                                  have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q10.bar _ (fun i => q12 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))) q91 (@Rep.reidx _ q14 _ _ _ q72 q77) :);
                                                  have q93 := (Rep.reidx (@Rep.reidx _ q22 _ q23 _ (@Rep.reidx _ q22 _ q23 _ (@Rep.reidx _ q22 _ q23 q20 q21 q34) q49) q64) q77 :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q22 _ q23 _ (fun i => q20 (q34.run (q49.run (q64.run (q77.run i))))) q92 q93 :); have q95 := (Rep.reidx (@Rep.reidx _ _ _ _ _
                                                  (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q24 q25 q34) q49) q64) q77 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q26 _ (fun i => q24 (q34.run
                                                  (q49.run (q64.run (q77.run i))))) q94 q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q37 _ K _ (fun i => q35 (q49.run (q64.run
                                                  (q77.run i)))) q96 (@Rep.reidx _ q37 _ K _ (@Rep.reidx _ q37 _ K _ (@Rep.reidx _ q37 _ K q35 q36 q49) q64) q77) :); have q99 := (Rep.reidx (Rep.reidx (Rep.reidx q39 q49) q64) q77 :);
                                                  have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ a _ (fun i => q38 (q49.run (q64.run (q77.run i)))) q94 q99 :); have q101 := (Rep.reidx (Rep.reidx
                                                  (Rep.reidx q41 q49) q64) q77 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ b _ (fun i => q40 (q49.run (q64.run (q77.run i)))) q100 q101 :);
                                                  have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@fog._proof_1 qi1 q4 p a b) _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10.L _ (fun i =>
                                                  q24 (q34.run (q49.run (q64.run (q77.run i))))) q94 q95 :); have q105 := (@Transfer.Prog.models_push q77.stage
                                                  ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)
                                                  (Params.Flag q4 p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
                                                  (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q22
                                                  (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q14 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ)
                                                  (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                  (fixed StationField) Transfer.Prog.empty q5) p) q11) q10.bar) q23) q26) q98 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))⟩, q6 (q19.run (q34.run (q49.run
                                                  (q64.run (q77.run i)))))⟩, q8 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))⟩, q12 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))⟩, q20 (q34.run (q49.run (q64.run
                                                  (q77.run i))))⟩, q24 (q34.run (q49.run (q64.run (q77.run i))))⟩) (fun i => Atlas.Fog (q20 (q34.run (q49.run (q64.run (q77.run i)))) (q6 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))))
                                                  (q38 (q49.run (q64.run (q77.run i)))) (q40 (q49.run (q64.run (q77.run i))))) q104 q103 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@prune._proof_1 qi1 q4 p q98) _ q105 :);
                                                  have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q26 _ (fun i => q24 (q34.run (q49.run (q64.run (q77.run i))))) q96 q95 :);
                                                  have q108 := (@Transfer.Prog.models_push q77.stage
                                                  ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod
                                                  (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (rods q4 p q26 q26) (Transfer.Prog.push
                                                  ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                  (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
                                                  (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q22 (Transfer.Prog.push
                                                  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q14 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
                                                  (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                  (fixed StationField) Transfer.Prog.empty q5) p) q11) q10.bar) q23) q26) q26) q80 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))⟩, q6 (q19.run (q34.run
                                                  (q49.run (q64.run (q77.run i)))))⟩, q8 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))⟩, q12 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))⟩, q20 (q34.run (q49.run (q64.run
                                                  (q77.run i))))⟩, q24 (q34.run (q49.run (q64.run (q77.run i))))⟩, q24 (q34.run (q49.run (q64.run (q77.run i))))⟩) (fun i => Atlas.prune (Atlas.Fog (q20 (q34.run (q49.run (q64.run
                                                  (q77.run i)))) (q6 (q19.run (q34.run (q49.run (q64.run (q77.run i))))))) (q38 (q49.run (q64.run (q77.run i)))) (q40 (q49.run (q64.run (q77.run i)))))) q107 q106 :);
                                                  have q109 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q37 _ L _ (fun i => q50 (q64.run (q77.run i))) q108 (@Rep.reidx _ q37 _ L _
                                                  (@Rep.reidx _ q37 _ L q50 q51 q64) q77) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@Rod.send._proof_1 qi1 q4 p q26 q26 q80 L) _ q109 :);
                                                  have q111 := (@Transfer.Prog.models_push q77.stage
                                                  ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2)
                                                  (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q37 (Transfer.Prog.push
                                                  ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
                                                  (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q37 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ =>
                                                  Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q22
                                                  (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q14 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ)
                                                  (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                  (fixed StationField) Transfer.Prog.empty q5) p) q11) q10.bar) q23) q26) K) q81 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))⟩, q6 (q19.run (q34.run
                                                  (q49.run (q64.run (q77.run i)))))⟩, q8 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))⟩, q12 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))⟩, q20 (q34.run (q49.run (q64.run
                                                  (q77.run i))))⟩, q24 (q34.run (q49.run (q64.run (q77.run i))))⟩, q35 (q49.run (q64.run (q77.run i)))⟩) (fun i => Atlas.Rod.send (Atlas.prune (Atlas.Fog (q20 (q34.run (q49.run (q64.run
                                                  (q77.run i)))) (q6 (q19.run (q34.run (q49.run (q64.run (q77.run i))))))) (q38 (q49.run (q64.run (q77.run i)))) (q40 (q49.run (q64.run (q77.run i)))))) (q50 (q64.run
                                                  (q77.run i)))) q97 q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q58 _ q76 _ q78 q111 q79 :);
                                                  have q113 := (@Transfer.Prog.models_empty q77.stage :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q112 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q83 _
                                                  (fun i => Atlas.len (q35 (q49.run (q64.run (q77.run i)))) (Atlas.Rod.send (Atlas.prune (Atlas.Fog (q20 (q34.run (q49.run (q64.run (q77.run i)))) (q6 (q19.run (q34.run (q49.run (q64.run
                                                  (q77.run i))))))) (q38 (q49.run (q64.run (q77.run i)))) (q40 (q49.run (q64.run (q77.run i)))))) (q50 (q64.run (q77.run i)))) (q78 i)) q113 q114 :);
                                                  have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 q4 p q76) _ (@Transfer.Prog.models_push _ _ _ q58 _ q76 _ q78 q94 q79) :); have q117 := (Transfer.Prog.models_push _
                                                  (fun ρ => ℝ) q14 _ (Cell.freq q76) _ (fun i => (Atlas.Chip.cell (q78 i)).b) q115 q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q84 _ (fun i => Atlas.len (q35 (q49.run
                                                  (q64.run (q77.run i)))) (Atlas.Rod.send (Atlas.prune (Atlas.Fog (q20 (q34.run (q49.run (q64.run (q77.run i)))) (q6 (q19.run (q34.run (q49.run (q64.run (q77.run i))))))) (q38 (q49.run
                                                  (q64.run (q77.run i)))) (q40 (q49.run (q64.run (q77.run i)))))) (q50 (q64.run (q77.run i)))) (q78 i) / (Atlas.Chip.cell (q78 i)).b) (@Transfer.Prog.models_empty q77.stage)
                                                  (Transfer.Prog.rep_read _ _ _ _ _ q87 _ q117) :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q5 _ _ q113
                                                  (@Rep.reidx _ _ _ _ _ q67 q77)) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q121 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q19.run (q34.run (q49.run (q64.run
                                                  (q77.run i)))))).K)) q113 q125 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q26) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q26 _ _ q113 q95) :);
                                                  have q128 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q122 _ (fun i => Nat.card (q24 (q34.run (q49.run (q64.run (q77.run i)))))) q113 q127 :);
                                                  have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q122) _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q123 _ (fun i => Nat.cast
                                                  (Nat.card (q24 (q34.run (q49.run (q64.run (q77.run i))))))) q126 q129 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q121 q123) _ q130 :);
                                                  have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q124 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))).K) * Nat.cast (Nat.card (q24
                                                  (q34.run (q49.run (q64.run (q77.run i))))))) q113 q131 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q11) _ (@Transfer.Prog.models_push _
                                                  (PUnit.{1}) _ _ _ q11 _ _ q113 q88) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q120 _ (fun i => Nat.cast (q8 (q19.run (q34.run (q49.run (q64.run
                                                  (q77.run i))))))) q132 q133 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q124 q120) _ q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  ℝ) q14 _ q119 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))).K) * Nat.cast (Nat.card (q24 (q34.run (q49.run (q64.run
                                                  (q77.run i)))))) * Nat.cast (q8 (q19.run (q34.run (q49.run (q64.run (q77.run i))))))) q113 q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q120 _ (fun i => Nat.cast (q8
                                                  (q19.run (q34.run (q49.run (q64.run (q77.run i))))))) q136 q133 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q119 q120) _ q137 :);
                                                  have q139 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q85 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))).K) * Nat.cast (Nat.card (q24
                                                  (q34.run (q49.run (q64.run (q77.run i)))))) * Nat.cast (q8 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))) * Nat.cast (q8 (q19.run (q34.run (q49.run (q64.run
                                                  (q77.run i))))))) q118 q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q58 _ (fun i => Atlas.Chip (q20 (q34.run (q49.run (q64.run
                                                  (q77.run i)))) (q6 (q19.run (q34.run (q49.run (q64.run (q77.run i)))))))) q113 (@Transfer.Prog.rep_readType _ _ _ _ _ q94) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                  (GermKit.U.standard Type) _ q14 _ (fun i => ℝ) q140 (@Transfer.tr_std q77.stage Type ℝ) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q63 _ q62 _ (fun i => q65
                                                  (q77.run i)) q141 (Rep.reidx q66 q77) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q58 _ q76 _ q78 q142 q79 :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (@ieval._proof_1 q58 q14 q62 q76) _ q143 :); (Transfer.tr_eq _ _ (density q4 K q81 q76) (ieval q62 q76) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q86 _ q139) q144 :) :);
                                                  (@Transfer.tr_all q64.stage q58 (fun i => Atlas.Chip (q20 (q34.run (q49.run (q64.run i))) (q6 (q19.run (q34.run (q49.run (q64.run i))))))) (fun i => density q4 K q81 i = ieval q62 i)
                                                  (fun i i_1 => Atlas.len (q35 (q49.run (q64.run i))) (Atlas.Rod.send (Atlas.prune (Atlas.Fog (q20 (q34.run (q49.run (q64.run i))) (q6 (q19.run (q34.run (q49.run (q64.run i)))))) (q38 (q49.run
                                                  (q64.run i))) (q40 (q49.run (q64.run i))))) (q50 (q64.run i))) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q19.run (q34.run (q49.run (q64.run i))))).K) * Nat.cast
                                                  (Nat.card (q24 (q34.run (q49.run (q64.run i))))) * Nat.cast (q8 (q19.run (q34.run (q49.run (q64.run i))))) * Nat.cast (q8 (q19.run (q34.run (q49.run
                                                  (q64.run i)))))) = q65 i i_1) q75 q146 :) :); have q149 := (@Transfer.tr_ex q49.stage q63 (fun i => Atlas.Chip (q20 (q34.run (q49.run i)) (q6 (q19.run (q34.run (q49.run i))))) → ℝ)
                                                  (fun f' => ∀ (i : NSA.Obj.El q58), density q4 K q81 i = ieval f' i) (fun i f' => ∀ (i_1 : Atlas.Chip (q20 (q34.run (q49.run i)) (q6 (q19.run (q34.run (q49.run i)))))), Atlas.len (q35
                                                  (q49.run i)) (Atlas.Rod.send (Atlas.prune (Atlas.Fog (q20 (q34.run (q49.run i)) (q6 (q19.run (q34.run (q49.run i))))) (q38 (q49.run i)) (q40 (q49.run i))))
                                                  (q50 i)) i_1 / (Atlas.Chip.cell i_1).b / (Nat.cast (Module.finrank ℚ (q2 (q19.run (q34.run (q49.run i)))).K) * Nat.cast (Nat.card (q24 (q34.run (q49.run i)))) * Nat.cast (q8 (q19.run
                                                  (q34.run (q49.run i)))) * Nat.cast (q8 (q19.run (q34.run (q49.run i))))) = f' i_1) q61 q148 :);
                                                  have q154 : (∀ (q150 : ShelfModel.Sample), ∃ (f' : Atlas.Chip (q20 (q34.run (q49.run q150)) (q6 (q19.run (q34.run (q49.run q150))))) → ℝ), ∀ (i : Atlas.Chip (q20 (q34.run (q49.run q150)) (q6
                                                    (q19.run (q34.run (q49.run q150)))))), Atlas.len (q35 (q49.run q150)) (Atlas.Rod.send (Atlas.prune (Atlas.Fog (q20 (q34.run (q49.run q150)) (q6 (q19.run (q34.run (q49.run q150))))) (q38
                                                    (q49.run q150)) (q40 (q49.run q150)))) (q50 q150)) i / (Atlas.Chip.cell i).b / (Nat.cast (Module.finrank ℚ (q2 (q19.run (q34.run (q49.run q150)))).K) * Nat.cast (Nat.card (q24 (q34.run
                                                    (q49.run q150)))) * Nat.cast (q8 (q19.run (q34.run (q49.run q150)))) * Nat.cast (q8 (q19.run (q34.run (q49.run q150))))) = f' i) := (fun (q150 : ShelfModel.Sample) =>
                                                  let q151 := (q49.run q150 :); let q152 := (q19.run (q34.run q151) :); (@q0 (q2 q152) (q6 q152) (q8 q152) (q12 q152) (q20 (q34.run q151)) (q24 (q34.run q151)) (q35 q151) (q38 q151) (q40 q151)
                                                  (q50 q150) :) :); have q155 := (Transfer.finish (Native (density q4 K q81)) _ q149 q154 :); (Transfer.doneBase q49.stage _ q155 :) :); (Transfer.discharge _ _ q37 _ _ q48 q156 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34.stage Type ℝ) q157 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34.stage Type ℝ) q159 :) :);
                                                  (Transfer.discharge _ _ q37 _ _ q33 q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage (Type 1) Type) q162 :) :); (Transfer.discharge _ _ q22 _ _ q18 q164 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q167 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                  (@Transfer.tr_std q1 Type Nat.Primes) q169 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q171 :)
                                                exact Transfer.doneClose _ _ q173); clear p K L a b bow_dim h m ha l u on; intro capture p capture capture capture capture K a b L); exact ⟨_, fun _ => rfl⟩) ?_ ?_)
  · intro c hc; rw [bow,z.density_prune_on _ _ hc]; exact on c hc
  · intro c hc; rw [bow,z.density_prune_off _ _ hc]; (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1 _
                                                      let q2 := z.toSettings
                                                      let q3 := Scale.v q2.G
                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                      have q6 := Tropic.Op.subRow q5 (Tropic.Step.zero q5) (Tropic.Step.zero q5)
                                                      have q7 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => 0 - 0) fun h => Tropic.Step.zero q5 }) 0 (0 - 0) 5 rfl rfl
                                                      have q8 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => 0 - 0) fun h => Tropic.Step.zero q5 }) 1 (Tropic.Step.zero q5) 5 rfl rfl
                                                      have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q8 q6)
                                                      let q11 := Tropic.Step.one q5
                                                      have q13 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                      let q14 := q2.bar
                                                      have q15 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q14 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                      have q16 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q14 q11 (And.left q13) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                      have q19 := fun (q1 : ¬AlmostEq q3 0 0) => have q12 := (fun (q10 : ¬Tropic.Cmp q5 q3 q11 (0 - 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q17 := (Tropic.Step.cmp_link _ _ _ _
                                                        (Classical.byContradiction q12) q16 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ (Tropic.Lin.ofZero _ _ false (0 - 0) _ q9) 0
                                                                                                   (@Tropic.checked q5 _ _ 5 rfl rfl) q17 :)
                                                      exact Classical.byContradiction q19)

end Paints

end Boat
end OAI.NumberTheory.RankCircuits.Square
