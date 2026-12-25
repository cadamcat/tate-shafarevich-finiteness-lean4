-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Rectangle.Gauges
public import OAI.NumberTheory.RankCircuits.Torque.Probe.Denominator
public import OAI.NumberTheory.RankCircuits.Rectangle.Pages
public import OAI.NumberTheory.RankCircuits.Pas.Board.Mask

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

/-!
The matrix inputs:
* A decoding pair with triangular block factorization.
* A spin with bandwidth law on the decoder/encoder.
* Variants of the spin allowed by vertical conjugation (see `Pivot`).

All lane masks in the interface may be taken indexed by the index line
via `select`, even if each index block carries an additional internal
decomposition.
-/

abbrev Line (L : NSA.Obj.{0}) := L ⟶ᵢ fixed ℕ

abbrev Button := fixed (ℕ → Bool)

def select {L : NSA.Obj.{0}} (index : Line L) (b : Button) : Pas.Swatch L :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) × ((delta% (delta% ρ.1).2) → ℕ)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Bool) (fun ρ => (delta% (delta% ρ.1).2) ∘ (delta% ρ.2)) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) (fun ρ => (delta% (delta% ρ.1).2) → ℕ) (Line L) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ → Bool) Button (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty L) b) index) (Swatch L) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → ℕ → Bool) (q3 : Rep q1 b q2) => have q19 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 L q4) => have q6 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ L _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q6
         (@Transfer.tr_std q1 Type ℕ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q18 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → ℕ) (q11 : Rep q9.stage index q10) =>
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ L _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
         ℕ → Bool) Button _ b _ (fun i => q2 (q9.run i)) q12 (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) (Line L) _ index _ q10 q13 q11 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q12 (@Transfer.tr_std q9.stage Type Bool) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q9.stage
         ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → Bool) (fun ρ => ρ.1.2 ∘ ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) (fun ρ => ρ.1.2 → ℕ) (Line L) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type) (fun ρ => ℕ → Bool) Button (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty L) b) index) (Swatch L) (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run i)⟩, q2
         (q9.run i)⟩, q10 i⟩) q14 q16 :); (Transfer.doneBase q9.stage _ q17 :) :); (Transfer.discharge _ _ (Line L) _ _ q8 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q19 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (ℕ → Bool)) q21 :)
       exact Transfer.doneClose _ _ q23))

def _root_.OAI.NumberTheory.RankCircuits.Square.Params.squareInt
    (z : Params) (A : zMat z.L) : z.intSquare := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) ℤ) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) ℤ) (fun ρ => (delta% ρ.2))
      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) ℤ) (zMat z.L) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% z.toSettings.12)) A)
      (Params.intSquare z) (by
                                                     (set_option backward.isDefEq.respectTransparency false in
                                                      have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 z.L q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                        (GermKit.U.standard Type) _ z.L _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q2 q4 q3 :);
                                                        have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q5 :); have q14 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2
                                                        (q7.run i)) ℤ) (q9 : Rep q7.stage A q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q7.run i))
                                                        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat z.L) _ A _ q8 q10 q9 :);
                                                        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) _ _ q10 :); have q13 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 ℤ) (fun ρ =>
                                                        Matrix ρ.1.2 ρ.1.2 ℤ) (fun ρ => ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat z.L) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                        (GermKit.U.standard Type) Transfer.Prog.empty z.L) A) (Params.intSquare z) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q11 q12 :); (Transfer.doneBase q7.stage _ q13 :) :);
                                                        (Transfer.discharge _ _ (zMat z.L) _ _ q6 q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q15 :)
                                                      exact Transfer.doneClose _ _ q17))

abbrev _root_.OAI.NumberTheory.RankCircuits.Square.Params.front (z : Params) (A : zMat z.L) :=
  z.fromInt (z.squareInt A)

/-- Inputs for a shield test. -/
structure Deck {plain : Bool} (z : Plates plain) [HIdx z.L] where
  s : Slot
  live : z.Live s
  p : HPrime
  has : z.Has p

  -- Rank profile labels
  index : Line z.L

  -- Encoding/decoding matrices
  E : zMat z.L
  F : zMat z.L
  w : ℕˢ
  positive : 0 < w
  charge : z.fare p (Plates.hdigit p w) ≺ₐ[z.sharp.v] 1
  undo : F * E = (w : ℤˢ) • (1 : zMat z.L)

  -- Triangular factorization
  U : zMat z.L
  N : zMat z.L
  B : zMat z.L
  factor : E * U = N
  inverse : N * B = (w : ℤˢ) • (1 : zMat z.L)
  upper : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) ℤ) × ((delta% (delta% ρ.1).2) → ℕ)) (fun ρ =>
    ∀ (i j : (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% ρ.1).2) i j ≠ 0 → (delta% ρ.2) i ≤ (delta% ρ.2) j) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) ℤ) (fun ρ =>
    (delta% (delta% ρ.1).2) → ℕ) (Line z.L) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) ℤ) (zMat z.L) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
    (delta% z.toSettings.12)) U) index))
  lower : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) ℤ) × ((delta% (delta% ρ.1).2) → ℕ)) (fun ρ =>
    ∀ (i j : (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% ρ.1).2) i j ≠ 0 → (delta% ρ.2) j ≤ (delta% ρ.2) i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) ℤ) (fun ρ =>
    (delta% (delta% ρ.1).2) → ℕ) (Line z.L) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) ℤ) (zMat z.L) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
    (delta% z.toSettings.12)) N) index))

  -- Spin
  J : NSA.Obj.{0}
  f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K
  label : z.L ⟶ᵢ J
  k : z.L ⟶ᵢ fixed ℤ
  tensor : ∀ j, z.k.TensorUnit p (f j)

  -- Bandwidth
  order (l r : Button) (d : ℕˢ) :
    (∀ i j, select index l i = std true → select index r j = std true →
      d ≤ index i - index j) →
    z.HasOrder (z.squareInt (zMask (select index l) * F))
      (z.squareInt (E * zMask (select index r))) label k d

section
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

namespace Deck

abbrev spin := z.spin t.f t.label t.k

abbrev Sep := z.Y t.s t.p .sep
abbrev Can := z.Y t.s t.p .canon

/-- Branch action (in particular for a pivot). -/
abbrev br (g : z.branch) : t.Sep ⟶ₕ t.Sep := z.brY t.s t.p .sep .sep g

/-- Vertical action. -/
abbrev vert (M : z.mat) : t.Sep ⟶ₕ t.Sep := z.verY t.s t.p .sep .sep M

abbrev encode := t.vert (z.front t.E)
abbrev decode := t.vert (z.front t.F)
abbrev mask (b : Button) := t.vert (z.front (zMask (select t.index b)))

abbrev C : t.Can ⟶ₕ t.Sep := z.changeY t.s t.p .canon .sep

/-- Conditions for applying test to a pivoted gate. -/
structure Pivot (g : z.branch) (M : z.mat) : Prop where
  flies : z.FliesB t.s t.p .sep .sep g
  integral : z.k.IntegralAt t.p M
  cross : g * z.vert M = z.vert M * t.spin
  bij : (t.vert M).Bijective
  encode : z.front t.E * M = M * z.front t.E
  mask (b : Button) :
    let m := z.front (zMask (select t.index b))
    m * M = M * m

/-- Comparing two sep spaces via bounds in terms of sep restriction tails.
This does not require that sep restriction is itself surjective. -/
structure Sleeve (lo hi : Line z.L) (V W : t.Sep.Sub) : Prop where
  slope (i j) : lo i ≤ hi j + (t.index i - t.index j)
  bound (i) : lo i ≤ t.s.m z.n

  high (b : Button) (a : ℕˢ) (h : ∀ i, select t.index b i = std true → a ≤ hi i) :
    (t.mask b).image W ≤ z.tailY t.s t.p .sep a

  low (b : Button) (a : ℕˢ) (h : ∀ i, select t.index b i = std true → lo i ≤ a) :
    ∃ T : t.Sep.Sub, T ≤ z.tailY t.s t.p .sep a ∧
      T.Free z.B (z.unit * z.G.res t.s.mu - z.unit * z.G.res (z.notch t.s a).mu) ∧
      (t.mask b).image T ≤ V

end Deck
end

/-- Wear comparison API. -/
def Wear {plain : Bool} (z : Plates plain) : Prop :=
  ∀ [HIdx z.L] (t : Deck z) (g : z.branch) (M : z.mat),
    t.Pivot g M →
    ∀ (lo hi : Line z.L) (V W : t.Sep.Sub),
      t.Sleeve lo hi V W →
      ((t.br g).image (t.encode.image W)).leak t.C.range ≤
        (t.encode.image V).leak t.C.range
