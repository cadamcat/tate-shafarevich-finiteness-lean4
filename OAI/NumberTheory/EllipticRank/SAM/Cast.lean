-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Trace
public import OAI.NumberTheory.EllipticRank.SAM.Deck

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

variable {I J : NSA.Obj.{0}}
variable {n : ℕˢ}
open scoped Clock
open Deck

abbrev Policy (n : ℕˢ) (I J : NSA.Obj.{0}) :=
  fixed ℕ ⟶ᵢ Deck n J ⟶ᵢ J ⟶ᵢ I ⟶ᵢ I

/-- Midpoint run indexed by random history deck. Step rule allows
refreshing the current slot, policy given previous history and fresh value. -/
structure Cast (c : Clock G) (j₀ : J)
    (a b : ℕˢ → Deck n J → J → I → I)
    (X : I → V.Flag) (Y : ℕˢ → Deck n J → I → V.Flag) : Prop where
  lic : Legal Y
  within (t x i) : (Y t x i).Within 0 1
  holds {g} : (∀ i, Holds g (X i)) → ∀ t x i, Holds g (Y t x i)
  zero (x i) : (Y 0 x i).d (X i) ^ 2 ≺ₐ[c.d] 1
  sharp (x i) : n = c.L → (Y 0 x i).d (X i) ^ 2 ≺ₐ[G.res c.S] 1
  base (x y) : Y 0 x = Y 0 y
  step (t) : t < n → ∀ x j i,
    Y (t+1) (write x t j) i =
      (Y t x (a t (cap j₀ x t) j i)).mid (Y t x (b t (cap j₀ x t) j i))

namespace Cast

def link (j₀ : J) (a : Policy n I J) : Trace.Link (Deck n J ×ᵢ I) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (delta% (delta% ρ.1).2)) × (ℕ → (Fin
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2)) → (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2) → (delta% (delta% ρ.1).2))) (fun ρ => ℕ → (Fin
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2)) × (delta% (delta% (delta% ρ.1).1).2) → (Fin
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2)) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ t p =>
    let x := fun i => if i.val < t then (delta% p.1) i else (delta% (delta% ρ.1).2); (x, (delta% ρ.2) t x (if h : t < (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) then (delta% p.1) ⟨t, h⟩ else (delta% (delta% ρ.1).2))
    (delta% p.2))) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (delta% (delta% ρ.1).2)) (fun ρ => ℕ → (Fin
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2)) → (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2) → (delta% (delta% ρ.1).2)) (Policy n I J) (Transfer.Prog.push
    ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2)) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) I) j₀) a) (Trace.Link (ProdObj (Deck n J) I)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q6 := GermKit.U.standard Type
       let q44 := ProdObj (Deck n J) I
       have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q56 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q55 := (fun (q7 : Reidx q1)
         (q8 : (i : ShelfModel.Sample) → q4 (q7.run i)) (q9 : Rep q7.stage j₀ q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q7.stage)
         (@Transfer.tr_std q7.stage Type ℕ) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q14 :);
         have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q7.run i)) q15 (Rep.reidx q5 q7) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :);
         have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Deck n J) _ (fun i => Fin (q2 (q7.run i)) → q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q6 _ J _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q53 := (fun (q10 : ShelfModel.Sample → Type) (q11 : Rep q7.stage I q10) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q6 _ I _ q10 (@Transfer.Prog.models_empty q7.stage) q11 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q10 q20 q11 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :);
         have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Arr I I) _ (fun i => q10 i → q10 i) q19 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _
         (fun ρ => Type) q6 _ (Arr J (Arr I I)) _ (fun i => q4 (q7.run i) → q10 i → q10 i) q18 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q6 _ (Arr (Deck n J) (Arr J (Arr I I))) _ (fun i => (Fin (q2 (q7.run i)) → q4 (q7.run i)) → q4 (q7.run i) → q10 i → q10 i) q12 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :);
         have q51 := (fun (q29 : Reidx q7.stage) (q30 : (i : ShelfModel.Sample) → ℕ → (Fin (q2 (q7.run (q29.run i))) → q4 (q7.run (q29.run i))) → q4 (q7.run (q29.run i)) → q10 (q29.run i) → q10 (q29.run i)) (q31 : Rep q29.stage a q30) =>
         have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q3 q7) q29) :); have q33 := (Transfer.Prog.models_push _
         (fun ρ => Type) q6 _ J _ (fun i => q4 (q7.run (q29.run i))) q32 (Rep.reidx (Rep.reidx q5 q7) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q10 (q29.run i)) q33 (Rep.reidx q11 q29) :);
         have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j₀ _ (fun i => q8 (q29.run i)) q34 (Rep.reidx q9 q29) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ → (Fin ρ.1.1.1.2 → ρ.1.1.2) → ρ.1.1.2 → ρ.1.2 → ρ.1.2)
         (Policy n I J) _ a _ q30 q35 q31 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std q29.stage Type ℕ) :);
         have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 (q7.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q32) :);
         have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q7.run (q29.run i))) q38 (Rep.reidx (Rep.reidx q5 q7) q29) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :);
         have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Deck n J) _ (fun i => Fin (q2 (q7.run (q29.run i))) → q4 (q7.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) q40 :); have q42 := (Transfer.Prog.models_push _
         (fun ρ => Type) q6 _ I _ (fun i => q10 (q29.run i)) q41 (Rep.reidx q11 q29) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q44 _
         (fun i => (Fin (q2 (q7.run (q29.run i))) → q4 (q7.run (q29.run i))) × q10 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q44 _ (fun i => (Fin (q2 (q7.run
         (q29.run i))) → q4 (q7.run (q29.run i))) × q10 (q29.run i)) q45 q43 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Arr q44 q44) _
         (fun i => (Fin (q2 (q7.run (q29.run i))) → q4 (q7.run (q29.run i))) × q10 (q29.run i) → (Fin (q2 (q7.run (q29.run i))) → q4 (q7.run (q29.run i))) × q10 (q29.run i)) q37 q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q48 :); have q50 := (@Transfer.Prog.fits q29.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × ρ.1.2) × (ℕ → (Fin ρ.1.1.1.2 → ρ.1.1.2) → ρ.1.1.2 → ρ.1.2 → ρ.1.2)) (fun ρ =>
         ℕ → (Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) × ρ.1.1.2 → (Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) × ρ.1.1.2) (fun ρ t p => let x := fun i => if i.val < t then p.1 i else ρ.1.2; (x, ρ.2 t x (if h : t < ρ.1.1.1.1.2 then p.1 ⟨t, h⟩ else ρ.1.2) p.2))
         (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × ρ.1.2) (fun ρ => ℕ → (Fin ρ.1.1.1.2 → ρ.1.1.2) → ρ.1.1.2 → ρ.1.2 → ρ.1.2) (Policy n I J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type)
         (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q6 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
         (fixed ℕ) Transfer.Prog.empty n) J) I) j₀) a) (Trace.Link q44) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q29.run i))⟩, q4 (q7.run (q29.run i))⟩, q10 (q29.run i)⟩, q8 (q29.run i)⟩, q30 i⟩) q36 q49 :);
         (Transfer.doneBase q29.stage _ q50 :) :); (Transfer.discharge _ _ (Policy n I J) _ _ q28 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) Type) q53 :) :); (Transfer.discharge _ _ _ _ _ q5 q55 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q58 :)
       exact Transfer.doneClose _ _ q60))

theorem run (c : Clock G) [c.Fast] (w : (n : ℝˢ) ≼ c.t)
    (j₀ : J) (a b : Policy n I J) (X : I → V.Flag)
    (lX : Legal X) (bX : ∀ i, (X i).Within 0 1) (vol : V.dim ≼ₐ[c.d] 1) :
    ∃ Y, Cast c j₀ (fun t x j i => a t x j i) (fun t x j i => b t x j i) X Y := by
  obtain ⟨y,h⟩ := Trace.run c n w (link j₀ a) (link j₀ b) (fun p => X (isnd p))
    (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (lX J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty (Deck n J)) I) J_1) ‹Plot x›))) (fun _ => bX _) vol
  have := h.lic
  refine ⟨fun t x i => y t (ipair (cap j₀ x t) i), by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => plot_fun fun J_3 r_1 x_2 a => Plot.app (Plot.app (this J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
                                                        (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
                                                        ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push
                                                        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Deck n J)) I) J_3) (Transfer.Prog.plot_read
                                                        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if ↑i < ρ.1.1.2 then ρ.1.2 i else ρ.2)
                                                        (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push
                                                        ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push
                                                        ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) J_3) (Plot.app
                                                        (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                                                        (legal_ieval_const r_1 J_3) (plot_id J_3)))) (legal_auto j₀ J_3)))) ‹Plot x_2›)), fun _ _ _ => h.within ..,
    fun {g} hx _ _ _ => h.holds (fun p => hx _) _ _, fun x i => ?_, fun x i => ?_, ?_, ?_⟩
  · simpa using (h.zero (ipair (cap j₀ x 0) i)).1
  · simpa using (h.zero (ipair (cap j₀ x 0) i)).2
  · intro x z; funext i
    have e : cap j₀ x 0 = cap j₀ z 0 := by (suffices q0 : ∀ {x24 : ℕ}, ∀ {x25 : Type}, ∀ (x26 : Fin x24 → x25), ∀ (x27 : x25), ∀ (x28 : Fin x24 → x25), @Eq (Fin x24 → x25) (fun (x29 : Fin x24) => @ite x25 (@LT.lt ℕ _ x29.val (@OfNat.ofNat ℕ
                                              (nat_lit 0) Zero.toOfNat0)) _ (x26 x29) x27) (fun (x29 : Fin x24) => @ite x25 (@LT.lt ℕ _ x29.val (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) _ (x28 x29) x27) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                 (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q41 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) =>
                                                 have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :);
                                                 have q40 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q2 (q11.run i)) → q4 (q11.run i)) (q13 : Rep q11.stage x q12) => have q38 := (fun (q14 : Reidx q11.stage)
                                                 (q15 : (i : ShelfModel.Sample) → q4 (q11.run (q14.run i))) (q16 : Rep q14.stage j₀ q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q11.run
                                                 (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q11) q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :);
                                                 have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q18 :);
                                                 have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q4 (q11.run (q14.run i))) q19 (Rep.reidx (Rep.reidx q5 q11) q14) :);
                                                 have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q37 := (fun (q22 : Reidx q14.stage) (q23 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q14.run
                                                 (q22.run i)))) → q4 (q11.run (q14.run (q22.run i)))) (q24 : Rep q22.stage z q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q11.run (q14.run
                                                 (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q14) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                 (GermKit.U.standard Type) _ J _ (fun i => q4 (q11.run (q14.run (q22.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q14) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                 (fixed ℕ) _ 0 _ (fun i => 0) q26 (@Transfer.tr_std q22.stage ℕ 0) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Deck n J) _ x _ (fun i => q12 (q14.run
                                                 (q22.run i))) q27 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q12 q13 q14) q22) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j₀ _ (fun i => q15 (q22.run i)) q28
                                                 (Rep.reidx q16 q22) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@cap._proof_1 J n j₀ x 0) _ q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@cap._proof_1 J n j₀ z 0) _
                                                 (@Transfer.Prog.models_push _ _ _ J _ j₀ _ _ (@Transfer.Prog.models_push _ _ _ _ _ z _ q23 q27 q24) (Rep.reidx q16 q22)) :); have q32 := (Transfer.tr_eq _ _ (cap j₀ x 0)
                                                 (cap j₀ z 0) _ _ q30 q31 :); have q35 := (fun (q33 : ShelfModel.Sample) => @q0 (q2 (q11.run (q14.run (q22.run q33)))) (q4 (q11.run (q14.run (q22.run q33)))) (q12 (q14.run (q22.run q33))) (q15
                                                 (q22.run q33)) (q23 q33) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q32 q35) :) :); (Transfer.discharge _ _ (Deck n J) _ _ q21 q37 :) :); (Transfer.discharge _ _ _ _ _
                                                 (Rep.reidx q5 q11) q38 :) :); (Transfer.discharge _ _ (Deck n J) _ _ q10 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :)
                                               exact Transfer.doneClose _ _ q45); clear J n run w j₀ a b y h this x z; intro n J x j₀ z); simp
    rw [e]
  intro t tn x j i
  have e (p : Policy n I J) z : link j₀ p t (ipair z i) =
      ipair (cap j₀ z t) (p t (cap j₀ z t) (get j₀ z t) i) := by (suffices q0 : ∀ {n : ℕ} {J I : Type} (j₀ : J) (p : ℕ → (Fin n → J) → J → I → I) (t : ℕ) (z : Fin n → J) (i : I), (fun t p_1 =>
                                                                    have x := fun i => if i.val < t then p_1.1 i else j₀; (x, p t x (if h : t < n then p_1.1 ⟨t, h⟩ else j₀) p_1.2)) t (z, i) = (fun i => if i.val < t then z i else j₀, p t
                                                                    (fun i => if i.val < t then z i else j₀) (if h : t < n then z ⟨t, h⟩ else j₀) i) from (by
                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                     let q6 := GermKit.U.standard Type
                                                                     let q18 := Deck n J
                                                                     let q26 := Arr J (Arr I I)
                                                                     let q29 := Arr q18 q26
                                                                     let q46 := ProdObj q18 I
                                                                     let q47 := Arr q46 q46
                                                                     have q48 := @ieval._proof_1 q46 q46 (ieval (link j₀ p) t) (ipair z i)
                                                                     have q119 := fun (q62 : ShelfModel.Stage) => have q117 := (fun (q63 : ShelfModel.Sample → ℕ) (q64 : Rep q62 n q63) => have q115 := (fun (q65 : ShelfModel.Sample → Type)
                                                                       (q66 : Rep q62 J q65) => have q114 := (fun (q67 : Reidx q62) (q68 : (i : ShelfModel.Sample) → q65 (q67.run i)) (q69 : Rep q67.stage j₀ q68) =>
                                                                       have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q67.stage) (@Transfer.tr_std q67.stage Type ℕ) :);
                                                                       have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q63 (q67.run i)) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q64 q67) :);
                                                                       have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q63
                                                                       (q67.run i))) (@Transfer.Prog.models_empty q67.stage) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q65 (q67.run i)) q75
                                                                       (Rep.reidx q66 q67) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q18 _
                                                                       (fun i => Fin (q63 (q67.run i)) → q65 (q67.run i)) (@Transfer.Prog.models_empty q67.stage) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _
                                                                       (fun i => q65 (q67.run i)) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q66 q67) :); have q112 := (fun (q70 : ShelfModel.Sample → Type)
                                                                       (q71 : Rep q67.stage I q70) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q70 (@Transfer.Prog.models_empty q67.stage) q71 :);
                                                                       have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q70 q80 q71 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q81 :);
                                                                       have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Arr I I) _ (fun i => q70 i → q70 i) q79 q82 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                       ρ.1.2 → ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q26 _ (fun i => q65 (q67.run i) → q70 i → q70 i) q78 q84 :);
                                                                       have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q29 _ (fun i => (Fin (q63
                                                                       (q67.run i)) → q65 (q67.run i)) → q65 (q67.run i) → q70 i → q70 i) q72 q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q87 :);
                                                                       have q110 := (fun (q89 : Reidx q67.stage) (q90 : (i : ShelfModel.Sample) → ℕ → (Fin (q63 (q67.run (q89.run i))) → q65 (q67.run (q89.run i))) → q65 (q67.run
                                                                       (q89.run i)) → q70 (q89.run i) → q70 (q89.run i)) (q91 : Rep q89.stage p q90) => have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q63
                                                                       (q67.run (q89.run i))) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx (Rep.reidx q64 q67) q89) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _
                                                                       (fun i => q65 (q67.run (q89.run i))) q92 (Rep.reidx (Rep.reidx q66 q67) q89) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q70
                                                                       (q89.run i)) q93 (Rep.reidx q71 q89) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j₀ _ (fun i => q68 (q89.run i)) q94 (Rep.reidx q69 q89) :);
                                                                       have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ → (Fin ρ.1.1.1.2 → ρ.1.1.2) → ρ.1.1.2 → ρ.1.2 → ρ.1.2) (Policy n I J) _ p _ q90 q95 q91 :);
                                                                       have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q89.stage) (@Transfer.tr_std q89.stage Type ℕ) :);
                                                                       have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q63 (q67.run (q89.run i)))) (@Transfer.Prog.models_empty q89.stage)
                                                                       (@Transfer.Prog.rep_readType _ _ _ _ _ q92) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q65 (q67.run (q89.run i))) q98 (Rep.reidx
                                                                       (Rep.reidx q66 q67) q89) :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       Type) q6 _ q18 _ (fun i => Fin (q63 (q67.run (q89.run i))) → q65 (q67.run (q89.run i))) (@Transfer.Prog.models_empty q89.stage) q100 :);
                                                                       have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q70 (q89.run i)) q101 (Rep.reidx q71 q89) :); have q103 := (Transfer.Prog.rep_readType _
                                                                       (fun ρ => ρ.1.2 × ρ.2) _ _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q46 _ (fun i => (Fin (q63 (q67.run (q89.run i))) → q65 (q67.run
                                                                       (q89.run i))) × q70 (q89.run i)) (@Transfer.Prog.models_empty q89.stage) q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q46 _ (fun i => (Fin
                                                                       (q63 (q67.run (q89.run i))) → q65 (q67.run (q89.run i))) × q70 (q89.run i)) q104 q103 :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q105 :);
                                                                       have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q47 _ (fun i => (Fin (q63 (q67.run (q89.run i))) → q65 (q67.run (q89.run i))) × q70 (q89.run i) → (Fin
                                                                       (q63 (q67.run (q89.run i))) → q65 (q67.run (q89.run i))) × q70 (q89.run i)) q97 q106 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q107 :);
                                                                       have q109 := (@Transfer.Prog.fits q89.stage
                                                                       ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × ρ.1.2) × (ℕ → (Fin ρ.1.1.1.2 → ρ.1.1.2) → ρ.1.1.2 → ρ.1.2 → ρ.1.2)) (fun ρ =>
                                                                       ℕ → (Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) × ρ.1.1.2 → (Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) × ρ.1.1.2) (fun ρ t p => let x := fun i => if i.val < t then p.1 i else ρ.1.2; (x, ρ.2 t x
                                                                       (if h : t < ρ.1.1.1.1.2 then p.1 ⟨t, h⟩ else ρ.1.2) p.2)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × ρ.1.2) (fun ρ =>
                                                                       ℕ → (Fin ρ.1.1.1.2 → ρ.1.1.2) → ρ.1.1.2 → ρ.1.2 → ρ.1.2) (Policy n I J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => ρ.1.2) J
                                                                       (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q6 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6
                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) I) j₀) p) (Trace.Link q46) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q63 (q67.run (q89.run i))⟩, q65
                                                                       (q67.run (q89.run i))⟩, q70 (q89.run i)⟩, q68 (q89.run i)⟩, q90 i⟩) q96 q108 :); (Transfer.doneBase q89.stage _ q109 :) :); (Transfer.discharge _ _
                                                                       (Policy n I J) _ _ q88 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67.stage (Type 1) Type) q112 :) :);
                                                                       (Transfer.discharge _ _ _ _ _ q66 q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 (Type 1) Type) q115 :) :);
                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 Type ℕ) q117 :)
                                                                     let q136 := cap j₀ z t
                                                                     let q137 := ieval (ieval p t) q136
                                                                     let q138 := ieval q137 (Deck.get j₀ z t)
                                                                     let q139 := ieval q138 i
                                                                     have q142 := @ieval._proof_1 J (Arr I I) q137 (Deck.get j₀ z t)
                                                                     have q190 := fun (q1 : ShelfModel.Stage) => have q188 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q186 := (fun (q4 : ShelfModel.Sample → Type)
                                                                       (q5 : Rep q1 J q4) => have q184 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 I q7) => have q183 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4
                                                                       (q9.run i)) (q11 : Rep q9.stage j₀ q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q9.stage)
                                                                       (@Transfer.tr_std q9.stage Type ℕ) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run i))
                                                                       (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :);
                                                                       have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q14 :);
                                                                       have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q9.run i)) q15 (Rep.reidx q5 q9) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                       ρ.1.2 → ρ.2) _ _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q18 _ (fun i => Fin (q2 (q9.run i)) → q4 (q9.run i))
                                                                       (@Transfer.Prog.models_empty q9.stage) q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q9.run i))
                                                                       (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q7 (q9.run i))
                                                                       (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q8 q9) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q7 (q9.run i)) q21
                                                                       (Rep.reidx q8 q9) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
                                                                       (Arr I I) _ (fun i => q7 (q9.run i) → q7 (q9.run i)) q20 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :);
                                                                       have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q26 _ (fun i => q4 (q9.run i) → q7 (q9.run i) → q7 (q9.run i)) q19 q25 :);
                                                                       have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q29 _ (fun i => (Fin (q2
                                                                       (q9.run i)) → q4 (q9.run i)) → q4 (q9.run i) → q7 (q9.run i) → q7 (q9.run i)) q12 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :);
                                                                       have q181 := (fun (q32 : Reidx q9.stage) (q33 : (i : ShelfModel.Sample) → ℕ → (Fin (q2 (q9.run (q32.run i))) → q4 (q9.run (q32.run i))) → q4 (q9.run (q32.run i)) → q7
                                                                       (q9.run (q32.run i)) → q7 (q9.run (q32.run i))) (q34 : Rep q32.stage p q33) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2
                                                                       (q9.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _
                                                                       (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q9) q32))) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4
                                                                       (q9.run (q32.run i))) q37 (Rep.reidx (Rep.reidx q5 q9) q32) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q179 := (fun
                                                                       (q35 : ShelfModel.Sample → ℕ) (q36 : Rep q32.stage t q35) => have q178 := (fun (q40 : Reidx q32.stage) (q41 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q32.run
                                                                       (q40.run i)))) → q4 (q9.run (q32.run (q40.run i)))) (q42 : Rep q40.stage z q41) => have q176 := (fun (q43 : Reidx q40.stage) (q44 : (i : ShelfModel.Sample) → q7 (q9.run
                                                                       (q32.run (q40.run (q43.run i))))) (q45 : Rep q43.stage i q44) => have q49 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q32) q40) q43 :);
                                                                       have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run (q32.run (q40.run (q43.run i)))))
                                                                       (@Transfer.Prog.models_empty q43.stage) q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _
                                                                       (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 (q9.run (q32.run (q40.run (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) q51 :); have q53 := (Rep.reidx
                                                                       (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q32) q40) q43 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q9.run (q32.run (q40.run
                                                                       (q43.run i))))) q52 q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       Type) q6 _ q18 _ (fun i => Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run (q43.run i)))))
                                                                       (@Transfer.Prog.models_empty q43.stage) q55 :); have q57 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q9) q32) q40) q43 :); have q58 := (Transfer.Prog.models_push _
                                                                       (fun ρ => Type) q6 _ I _ (fun i => q7 (q9.run (q32.run (q40.run (q43.run i))))) q56 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :);
                                                                       have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q46 _ (fun i => (Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run
                                                                       (q43.run i))))) × q7 (q9.run (q32.run (q40.run (q43.run i))))) (@Transfer.Prog.models_empty q43.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       Type) q6 _ q46 _ (fun i => (Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run (q43.run i))))) × q7 (q9.run (q32.run (q40.run
                                                                       (q43.run i))))) q60 q59 :); have q120 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q32) q40) q43 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _
                                                                       (fun i => q4 (q9.run (q32.run (q40.run (q43.run i))))) q50 q53 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q7 (q9.run (q32.run
                                                                       (q40.run (q43.run i))))) q121 q57 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j₀ _ (fun i => q10 (q32.run (q40.run (q43.run i)))) q122 q120 :);
                                                                       have q124 := (Transfer.Prog.models_push _ (fun ρ => ℕ → (Fin ρ.1.1.1.2 → ρ.1.1.2) → ρ.1.1.2 → ρ.1.2 → ρ.1.2) (Policy n I J) _ p _ (fun i => q33 (q40.run
                                                                       (q43.run i))) q123 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q33 q34 q40) q43) :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (Transfer.doneClose _ _ q119) _ q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q43.stage)
                                                                       (@Transfer.tr_std q43.stage Type ℕ) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q47 _ (fun i => (Fin (q2 (q9.run (q32.run (q40.run
                                                                       (q43.run i))))) → q4 (q9.run (q32.run (q40.run (q43.run i))))) × q7 (q9.run (q32.run (q40.run (q43.run i)))) → (Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4
                                                                       (q9.run (q32.run (q40.run (q43.run i))))) × q7 (q9.run (q32.run (q40.run (q43.run i))))) q126 (@Transfer.Prog.rep_readType _ _ _ _ _ q61) :);
                                                                       have q128 := (@Transfer.Prog.models_push ((q43.stage : ShelfModel.Stage) :) ((_ : (_ : PUnit.{1}) × Type) × Type) (((fun ρ =>
                                                                       ρ.1.2 → ρ.2) : ((_ : (_ : PUnit.{1}) × Type) × Type → Type)) :) (((Arr (fixed ℕ) q47) : Obj) :) (((Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty (fixed ℕ)) q47) : (Transfer.Prog.Env ((_ : (_ : PUnit.{1}) × Type) × Type))) :)
                                                                       (((link j₀ p) : (NSA.Obj.El (Trace.Link q46))) :) (((fun i => ⟨⟨PUnit.unit, ℕ⟩, (Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run
                                                                       (q43.run i))))) × q7 (q9.run (q32.run (q40.run (q43.run i)))) → (Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run (q43.run i))))) × q7
                                                                       (q9.run (q32.run (q40.run (q43.run i))))⟩) : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (((fun i t p =>
                                                                       have x := fun i_1 => if i_1.val < t then p.1 i_1 else q10 (q32.run (q40.run (q43.run i))); (x, q33 (q40.run (q43.run i)) t x (if h : t < q2 (q9.run (q32.run (q40.run
                                                                       (q43.run i)))) then p.1 ⟨t, h⟩ else q10 (q32.run (q40.run (q43.run i)))) p.2)) : ((i : ShelfModel.Sample) → ℕ → (Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4
                                                                       (q9.run (q32.run (q40.run (q43.run i))))) × q7 (q9.run (q32.run (q40.run (q43.run i)))) → (Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run
                                                                       (q40.run (q43.run i))))) × q7 (q9.run (q32.run (q40.run (q43.run i)))))) :) q127 q125 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ t _
                                                                       (fun i => q35 (q40.run (q43.run i))) q128 (Rep.reidx (Rep.reidx q36 q40) q43) :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q47
                                                                       (link j₀ p) t) _ q129 :); have q131 := (@Transfer.Prog.models_push ((q43.stage : ShelfModel.Stage) :) ((_ : (_ : PUnit.{1}) × Type) × Type) (((fun ρ =>
                                                                       ρ.1.2 → ρ.2) : ((_ : (_ : PUnit.{1}) × Type) × Type → Type)) :) ((q47 : Obj) :) (((Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q46) q46) : (Transfer.Prog.Env ((_ : (_ : PUnit.{1}) × Type) × Type))) :) (((ieval
                                                                       (link j₀ p) t) : (NSA.Obj.El q47)) :) (((fun i => ⟨⟨PUnit.unit, (Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run (q43.run i))))) × q7
                                                                       (q9.run (q32.run (q40.run (q43.run i))))⟩, (Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run (q43.run i))))) × q7 (q9.run (q32.run
                                                                       (q40.run (q43.run i))))⟩) : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (((fun i p =>
                                                                       have x := fun i_1 => if i_1.val < q35 (q40.run (q43.run i)) then p.1 i_1 else q10 (q32.run (q40.run (q43.run i))); (x, q33 (q40.run (q43.run i)) (q35 (q40.run
                                                                       (q43.run i))) x (if h : q35 (q40.run (q43.run i)) < q2 (q9.run (q32.run (q40.run (q43.run i)))) then p.1 ⟨q35 (q40.run (q43.run i)), h⟩ else q10 (q32.run (q40.run
                                                                       (q43.run i)))) p.2)) : ((i : ShelfModel.Sample) → (Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run (q43.run i))))) × q7 (q9.run (q32.run
                                                                       (q40.run (q43.run i)))) → (Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run (q43.run i))))) × q7 (q9.run (q32.run (q40.run
                                                                       (q43.run i)))))) :) q61 q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q18 _ z _ (fun i => q41 (q43.run i)) q58
                                                                       (@Rep.reidx _ q18 _ z q41 q42 q43) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q44 q132 q45 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@ipair._proof_1 q18 I z i) _ q133 :); have q135 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
                                                                       ρ.1.1.2) q46 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q47 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q46) q46) (ieval (link j₀ p) t)) (ipair z i) (fun i => ⟨⟨⟨PUnit.unit, (Fin (q2 (q9.run (q32.run
                                                                       (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run (q43.run i))))) × q7 (q9.run (q32.run (q40.run (q43.run i))))⟩, (Fin (q2 (q9.run (q32.run (q40.run
                                                                       (q43.run i))))) → q4 (q9.run (q32.run (q40.run (q43.run i))))) × q7 (q9.run (q32.run (q40.run (q43.run i))))⟩, fun p =>
                                                                       have x := fun i_1 => if i_1.val < q35 (q40.run (q43.run i)) then p.1 i_1 else q10 (q32.run (q40.run (q43.run i))); (x, q33 (q40.run (q43.run i)) (q35 (q40.run
                                                                       (q43.run i))) x (if h : q35 (q40.run (q43.run i)) < q2 (q9.run (q32.run (q40.run (q43.run i)))) then p.1 ⟨q35 (q40.run (q43.run i)), h⟩ else q10 (q32.run (q40.run
                                                                       (q43.run i)))) p.2)⟩) (fun i => (q41 (q43.run i), q44 i)) q131 q134 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@cap._proof_1 J n j₀ z t) _
                                                                       (@Transfer.Prog.models_push _ _ _ J _ j₀ _ _ (@Transfer.Prog.models_push _ _ _ q18 _ z _ _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q121 (Rep.reidx
                                                                       (Rep.reidx q36 q40) q43)) (@Rep.reidx _ q18 _ z q41 q42 q43)) q120) :); have q141 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                       (fun ρ => ρ.1.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q18) I) q136
                                                                       (fun i => ⟨⟨PUnit.unit, Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run (q43.run i))))⟩, q7 (q9.run (q32.run (q40.run (q43.run i))))⟩)
                                                                       (fun i i_1 => if i_1.val < q35 (q40.run (q43.run i)) then q41 (q43.run i) i_1 else q10 (q32.run (q40.run (q43.run i)))) q58 q140 :);
                                                                       have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q9.run (q32.run (q40.run (q43.run i))))) (@Transfer.Prog.models_empty q43.stage) q53 :);
                                                                       have q144 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q7 (q9.run (q32.run (q40.run (q43.run i))))) (@Transfer.Prog.models_empty q43.stage) q57 :);
                                                                       have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q7 (q9.run (q32.run (q40.run (q43.run i))))) q144 q57 :);
                                                                       have q146 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Arr I I) _ (fun i => q7
                                                                       (q9.run (q32.run (q40.run (q43.run i)))) → q7 (q9.run (q32.run (q40.run (q43.run i))))) q143 q146 :); have q148 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       Type) q6 _ q26 _ (fun i => q4 (q9.run (q32.run (q40.run (q43.run i)))) → q7 (q9.run (q32.run (q40.run (q43.run i)))) → q7 (q9.run (q32.run (q40.run (q43.run i))))) q56
                                                                       (@Transfer.Prog.rep_readType _ _ _ _ _ q147) :); have q149 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q148 :); have q150 := (Transfer.Prog.models_push _
                                                                       (fun ρ => Type) q6 _ q29 _ (fun i => (Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run
                                                                       (q43.run i)))) → q7 (q9.run (q32.run (q40.run (q43.run i)))) → q7 (q9.run (q32.run (q40.run (q43.run i))))) q126 q149 :); have q151 := (Transfer.Prog.models_push _
                                                                       (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) q29) _ p _ (fun i => q33 (q40.run (q43.run i))) q150 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q33 q34 q40) q43) :);
                                                                       have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ t _ (fun i => q35 (q40.run (q43.run i))) q151 (Rep.reidx (Rep.reidx q36 q40) q43) :);
                                                                       have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q29 p t) _ q152 :); have q154 := (@Transfer.Prog.models_push q43.stage
                                                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                       Type) q6 Transfer.Prog.empty q18) q26) (ieval p t) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run
                                                                       (q43.run i))))⟩, q4 (q9.run (q32.run (q40.run (q43.run i)))) → q7 (q9.run (q32.run (q40.run (q43.run i)))) → q7 (q9.run (q32.run (q40.run (q43.run i))))⟩) (fun i => q33
                                                                       (q40.run (q43.run i)) (q35 (q40.run (q43.run i)))) q148 q153 :); have q155 := (@Transfer.Prog.models_push q43.stage
                                                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q29
                                                                       (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q18) q26) (ieval p t)) q136
                                                                       (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run (q43.run i))))⟩, q4 (q9.run (q32.run (q40.run
                                                                       (q43.run i)))) → q7 (q9.run (q32.run (q40.run (q43.run i)))) → q7 (q9.run (q32.run (q40.run (q43.run i))))⟩, q33 (q40.run (q43.run i)) (q35 (q40.run (q43.run i)))⟩)
                                                                       (fun i i_1 => if i_1.val < q35 (q40.run (q43.run i)) then q41 (q43.run i) i_1 else q10 (q32.run (q40.run (q43.run i)))) q154 q140 :);
                                                                       have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q18 q26 (ieval p t) q136) _ q155 :); have q157 := (@Transfer.Prog.models_push q43.stage
                                                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                       Type) q6 Transfer.Prog.empty J) (Arr I I)) q137 (fun i => ⟨⟨PUnit.unit, q4 (q9.run (q32.run (q40.run (q43.run i))))⟩, q7 (q9.run (q32.run (q40.run (q43.run i)))) → q7
                                                                       (q9.run (q32.run (q40.run (q43.run i))))⟩) (fun i => q33 (q40.run (q43.run i)) (q35 (q40.run (q43.run i))) fun i_1 => if i_1.val < q35 (q40.run (q43.run i)) then q41
                                                                       (q43.run i) i_1 else q10 (q32.run (q40.run (q43.run i)))) q147 q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q35 (q40.run
                                                                       (q43.run i))) q143 (Rep.reidx (Rep.reidx q36 q40) q43) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run (q32.run (q40.run
                                                                       (q43.run i))))) q158 q49 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) q18 _ z _ (fun i => q41 (q43.run i)) q159 (Rep.reidx q42 q43) :);
                                                                       have q161 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) J _ j₀ _ (fun i => q10 (q32.run (q40.run (q43.run i)))) q160 q120 :);
                                                                       have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (@get._proof_1 J n j₀ z t) _ q161 :); have q163 := (@Transfer.Prog.models_push q43.stage
                                                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q26
                                                                       (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty J) (Arr I I)) q137)
                                                                       (Deck.get j₀ z t) (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run (q32.run (q40.run (q43.run i))))⟩, q7 (q9.run (q32.run (q40.run (q43.run i)))) → q7 (q9.run (q32.run (q40.run
                                                                       (q43.run i))))⟩, q33 (q40.run (q43.run i)) (q35 (q40.run (q43.run i))) fun i_1 => if i_1.val < q35 (q40.run (q43.run i)) then q41 (q43.run i) i_1 else q10 (q32.run
                                                                       (q40.run (q43.run i)))⟩) (fun i => if h : q35 (q40.run (q43.run i)) < q2 (q9.run (q32.run (q40.run (q43.run i)))) then q41 (q43.run i) ⟨q35 (q40.run
                                                                       (q43.run i)), h⟩ else q10 (q32.run (q40.run (q43.run i)))) q157 q162 :); have q164 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                       (fun ρ => ρ.1.2 → ρ.2) (Arr I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                       Type) q6 Transfer.Prog.empty I) I) q138 (fun i => ⟨⟨PUnit.unit, q7 (q9.run (q32.run (q40.run (q43.run i))))⟩, q7 (q9.run (q32.run (q40.run (q43.run i))))⟩) (fun i => q33
                                                                       (q40.run (q43.run i)) (q35 (q40.run (q43.run i))) (fun i_1 => if i_1.val < q35 (q40.run (q43.run i)) then q41 (q43.run i) i_1 else q10 (q32.run (q40.run (q43.run i))))
                                                                       (if h : q35 (q40.run (q43.run i)) < q2 (q9.run (q32.run (q40.run (q43.run i)))) then q41 (q43.run i) ⟨q35 (q40.run (q43.run i)), h⟩ else q10 (q32.run (q40.run
                                                                       (q43.run i))))) q145 (Transfer.Prog.rep_read _ _ _ _ _ q142 _ q163) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q44 q164 q45 :);
                                                                       have q166 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I I q138 i) _ q165 :); have q167 := (@Transfer.Prog.models_push q43.stage
                                                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q18 (Transfer.Prog.push
                                                                       ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q18) I) q136) q139 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2
                                                                       (q9.run (q32.run (q40.run (q43.run i))))) → q4 (q9.run (q32.run (q40.run (q43.run i))))⟩, q7 (q9.run (q32.run (q40.run (q43.run i))))⟩, fun i_1 => if i_1.val < q35
                                                                       (q40.run (q43.run i)) then q41 (q43.run i) i_1 else q10 (q32.run (q40.run (q43.run i)))⟩) (fun i => q33 (q40.run (q43.run i)) (q35 (q40.run (q43.run i))) (fun i_1 =>
                                                                       if i_1.val < q35 (q40.run (q43.run i)) then q41 (q43.run i) i_1 else q10 (q32.run (q40.run (q43.run i)))) (if h : q35 (q40.run (q43.run i)) < q2 (q9.run (q32.run
                                                                       (q40.run (q43.run i)))) then q41 (q43.run i) ⟨q35 (q40.run (q43.run i)), h⟩ else q10 (q32.run (q40.run (q43.run i)))) (q44 i)) q141 q166 :);
                                                                       have q168 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q18 I q136 q139) _ q167 :); have q169 := (Transfer.tr_eq _ _ (ieval (ieval (link j₀ p) t) (ipair z i))
                                                                       (ipair q136 q139) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q135) q168 :);
                                                                       have q174 : (∀ (q170 : ShelfModel.Sample), (fun t p => have x := fun i => if i.val < t then p.1 i else q10 (q32.run (q40.run (q43.run q170))); (x, q33 (q40.run
                                                                         (q43.run q170)) t x (if h : t < q2 (q9.run (q32.run (q40.run (q43.run q170)))) then p.1 ⟨t, h⟩ else q10 (q32.run (q40.run (q43.run q170)))) p.2)) (q35 (q40.run
                                                                         (q43.run q170))) (q41 (q43.run q170), q44 q170) = (fun i => if i.val < q35 (q40.run (q43.run q170)) then q41 (q43.run q170) i else q10 (q32.run (q40.run
                                                                         (q43.run q170))), q33 (q40.run (q43.run q170)) (q35 (q40.run (q43.run q170))) (fun i => if i.val < q35 (q40.run (q43.run q170)) then q41 (q43.run q170) i else q10
                                                                         (q32.run (q40.run (q43.run q170)))) (if h : q35 (q40.run (q43.run q170)) < q2 (q9.run (q32.run (q40.run (q43.run q170)))) then q41 (q43.run q170) ⟨q35 (q40.run
                                                                         (q43.run q170)), h⟩ else q10 (q32.run (q40.run (q43.run q170)))) (q44 q170))) := (fun (q170 : ShelfModel.Sample) => let q171 := (q40.run (q43.run q170) :);
                                                                       let q172 := (q9.run (q32.run q171) :); (@q0 (q2 q172) (q4 q172) (q7 q172) (q10 (q32.run q171)) (q33 q171) (q35 q171) (q41 (q43.run q170)) (q44 q170) :) :);
                                                                       (Transfer.doneBase q43.stage _ (Transfer.finish _ _ q169 q174) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q9) q32) q40) q176 :) :);
                                                                       (Transfer.discharge _ _ q18 _ _ q39 q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32.stage Type ℕ) q179 :) :); (Transfer.discharge _ _
                                                                       (Policy n I J) _ _ q31 q181 :) :); (Transfer.discharge _ _ _ _ _ q5 q183 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q184 :) :);
                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q186 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q188 :)
                                                                     exact Transfer.doneClose _ _ q190); clear I J n run w j₀ a b X lX bX y h this t tn x j i p z; intro n J I j₀ p t z i); rfl
  have l : t < t+1 := by (suffices q0 : ∀ (x27 : ℕ), @LT.lt ℕ _ x27 (@HAdd.hAdd ℕ ℕ ℕ _ x27 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from (by
                             set_option backward.isDefEq.respectTransparency false in
                             have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                               (@instAddHy._proof_1 ℕ instAddNat t 1) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t + 1) _ (fun i => q2 i + 1) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                               ρ.1.2 < ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                             exact Transfer.doneClose _ _ q13); clear t tn e; intro t); omega
  rw [h.step t tn,e,e,cap_cap _ _ l.le,get_cap _ _ l,cap_write,get_write _ _ tn]

end Cast
end OAI.NumberTheory.EllipticRank.SAM
