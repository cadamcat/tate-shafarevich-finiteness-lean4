-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Unroll
public import OAI.NumberTheory.EllipticRank.SAM.Marks
public import OAI.Compat.Mathlib433

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
variable {I : NSA.Obj.{0}}

/-- A relaxed-start exact midpoint program run. -/
structure Trace (c : Clock G) (n : ℕˢ) (a b : ℕˢ → I → I)
    (X : I → V.Flag) (Y : ℕˢ → I → V.Flag) : Prop where
  lic : Legal Y
  within (t i) : (Y t i).Within 0 1
  holds {g} : (∀ i, Holds g (X i)) → ∀ t i, Holds g (Y t i)
  zero (i) : (Y 0 i).d (X i) ^ 2 ≺ₐ[c.d] 1 ∧
    (n = c.L → (Y 0 i).d (X i) ^ 2 ≺ₐ[G.res c.S] 1)
  step (t) : t < n → ∀ i, Y (t+1) i = (Y t (a t i)).mid (Y t (b t i))

namespace Trace
open _root_.OAI.NumberTheory.EllipticRank.SAM.Tree Marks

abbrev Link (I : NSA.Obj.{0}) := fixed ℕ ⟶ᵢ I ⟶ᵢ I

def rule (a b : Link I) (s M : ℕˢ) : Rule (I ×ᵢ fixed ℕ) (Rung M) :=
  @Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% ρ.1).1).2))) × (ℕ → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2)))
    (fun (ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% ρ.1).1).2))) × (ℕ → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2))) =>
    ℕ → ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) × ℕ) → (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (delta% (delta% (delta% (delta% ρ.1).1).1).2) (@OfNat.ofNat ℕ
    (nat_lit 1) One.toOfNat1))) → Bool → (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) × ℕ) (fun ρ t ik j d => let m := (delta% (delta% (delta% ρ.1).1).2) * 2 ^ t; let k := (delta% ik.2); let l := max (k - m) (min k
    (min m j.val)); if d = true then ((delta% (delta% ρ.1).2) t (delta% ik.1), k - l) else ((delta% ρ.2) t (delta% ik.1), l)) (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% ρ.1).1).2))) (fun ρ =>
    ℕ → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Link I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ =>
    ℕ → (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% ρ.1).1).2)) (Link I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) M) s) b) a) (Rule (ProdObj I (fixed ℕ)) (Rung M)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q6 := GermKit.U.standard Type
       let q33 := ProdObj I (fixed ℕ)
       let q46 := Arr (Rung M) (Arr (fixed Bool) q33)
       have q60 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :); have q58 := (fun
         (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 s q2) => have q56 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :);
         have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Arr I I) _
         (fun i => q4 i → q4 i) q7 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q55 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → ℕ → q4 (q13.run i) → q4 (q13.run i))
         (q15 : Rep q13.stage b q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type ℕ) :);
         have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q5 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i =>
         q4 (q13.run i)) q17 (Rep.reidx q5 q13) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Arr I I) _ (fun i => q4 (q13.run i) → q4
         (q13.run i)) q16 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q54 := (fun (q22 : Reidx q13.stage) (q23 : (i : ShelfModel.Sample) → ℕ → q4 (q13.run (q22.run i)) → q4 (q13.run
         (q22.run i))) (q24 : Rep q22.stage a q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q13.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q5 q13) q22) :);
         have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage Type ℕ) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q6 _ q33 _ (fun i => q4 (q13.run (q22.run i)) × ℕ) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q27 (@Transfer.tr_std q22.stage Type ℕ))) :);
         have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage Type Bool) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q6 _ q33 _ (fun i => q4 (q13.run (q22.run i)) × ℕ) q41 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q27 (@Transfer.tr_std q22.stage Type ℕ))) :);
         have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q52 := (fun (q25 : ShelfModel.Sample → ℕ) (q26 : Rep q22.stage M q25) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ M _ q25 q27 q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q2 (q13.run (q22.run i))) q28 (Rep.reidx (Rep.reidx q3 q13) q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
         ℕ → ρ.1.1.2 → ρ.1.1.2) (Link I) _ b _ (fun i => q14 (q22.run i)) q29 (@Rep.reidx _ _ _ b q14 q15 q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.1.2 → ρ.1.1.1.2) (Link I) _ a _ q23 q30 q24 :);
         have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ q25 (@Transfer.Prog.models_empty q22.stage) q26 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q35
         (@Transfer.tr_std q22.stage ℕ 1) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat M 1) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (M + 1) _ (fun i => q25 i + 1)
         (@Transfer.Prog.models_empty q22.stage) q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Rung M) _ (fun i => Fin (q25 i + 1))
         (@Transfer.Prog.models_empty q22.stage) q39 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Arr (fixed Bool) q33) _ (fun i => Bool → q4 (q13.run (q22.run i)) × ℕ) q40 q43 :);
         have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q46 _ (fun i => Fin (q25 i + 1) → Bool → q4 (q13.run (q22.run i)) × ℕ) q34 q45 :);
         have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Arr q33 q46) _ (fun i => q4 (q13.run (q22.run i)) × ℕ → Fin (q25 i + 1) → Bool → q4
         (q13.run (q22.run i)) × ℕ) q32 q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q49 :); have q51 := (@Transfer.Prog.fits q22.stage
         ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → ρ.1.1.2 → ρ.1.1.2)) × (ℕ → ρ.1.1.1.2 → ρ.1.1.1.2)) (fun ρ => ℕ → ρ.1.1.1.1.2 × ℕ → Fin (ρ.1.1.1.2 + 1) → Bool → ρ.1.1.1.1.2 × ℕ) ((fun ρ t ik j d =>
         let m := ρ.1.1.2 * 2 ^ t; let k := ik.2; let l := max (k - m) (min k (min m j.val)); if d = true then (ρ.1.2 t ik.1, k - l) else
         (ρ.2 t ik.1, l) : ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → ρ.1.1.2 → ρ.1.1.2)) × (ℕ → ρ.1.1.1.2 → ρ.1.1.1.2)) → ℕ → ρ.1.1.1.1.2 × ℕ → Fin (ρ.1.1.1.2 + 1) → Bool → ρ.1.1.1.1.2 × ℕ)) :) (Transfer.Prog.push
         ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → ρ.1.1.2 → ρ.1.1.2)) (fun ρ => ℕ → ρ.1.1.1.2 → ρ.1.1.1.2) (Link I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => ℕ → ρ.1.1.2 → ρ.1.1.2) (Link I)
         (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty I) M) s) b) a)
         (Rule q33 (Rung M)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q4 (q13.run (q22.run i))⟩, q25 i⟩, q2 (q13.run (q22.run i))⟩, q14 (q22.run i)⟩, q23 i⟩) q31 q50 :); (Transfer.doneBase q22.stage _ q51 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q22.stage Type ℕ) q52 :) :); (Transfer.discharge _ _ (Link I) _ _ q21 q54 :) :); (Transfer.discharge _ _ (Link I) _ _ q12 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
         (Type 1) Type) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q58 :)
       exact Transfer.doneClose _ _ q60))

theorem target_properties (a b : Link I) (s M n : ℕˢ) (p : Path n (Rung M))
    (i : I) (k l : ℕˢ) (h : k ≤ l) :
    let x := target (rule a b s M) p (ipair i k)
    let y := target (rule a b s M) p (ipair i l)
    ifst x = ifst y ∧ isnd x ≤ isnd y ∧ (k = 0 → isnd x = 0) := by
  dsimp
  revert i k l h; (suffices q0 : ∀ {x8 : Type}, ∀ (x9 : ℕ), ∀ (x10 : ℕ), ∀ (x11 : ℕ → x8 → x8), ∀ (x12 : ℕ → x8 → x8), ∀ (x13 : ℕ), ∀ (x14 : @Subtype (@List (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x9 (@OfNat.ofNat ℕ
                     (nat_lit 1) One.toOfNat1))) Bool)) (fun l => List.length l ≤ x13)), ∀ (i : x8), ∀ (k : ℕ), ∀ (l : ℕ), (k ≤ l) → @And ((target' (fun t ik j d => have m := x10 * 2 ^ t; have k := ik.2; have l := max (k - m) (min k
                     (min m j.val)); if d = true then (x11 t ik.1, k - l) else (x12 t ik.1, l)) x14.val (i, k)).1 = (target' (fun t ik j d => have m := x10 * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val));
                     if d = true then (x11 t ik.1, k - l) else (x12 t ik.1, l)) x14.val (i, l)).1) (@And ((target' (fun t ik j d => have m := x10 * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then
                     (x11 t ik.1, k - l) else (x12 t ik.1, l)) x14.val (i, k)).2 ≤ (target' (fun t ik j d => have m := x10 * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (x11 t ik.1, k - l) else
                     (x12 t ik.1, l)) x14.val (i, l)).2) ((@Eq ℕ k (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) → @Eq ℕ ((target' (fun t ik j d => have m := x10 * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val));
                     if d = true then (x11 t ik.1, k - l) else (x12 t ik.1, l)) x14.val (i, k)).2) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0))) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      let q4 := GermKit.U.standard Type
                      let q18 := Link I
                      let q56 := ProdObj I (fixed ℕ)
                      let q57 := rule a b s M
                      let q110 := Arr (Rung M) (Arr (fixed Bool) q56)
                      have q124 := fun (q70 : ShelfModel.Stage) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q70) (@Transfer.tr_std q70 Type ℕ) :); have q122 := (fun
                        (q71 : ShelfModel.Sample → ℕ) (q72 : Rep q70 s q71) => have q120 := (fun (q73 : ShelfModel.Sample → Type) (q74 : Rep q70 I q73) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q73
                        (@Transfer.Prog.models_empty q70) q74 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q73 q76 q74 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :);
                        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr I I) _ (fun i => q73 i → q73 i) q75 q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q119 := (fun
                        (q81 : Reidx q70) (q82 : (i : ShelfModel.Sample) → ℕ → q73 (q81.run i) → q73 (q81.run i)) (q83 : Rep q81.stage b q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ)
                        (@Transfer.Prog.models_empty q81.stage) (@Transfer.tr_std q81.stage Type ℕ) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q73 (q81.run i)) (@Transfer.Prog.models_empty q81.stage)
                        (Rep.reidx q74 q81) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q73 (q81.run i)) q85 (Rep.reidx q74 q81) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ =>
                        ρ.1.2 → ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr I I) _ (fun i => q73 (q81.run i) → q73 (q81.run i)) q84 q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ =>
                        ρ.1.2 → ρ.2) _ _ q88 :); have q118 := (fun (q90 : Reidx q81.stage) (q91 : (i : ShelfModel.Sample) → ℕ → q73 (q81.run (q90.run i)) → q73 (q81.run (q90.run i))) (q92 : Rep q90.stage a q91) =>
                        have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q73 (q81.run (q90.run i))) (@Transfer.Prog.models_empty q90.stage) (Rep.reidx (Rep.reidx q74 q81) q90) :);
                        have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q90.stage) (@Transfer.tr_std q90.stage Type ℕ) :); have q101 := (Transfer.Prog.models_push _
                        (fun ρ => Type) q4 _ q56 _ (fun i => q73 (q81.run (q90.run i)) × ℕ) (@Transfer.Prog.models_empty q90.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q95
                        (@Transfer.tr_std q90.stage Type ℕ))) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q90.stage)
                        (@Transfer.tr_std q90.stage Type Bool) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q56 _ (fun i => q73 (q81.run (q90.run i)) × ℕ) q105 (@Transfer.Prog.rep_readType _ _ _ _ _
                        (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q95 (@Transfer.tr_std q90.stage Type ℕ))) :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q106 :); have q116 := (fun
                        (q93 : ShelfModel.Sample → ℕ) (q94 : Rep q90.stage M q93) => have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ q93 q95 q94 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _
                        (fun i => q71 (q81.run (q90.run i))) q96 (Rep.reidx (Rep.reidx q72 q81) q90) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.2 → ρ.1.1.2) q18 _ b _ (fun i => q82 (q90.run i)) q97
                        (@Rep.reidx _ q18 _ b q82 q83 q90) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.1.2 → ρ.1.1.1.2) q18 _ a _ q91 q98 q92 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                        (M + 1) _ (fun i => q93 i + 1) (@Transfer.Prog.models_empty q90.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat M 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ M _ q93 (@Transfer.Prog.models_empty q90.stage) q94) (@Transfer.tr_std _ ℕ _))) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q102 :);
                        have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Rung M) _ (fun i => Fin (q93 i + 1)) (@Transfer.Prog.models_empty q90.stage) q103 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                        (Arr (fixed Bool) q56) _ (fun i => Bool → q73 (q81.run (q90.run i)) × ℕ) q104 q107 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q108 :); have q111 := (Transfer.Prog.models_push _
                        (fun ρ => Type) q4 _ q110 _ (fun i => Fin (q93 i + 1) → Bool → q73 (q81.run (q90.run i)) × ℕ) q101 q109 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q111 :);
                        have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr q56 q110) _ (fun i => q73 (q81.run (q90.run i)) × ℕ → Fin (q93 i + 1) → Bool → q73 (q81.run (q90.run i)) × ℕ) q100 q112 :);
                        have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q113 :); have q115 := (@Transfer.Prog.fits q90.stage
                        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → ρ.1.1.2 → ρ.1.1.2)) × (ℕ → ρ.1.1.1.2 → ρ.1.1.1.2)) (fun ρ => ℕ → ρ.1.1.1.1.2 × ℕ → Fin (ρ.1.1.1.2 + 1) → Bool → ρ.1.1.1.1.2 × ℕ) ((fun ρ t ik j d =>
                        let m := ρ.1.1.2 * 2 ^ t; let k := ik.2; let l := max (k - m) (min k (min m j.val)); if d = true then (ρ.1.2 t ik.1, k - l) else
                        (ρ.2 t ik.1, l) : ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → ρ.1.1.2 → ρ.1.1.2)) × (ℕ → ρ.1.1.1.2 → ρ.1.1.1.2)) → ℕ → ρ.1.1.1.1.2 × ℕ → Fin (ρ.1.1.1.2 + 1) → Bool → ρ.1.1.1.1.2 × ℕ)) :)
                        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → ρ.1.1.2 → ρ.1.1.2)) (fun ρ => ℕ → ρ.1.1.1.2 → ρ.1.1.1.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ =>
                        ℕ → ρ.1.1.2 → ρ.1.1.2) q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                        Type) q4 Transfer.Prog.empty I) M) s) b) a) (Rule q56 (Rung M)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q73 (q81.run (q90.run i))⟩, q93 i⟩, q71 (q81.run (q90.run i))⟩, q82 (q90.run i)⟩, q91 i⟩) q99 q114 :);
                        (Transfer.doneBase q90.stage _ q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q90.stage Type ℕ) q116 :) :); (Transfer.discharge _ _ q18 _ _ q89 q118 :) :);
                        (Transfer.discharge _ _ q18 _ _ q80 q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type 1) Type) q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 Type ℕ) q122 :)
                      have q182 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :); have q180 := (fun
                        (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                        Type) q4 _ I _ q2 q10 q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr I I) _ (fun i => q2 i → q2 i) q9 q12 :);
                        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q178 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 M q5) => have q176 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 s q7) =>
                        have q175 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → ℕ → q2 (q15.run i) → q2 (q15.run i)) (q17 : Rep q15.stage b q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _
                        (fun i => ℕ) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage Type ℕ) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q15.run i))
                        (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q15.run i)) q20 (Rep.reidx q3 q15) :);
                        have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr I I) _ (fun i => q2 (q15.run i) → q2 (q15.run i)) q19 q22 :);
                        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q174 := (fun (q25 : Reidx q15.stage) (q26 : (i : ShelfModel.Sample) → ℕ → q2 (q15.run (q25.run i)) → q2 (q15.run (q25.run i)))
                        (q27 : Rep q25.stage a q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q5 (q15.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q6 q15) q25) :);
                        have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q30 (@Transfer.tr_std q25.stage ℕ 1) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
                        (@instAddHy._proof_1 ℕ instAddNat M 1) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (M + 1) _ (fun i => q5 (q15.run (q25.run i)) + 1) (@Transfer.Prog.models_empty q25.stage) q32 :);
                        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Rung M) _ (fun i => Fin (q5 (q15.run (q25.run i)) + 1))
                        (@Transfer.Prog.models_empty q25.stage) q34 :); have q172 := (fun (q28 : ShelfModel.Sample → ℕ) (q29 : Rep q25.stage n q28) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q28 q35 q29 :);
                        have q37 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ q36 :); have q170 := (fun (q38 : Reidx q25.stage)
                        (q39 : (i : ShelfModel.Sample) → { l : List (Fin (q5 (q15.run (q25.run (q38.run i))) + OfNat.ofNat (nat_lit 1)) × Bool) // List.length l ≤ q28 (q38.run i) }) (q40 : Rep q38.stage p q39) => have q163 := (fun
                        (q41 : NSA.Obj.El I) (q42 : Reidx q38.stage) (q43 : (i : ShelfModel.Sample) → q2 (q15.run (q25.run (q38.run (q42.run i))))) (q44 : Rep q42.stage q41 q43) => have q125 := (Rep.reidx (Rep.reidx (Rep.reidx
                        (Rep.reidx q8 q15) q25) q38) q42 :); have q161 : (∀ (q45 : NSA.Obj.El (fixed ℕ)) (q46 : Reidx q42.stage) (q47 : ShelfModel.Sample → ℕ), Rep q46.stage q45 q47 → Transfer.Tr q46.stage (∀ (x : NSA.Obj.El
                                                               (fixed ℕ)), q45 ≤ x → ifst (target q57 p (ipair q41 q45)) = ifst (target q57 p (ipair q41 x)) ∧ isnd (target q57 p (ipair q41 q45)) ≤ isnd (target q57 p
                                                               (ipair q41 x)) ∧ (q45 = 0 → isnd (target q57 p (ipair q41 q45)) = 0)) fun i => ∀ (y : ℕ), q47 i ≤ y → (target' (fun t ik j d =>
                                                               have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run
                                                               (q42.run (q46.run i)))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run i))) t ik.1, l)) (q39 (q42.run (q46.run i))).val (q43 (q46.run i), q47 i)).1 = (target'
                                                               (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16
                                                               (q25.run (q38.run (q42.run (q46.run i)))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run i))) t ik.1, l)) (q39 (q42.run (q46.run i))).val (q43 (q46.run i), y)).1 ∧ (target'
                                                               (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16
                                                               (q25.run (q38.run (q42.run (q46.run i)))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run i))) t ik.1, l)) (q39 (q42.run (q46.run i))).val (q43
                                                               (q46.run i), q47 i)).2 ≤ (target' (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k
                                                               (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run (q46.run i)))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run i))) t ik.1, l)) (q39 (q42.run
                                                               (q46.run i))).val (q43 (q46.run i), y)).2 ∧ (q47 i = 0 → (target' (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run i))))) * 2 ^ t; have k := ik.2;
                                                               have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run (q46.run i)))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run i))) t ik.1, l))
                                                               (q39 (q42.run (q46.run i))).val (q43 (q46.run i), q47 i)).2 = 0) :) := (fun (q45 : NSA.Obj.El (fixed ℕ)) (q46 : Reidx q42.stage) (q47 : ShelfModel.Sample → ℕ)
                        (q48 : Rep q46.stage q45 q47) => let q58 := (target q57 p (ipair q41 q45) :); have q61 := (@target._proof_1 n q56 (Rung M) q57 p (ipair q41 q45) :); have q128 := (Rep.reidx (@Rep.reidx _ q18 _ b _
                        (@Rep.reidx _ q18 _ b _ (@Rep.reidx _ q18 _ b q16 q17 q25) q38) q42) q46 :); have q134 := (Rep.reidx (Rep.reidx (Rep.reidx q29 q38) q42) q46 :);
                        have q159 : (∀ (q49 : NSA.Obj.El (fixed ℕ)) (q50 : Reidx q46.stage) (q51 : ShelfModel.Sample → ℕ), Rep q50.stage (α := fun (i : ShelfModel.Sample) => ℕ) q49 q51 → Transfer.Tr q50.stage (Transfer.Prog.readProp
                          ((_ : (_ : Unit) × ℕ) × ℕ) (fun (ρ : (_ : (_ : Unit) × ℕ) × ℕ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℕ) => ℕ).snd (β := fun (ρ : Unit) => ℕ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℕ) => ℕ)) (Transfer.Prog.push
                          ((_ : Unit) × ℕ) (fun (ρ : (_ : Unit) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push Unit (fun (ρ : Unit) => ℕ) (fixed ℕ) Transfer.Prog.empty q45) q49) → ifst q58 = ifst (target q57 p
                          (ipair q41 q49)) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℕ) × ℕ) (fun (ρ : (_ : (_ : Unit) × ℕ) × ℕ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℕ) => ℕ).snd (β := fun (ρ : Unit) => ℕ) ≤ ρ.snd (β := fun
                          (ρ : (_ : Unit) × ℕ) => ℕ)) (Transfer.Prog.push ((_ : Unit) × ℕ) (fun (ρ : (_ : Unit) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push Unit (fun (ρ : Unit) => ℕ) (fixed ℕ) Transfer.Prog.empty (isnd q58)) (isnd
                          (target q57 p (ipair q41 q49)))) ∧ (q45 = std (OfNat.ofNat (nat_lit 0)) → isnd q58 = std (OfNat.ofNat (nat_lit 0)))) fun (i : ShelfModel.Sample) => LE.le (α := ℕ) (Sigma.snd (β := fun (ρ : Unit) => ℕ) (Sigma.fst
                          (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q47 (q50.run i))) (q51 i))) : ℕ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℕ) => ℕ)
                          (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q47 (q50.run i))) (q51 i)) : ℕ) → Eq (α := (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
                          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun
                          (x : PUnit.{1}) => Type) PUnit.unit (q2 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))))) ℕ) (target' (fun (t : ℕ) (ik : q2 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) × ℕ) (j : Fin
                          (q5 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) + OfNat.ofNat (nat_lit 1))) (d : Bool) =>
                          have m : ℕ := q7 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) * OfNat.ofNat (nat_lit 2) ^ t; have k : ℕ := ik.2; have l : ℕ := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run
                          (q38.run (q42.run (q46.run (q50.run i))))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run (q50.run i)))) t ik.1, l)) (Subtype.val (p := fun (l : List (Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run
                          (q50.run i)))))) + OfNat.ofNat (nat_lit 1)) × Bool)) => List.length l ≤ q28 (q38.run (q42.run (q46.run (q50.run i))))) (q39 (q42.run (q46.run (q50.run i))))) (q43 (q46.run (q50.run i)), q47 (q50.run i)))).1.1.2)
                          (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))
                          (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))))) ℕ) (target' (fun (t : ℕ)
                          (ik : q2 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) × ℕ) (j : Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) + OfNat.ofNat (nat_lit 1))) (d : Bool) =>
                          have m : ℕ := q7 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) * OfNat.ofNat (nat_lit 2) ^ t; have k : ℕ := ik.2; have l : ℕ := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run
                          (q38.run (q42.run (q46.run (q50.run i))))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run (q50.run i)))) t ik.1, l)) (Subtype.val (p := fun (l : List (Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run
                          (q50.run i)))))) + OfNat.ofNat (nat_lit 1)) × Bool)) => List.length l ≤ q28 (q38.run (q42.run (q46.run (q50.run i))))) (q39 (q42.run (q46.run (q50.run i))))) (q43 (q46.run (q50.run i)), q47 (q50.run i)))).2.1
                          (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))
                          (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))))) ℕ) (target' (fun (t : ℕ)
                          (ik : q2 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) × ℕ) (j : Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) + OfNat.ofNat (nat_lit 1))) (d : Bool) =>
                          have m : ℕ := q7 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) * OfNat.ofNat (nat_lit 2) ^ t; have k : ℕ := ik.2; have l : ℕ := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run
                          (q38.run (q42.run (q46.run (q50.run i))))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run (q50.run i)))) t ik.1, l)) (Subtype.val (p := fun (l : List (Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run
                          (q50.run i)))))) + OfNat.ofNat (nat_lit 1)) × Bool)) => List.length l ≤ q28 (q38.run (q42.run (q46.run (q50.run i))))) (q39 (q42.run (q46.run (q50.run i))))) (q43 (q46.run (q50.run i)), q51 i))).2.1 ∧ LE.le
                          (α := ℕ) (Sigma.snd (β := fun (ρ : Unit) => ℕ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (target' (fun (t : ℕ) (ik : q2
                          (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) × ℕ) (j : Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) + OfNat.ofNat (nat_lit 1))) (d : Bool) =>
                          have m : ℕ := q7 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) * OfNat.ofNat (nat_lit 2) ^ t; have k : ℕ := ik.2; have l : ℕ := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run
                          (q38.run (q42.run (q46.run (q50.run i))))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run (q50.run i)))) t ik.1, l)) (Subtype.val (p := fun (l : List (Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run
                          (q50.run i)))))) + OfNat.ofNat (nat_lit 1)) × Bool)) => List.length l ≤ q28 (q38.run (q42.run (q46.run (q50.run i))))) (q39 (q42.run (q46.run (q50.run i))))) (q43 (q46.run (q50.run i)), q47 (q50.run i))).2)
                          (target' (fun (t : ℕ) (ik : q2 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) × ℕ) (j : Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) + OfNat.ofNat (nat_lit 1))) (d : Bool) =>
                          have m : ℕ := q7 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) * OfNat.ofNat (nat_lit 2) ^ t; have k : ℕ := ik.2; have l : ℕ := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run
                          (q38.run (q42.run (q46.run (q50.run i))))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run (q50.run i)))) t ik.1, l)) (Subtype.val (p := fun (l : List (Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run
                          (q50.run i)))))) + OfNat.ofNat (nat_lit 1)) × Bool)) => List.length l ≤ q28 (q38.run (q42.run (q46.run (q50.run i))))) (q39 (q42.run (q46.run (q50.run i))))) (q43 (q46.run (q50.run i)), q51 i)).2)) : ℕ) (Sigma.snd
                          (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (target' (fun (t : ℕ) (ik : q2 (q15.run (q25.run (q38.run (q42.run (q46.run
                          (q50.run i)))))) × ℕ) (j : Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) + OfNat.ofNat (nat_lit 1))) (d : Bool) =>
                          have m : ℕ := q7 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) * OfNat.ofNat (nat_lit 2) ^ t; have k : ℕ := ik.2; have l : ℕ := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run
                          (q38.run (q42.run (q46.run (q50.run i))))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run (q50.run i)))) t ik.1, l)) (Subtype.val (p := fun (l : List (Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run
                          (q50.run i)))))) + OfNat.ofNat (nat_lit 1)) × Bool)) => List.length l ≤ q28 (q38.run (q42.run (q46.run (q50.run i))))) (q39 (q42.run (q46.run (q50.run i))))) (q43 (q46.run (q50.run i)), q47 (q50.run i))).2)
                          (target' (fun (t : ℕ) (ik : q2 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) × ℕ) (j : Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) + OfNat.ofNat (nat_lit 1))) (d : Bool) =>
                          have m : ℕ := q7 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) * OfNat.ofNat (nat_lit 2) ^ t; have k : ℕ := ik.2; have l : ℕ := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run
                          (q38.run (q42.run (q46.run (q50.run i))))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run (q50.run i)))) t ik.1, l)) (Subtype.val (p := fun (l : List (Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run
                          (q50.run i)))))) + OfNat.ofNat (nat_lit 1)) × Bool)) => List.length l ≤ q28 (q38.run (q42.run (q46.run (q50.run i))))) (q39 (q42.run (q46.run (q50.run i))))) (q43 (q46.run (q50.run i)), q51 i)).2) : ℕ) ∧ (q47
                          (q50.run i) = OfNat.ofNat (nat_lit 0) → (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ρ.snd
                          (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q15.run (q25.run (q38.run (q42.run (q46.run
                          (q50.run i)))))))) ℕ) (target' (fun (t : ℕ) (ik : q2 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) × ℕ) (j : Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) + OfNat.ofNat
                          (nat_lit 1))) (d : Bool) => have m : ℕ := q7 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) * OfNat.ofNat (nat_lit 2) ^ t; have k : ℕ := ik.2; have l : ℕ := max (k - m) (min k (min m j.val));
                          if d = true then (q16 (q25.run (q38.run (q42.run (q46.run (q50.run i))))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run (q50.run i)))) t ik.1, l)) (Subtype.val (p := fun (l : List (Fin (q5 (q15.run (q25.run
                          (q38.run (q42.run (q46.run (q50.run i)))))) + OfNat.ofNat (nat_lit 1)) × Bool)) => List.length l ≤ q28 (q38.run (q42.run (q46.run (q50.run i))))) (q39 (q42.run (q46.run (q50.run i))))) (q43 (q46.run
                          (q50.run i)), q47 (q50.run i)))).2.2 = OfNat.ofNat (nat_lit 0)) :) := (fun (q49 : NSA.Obj.El (fixed ℕ)) (q50 : Reidx q46.stage) (q51 : ShelfModel.Sample → ℕ) (q52 : Rep q50.stage q49 q51) =>
                        have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q45 _ (fun i => q47 (q50.run i)) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q48 q50) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                        (fixed ℕ) _ q49 _ q51 q53 q52 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q54 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q15.run (q25.run (q38.run
                        (q42.run (q46.run (q50.run i))))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q25) q38) q42) q46) q50) :);
                        have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q59 (@Transfer.tr_std q50.stage Type ℕ) :); have q62 := (Rep.reidx (@Rep.reidx _ _ _ M _ (@Rep.reidx _ _ _ M _
                        (@Rep.reidx _ _ _ M _ (Rep.reidx (Rep.reidx q6 q15) q25) q38) q42) q46) q50 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q5 (q15.run (q25.run (q38.run (q42.run (q46.run
                        (q50.run i))))))) (@Transfer.Prog.models_empty q50.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q63 (@Transfer.tr_std q50.stage ℕ 1) :);
                        have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat M 1) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (M + 1) _ (fun i => q5 (q15.run (q25.run (q38.run
                        (q42.run (q46.run (q50.run i)))))) + 1) (@Transfer.Prog.models_empty q50.stage) q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
                        Type) q4 _ q56 _ (fun i => q2 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) × ℕ) (@Transfer.Prog.models_empty q50.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q60) :);
                        have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Rung M) _ (fun i => Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) + 1)) q68 q67 :); have q126 := (Transfer.Prog.models_push _
                        (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q5 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i))))))) q59 q62 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q7 (q15.run
                        (q25.run (q38.run (q42.run (q46.run (q50.run i))))))) q126 (Rep.reidx (Rep.reidx q125 q46) q50) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.2 → ρ.1.1.2) q18 _ b _ (fun i => q16 (q25.run (q38.run
                        (q42.run (q46.run (q50.run i)))))) q127 (Rep.reidx q128 q50) :); have q130 := (Rep.reidx (@Rep.reidx _ q18 _ a _ (@Rep.reidx _ q18 _ a _ (@Rep.reidx _ q18 _ a q26 q27 q38) q42) q46) q50 :);
                        have q131 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.1.2 → ρ.1.1.1.2) q18 _ a _ (fun i => q26 (q38.run (q42.run (q46.run (q50.run i))))) q129 q130 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _
                        (Transfer.doneClose _ _ q124) _ q131 :); have q133 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) (Rule q56 (Rung M)) (Transfer.Prog.push
                        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q56) (Rung M)) q57 (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q25.run (q38.run (q42.run (q46.run
                        (q50.run i)))))) × ℕ⟩, Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) + 1)⟩) ((fun i t ik j d => have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) * 2 ^ t;
                        have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run (q46.run (q50.run i))))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run
                        (q50.run i)))) t ik.1, l) : ((i : ShelfModel.Sample) → ℕ → q2 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) × ℕ → Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) + 1) → Bool → q2
                        (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) × ℕ)) :) q69 q132 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q28 (q38.run (q42.run (q46.run (q50.run i))))) q133
                        (Rep.reidx q134 q50) :); have q136 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) =>
                        { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }) (Tree.Path n (Rung M)) _ p _ (fun i => q39 (q42.run (q46.run (q50.run i)))) q135 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _
                        (@Rep.reidx _ _ _ p q39 q40 q42) q46) q50) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q41 _ (fun i => q43 (q46.run (q50.run i))) q60 (@Rep.reidx _ I _ q41 _
                        (@Rep.reidx _ I _ q41 q43 q44 q46) q50) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℕ) _ q45 _ (fun i => q47 (q50.run i)) q137 (Rep.reidx q48 q50) :);
                        have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I (fixed ℕ) q41 q45) _ q138 :); have q140 := (@Transfer.Prog.models_push q50.stage
                        ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) × { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }) (fun ρ => ρ.1.1.1.1.2) q56 (Transfer.Prog.push
                        ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) (fun ρ => { l // List.length l ≤ ρ.2 }) (Tree.Path n (Rung M)) (Transfer.Prog.push
                        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) (Rule q56
                        (Rung M)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q56) (Rung M)) q57) n) p) (ipair q41 q45) ((fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2
                        (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) × ℕ⟩, Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) + 1)⟩, fun t ik j d =>
                        have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run (q46.run
                        (q50.run i))))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run (q50.run i)))) t ik.1, l)⟩, q28 (q38.run (q42.run (q46.run (q50.run i))))⟩, q39 (q42.run (q46.run
                        (q50.run i)))⟩ : (ShelfModel.Sample → (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) × { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 })) :) (fun i => (q43 (q46.run
                        (q50.run i)), q47 (q50.run i))) q136 q139 :); have q141 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q56 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (fixed ℕ)) q58 (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i))))))⟩, ℕ⟩) (fun i => target'
                        (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run
                        (q46.run (q50.run i))))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run (q50.run i)))) t ik.1, l)) (q39 (q42.run (q46.run (q50.run i)))).val (q43 (q46.run (q50.run i)), q47 (q50.run i)) :) q60
                        (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q140) :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 I (fixed ℕ) q58) _ q141 :); let q143 := (target q57 p (ipair q41 q49) :);
                        have q144 := (@target._proof_1 n q56 (Rung M) q57 p (ipair q41 q49) :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I (fixed ℕ) q41 q49) _
                        (@Transfer.Prog.models_push _ _ _ _ _ q49 _ q51 q137 q52) :); have q146 := (@Transfer.Prog.models_push q50.stage
                        ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) × { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }) (fun ρ => ρ.1.1.1.1.2) q56 (Transfer.Prog.push
                        ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) (fun ρ => { l // List.length l ≤ ρ.2 }) (Tree.Path n (Rung M)) (Transfer.Prog.push
                        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) (Rule q56
                        (Rung M)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q56) (Rung M)) q57) n) p) (ipair q41 q49) ((fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2
                        (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) × ℕ⟩, Fin (q5 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) + 1)⟩, fun t ik j d =>
                        have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run (q46.run
                        (q50.run i))))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run (q50.run i)))) t ik.1, l)⟩, q28 (q38.run (q42.run (q46.run (q50.run i))))⟩, q39 (q42.run (q46.run
                        (q50.run i)))⟩ : (ShelfModel.Sample → (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) × { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 })) :) (fun i => (q43 (q46.run
                        (q50.run i)), q51 i)) q136 q145 :); have q147 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q56 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (fixed ℕ)) q143 (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i))))))⟩, ℕ⟩) (fun i => target'
                        (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run
                        (q46.run (q50.run i))))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run (q50.run i)))) t ik.1, l)) (q39 (q42.run (q46.run (q50.run i)))).val (q43 (q46.run (q50.run i)), q51 i) :) q60
                        (Transfer.Prog.rep_read _ _ _ _ _ q144 _ q146) :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 I (fixed ℕ) q143) _ q147 :); have q149 := (Transfer.tr_eq _ _ (ifst q58) (ifst q143) _ _ q142 q148 :);
                        have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 I (fixed ℕ) q58) _ q141 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (isnd q58) _ (fun i => (target' (fun t ik j d =>
                        have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run (q46.run
                        (q50.run i))))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run (q50.run i)))) t ik.1, l)) (q39 (q42.run (q46.run (q50.run i)))).val (q43 (q46.run (q50.run i)), q47 (q50.run i))).2 :)
                        (@Transfer.Prog.models_empty q50.stage) q150 :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 I (fixed ℕ) q143) _ q147 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                        (isnd q143) _ (fun i => (target' (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run (q50.run i)))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16
                        (q25.run (q38.run (q42.run (q46.run (q50.run i))))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run (q50.run i)))) t ik.1, l)) (q39 (q42.run (q46.run (q50.run i)))).val (q43 (q46.run
                        (q50.run i)), q51 i)).2 :) q151 q152 :); have q154 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q153 :); have q155 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q48 q50) (@Transfer.tr_std q50.stage ℕ 0) :);
                        have q156 := (Transfer.tr_eq _ _ (isnd q58) _ _ _ q150 (@Transfer.tr_std q50.stage ℕ 0) :); have q157 := (Transfer.tr_and _ _ _ _ q154 (Transfer.tr_arrow _ _ _ _ q155 q156) :); (Transfer.tr_arrow _ _ _ _ q55
                        (Transfer.tr_and _ _ _ _ q149 q157) :) :); (Transfer.tr_all _ _ (fun l => q45 ≤ l → ifst q58 = ifst (target q57 p (ipair q41 l)) ∧ isnd q58 ≤ isnd (target q57 p (ipair q41 l)) ∧ (q45 = 0 → isnd q58 = 0)) (fun i l =>
                        q47 i ≤ l → (target' (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run
                        (q42.run (q46.run i)))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run i))) t ik.1, l)) (q39 (q42.run (q46.run i))).val (q43 (q46.run i), q47 i)).1 = (target' (fun t ik j d =>
                        have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run
                        (q46.run i)))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run i))) t ik.1, l)) (q39 (q42.run (q46.run i))).val (q43 (q46.run i), l)).1 ∧ (target' (fun t ik j d =>
                        have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run
                        (q46.run i)))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run i))) t ik.1, l)) (q39 (q42.run (q46.run i))).val (q43 (q46.run i), q47 i)).2 ≤ (target' (fun t ik j d =>
                        have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run
                        (q46.run i)))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run i))) t ik.1, l)) (q39 (q42.run (q46.run i))).val (q43 (q46.run i), l)).2 ∧ (q47 i = 0 → (target' (fun t ik j d =>
                        have m := q7 (q15.run (q25.run (q38.run (q42.run (q46.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run
                        (q46.run i)))) t ik.1, k - l) else (q26 (q38.run (q42.run (q46.run i))) t ik.1, l)) (q39 (q42.run (q46.run i))).val (q43 (q46.run i), q47 i)).2 = 0) :) (@Transfer.tr_std q46.stage Type ℕ) q159 :) :);
                        (Transfer.tr_all _ _ (fun k => ∀ (l : NSA.Obj.El (fixed ℕ)), k ≤ l → ifst (target q57 p (ipair q41 k)) = ifst (target q57 p (ipair q41 l)) ∧ isnd (target q57 p (ipair q41 k)) ≤ isnd (target q57 p
                        (ipair q41 l)) ∧ (k = 0 → isnd (target q57 p (ipair q41 k)) = 0)) (fun i k => ∀ (l : ℕ), k ≤ l → (target' (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run (q42.run i)))) * 2 ^ t; have k := ik.2;
                        have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run i))) t ik.1, k - l) else (q26 (q38.run (q42.run i)) t ik.1, l)) (q39 (q42.run i)).val (q43 i, k)).1 = (target'
                        (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run (q42.run i)))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run i))) t ik.1, k - l) else
                        (q26 (q38.run (q42.run i)) t ik.1, l)) (q39 (q42.run i)).val (q43 i, l)).1 ∧ (target' (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run (q42.run i)))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k
                        (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run i))) t ik.1, k - l) else (q26 (q38.run (q42.run i)) t ik.1, l)) (q39 (q42.run i)).val (q43 i, k)).2 ≤ (target' (fun t ik j d =>
                        have m := q7 (q15.run (q25.run (q38.run (q42.run i)))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run i))) t ik.1, k - l) else (q26 (q38.run
                        (q42.run i)) t ik.1, l)) (q39 (q42.run i)).val (q43 i, l)).2 ∧ (k = 0 → (target' (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run (q42.run i)))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k
                        (min m j.val)); if d = true then (q16 (q25.run (q38.run (q42.run i))) t ik.1, k - l) else (q26 (q38.run (q42.run i)) t ik.1, l)) (q39 (q42.run i)).val (q43 i, k)).2 = 0) :)
                        (@Transfer.tr_std q42.stage Type ℕ) q161 :) :); have q164 := (Transfer.tr_all _ _ (fun i => ∀ (k l : NSA.Obj.El (fixed ℕ)), k ≤ l → ifst (target q57 p (ipair i k)) = ifst (target q57 p (ipair i l)) ∧ isnd
                        (target q57 p (ipair i k)) ≤ isnd (target q57 p (ipair i l)) ∧ (k = 0 → isnd (target q57 p (ipair i k)) = 0)) (fun i i_1 => ∀ (k l : ℕ), k ≤ l → (target' (fun t ik j d =>
                        have m := q7 (q15.run (q25.run (q38.run i))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run i)) t ik.1, k - l) else (q26 (q38.run i) t ik.1, l))
                        (q39 i).val (i_1, k)).1 = (target' (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run i))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run
                        (q38.run i)) t ik.1, k - l) else (q26 (q38.run i) t ik.1, l)) (q39 i).val (i_1, l)).1 ∧ (target' (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run i))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k
                        (min m j.val)); if d = true then (q16 (q25.run (q38.run i)) t ik.1, k - l) else (q26 (q38.run i) t ik.1, l)) (q39 i).val (i_1, k)).2 ≤ (target' (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run i))) * 2 ^ t;
                        have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run i)) t ik.1, k - l) else (q26 (q38.run i) t ik.1, l)) (q39 i).val (i_1, l)).2 ∧ (k = 0 → (target' (fun t ik j d =>
                        have m := q7 (q15.run (q25.run (q38.run i))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run i)) t ik.1, k - l) else (q26 (q38.run i) t ik.1, l))
                        (q39 i).val (i_1, k)).2 = 0) :) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q25) q38) q163 :);
                        have q168 : (∀ (q165 : ShelfModel.Sample) (i : q2 (q15.run (q25.run (q38.run q165)))) (k l : ℕ), k ≤ l → (target' (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run q165))) * 2 ^ t; have k := ik.2;
                          have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run q165)) t ik.1, k - l) else (q26 (q38.run q165) t ik.1, l)) (q39 q165).val (i, k)).1 = (target' (fun t ik j d =>
                          have m := q7 (q15.run (q25.run (q38.run q165))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run q165)) t ik.1, k - l) else (q26
                          (q38.run q165) t ik.1, l)) (q39 q165).val (i, l)).1 ∧ (target' (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run q165))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then
                          (q16 (q25.run (q38.run q165)) t ik.1, k - l) else (q26 (q38.run q165) t ik.1, l)) (q39 q165).val (i, k)).2 ≤ (target' (fun t ik j d => have m := q7 (q15.run (q25.run (q38.run q165))) * 2 ^ t; have k := ik.2;
                          have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run q165)) t ik.1, k - l) else (q26 (q38.run q165) t ik.1, l)) (q39 q165).val (i, l)).2 ∧ (k = 0 → (target' (fun t ik j d =>
                          have m := q7 (q15.run (q25.run (q38.run q165))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q38.run q165)) t ik.1, k - l) else (q26
                          (q38.run q165) t ik.1, l)) (q39 q165).val (i, k)).2 = 0) :) := (fun (q165 : ShelfModel.Sample) => let q166 := (q15.run (q25.run (q38.run q165)) :); (@q0 (q2 q166) (q5 q166) (q7 q166) (q16 (q25.run (q38.run q165)))
                        (q26 (q38.run q165)) (q28 (q38.run q165)) (q39 q165) :) :); (Transfer.doneBase q38.stage _ (Transfer.finish _ _ q164 q168) :) :); (Transfer.discharge _ _ (Tree.Path n (Rung M)) _ _ q37 q170 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℕ) q172 :) :); (Transfer.discharge _ _ q18 _ _ q24 q174 :) :); (Transfer.discharge _ _ q18 _ _ q14 q175 :) :); (Transfer.dischargeFixed _ _ _ _ _
                        (@Transfer.tr_std q1 Type ℕ) q176 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q180 :)
                      exact Transfer.doneClose _ _ q182); clear I target_properties a b s M n p; intro I M s b a n p); intro i k l h
  generalize p.val = q
  induction q generalizing i k l with
  | nil => exact ⟨rfl,h,id⟩
  | cons z q ih =>
    rcases z with ⟨j,d⟩
    cases d <;> simp only [target',Bool.false_eq_true, ↓reduceIte] <;>
      refine (fun e => ⟨e.1,e.2.1,fun k0 => e.2.2 ?_⟩) (ih _ _ _ (by omega)) <;> omega

variable (c : Clock G)

set_option maxHeartbeats 4000000 in
private theorem size [c.Fast] (n : ℕˢ) (w : (n : ℝˢ) ≼ c.t)
    (t : ℕˢ) (h1 : (t : ℝˢ) ≼ (c.t : ℝˢ)^2)
    (h2 : (t : ℝˢ)*n ≼ (c.t : ℝˢ)^2) :
    let M := ((2:ℕˢ)^t) * 2^n
    G.Small (Rung M) ∧ G.Small (Path n (Rung M)) := by
  let M := ((2:ℕˢ)^t) * 2^n
  have e : M = 2^(t+n) := by unfold M; (suffices q0 : ∀ (t n : ℕ), HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) t * HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) n = HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (t + n) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           have q25 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
                                             (Nat.cast 2)) :); have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 t) _
                                             (@Transfer.Prog.models_push q1 _ _ _ _ t _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :);
                                             have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ t) _ (fun i => Nat.cast 2 ^ q2 i) (@Transfer.Prog.models_empty q1) q7 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                             ℕ) (fixed ℕ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                             (@Transfer.tr_std q1 ℕ _)) q5) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ n) _ (fun i => Nat.cast 2 ^ q4 i) q8 q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@instMulHy._proof_1 ℕ instMulNat (2 ^ t) (2 ^ n)) _ q10 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q13 q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@instAddHy._proof_1 ℕ instAddNat t n) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t + n) _ (fun i => q2 i + q4 i) q12 q15 :);
                                             have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (t + n)) _ q16 :); have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 q18) (q4 q18) :);
                                             have q20 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q11 q17) q19 :); (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                           exact Transfer.doneClose _ _ q25); clear n w t h1 h2 M; intro t n); rw [pow_add]
  change G.Small (Rung M) ∧ G.Small (Path n (Rung M))
  have m : G.Mod M := e ▸ c.depth _ (by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q3 : (Hy ℝ) := hnatCast (t + n)
                                         let q4 : (Hy ℝ) := hnatCast (Clock.t c)
                                         let q5 := q4 ^ 2
                                         have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                         let q9 := Tropic.Step.two q7
                                         let q10 : (Hy ℝ) := hnatCast t
                                         let q11 : (Hy ℝ) := hnatCast n
                                         let q12 := q10 + q11
                                         let q15 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                         have q16 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         let q17 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                         have q18 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q19 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
                                         have q20 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q16 q18 q19
                                         let q21 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q17
                                         let q22 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q15
                                         have q23 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q21 q22
                                         let q24 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q22 q21
                                         have q25 := Tropic.X.NF.add q7 q10 q11 q12 q21 q22 q24 rfl (Tropic.X.NF.atom q7 q10) (Tropic.X.NF.atom q7 q11) q23
                                         have q27 := Tropic.Op.aliasEq q7 q3 q12 (Cash.NSARules.nat_add t n)
                                         have q28 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q15
                                         have q29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                         have q30 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q17
                                         have q31 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                         have q32 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q22 q21
                                         have q33 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q29 q31 q32
                                         have q34 := Tropic.X.NF.scale q7 q12 q3 q24 q24 0 1 0 0 rfl q27 q25 q33
                                         have q35 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q37 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q35 q36 q19
                                         let q46 := Tropic.Step.one q7
                                         let q47 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q5) (Tropic.fork q7 1 (fun h => q3) fun h => q46)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q4)
                                           fun h => q11) (Tropic.fork q7 5 (fun h => q12) fun h => q10)) }
                                         have q56 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q15)
                                         have q64 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q47 2 q46 17 rfl rfl)
                                         have q72 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                         have q73 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q72 rfl
                                         have q74 := Tropic.X.NF.scale q7 q46 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7)
                                           (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) 0 2 1 0 rfl (Tropic.Op.castRow q7 2) (Tropic.X.NF.one q7) q73
                                         have q77 := fun (q70 : ¬Tropic.Cmp q7 q9 2 q46) => have q71 := (Tropic.X.D.small _ false _ false q46 _ (Tropic.X.NF.one q7) q70 :); have q75 := (Tropic.X.D.donePos _ _ _ _
                                           (Tropic.X.D.scale _ _ _ _ _ _ _ _ q71 q73) q74 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q75) :)
                                         have q80 := fun (q78 : Tropic.Good q7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q78)
                                         have q81 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q77) q80
                                         have q84 := Tropic.checked q7 q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) 2))) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))))) 17 rfl rfl
                                         have q86 := fun (q1 : ¬Grow 2 q3 q5) => have q40 := (fun (q14 : Tropic.Good q7 false false q12) => have q26 := (Tropic.X.D.good q7 true q3 true q12 q24 q25 (Tropic.Step.of_zero q7 q12 true q14) :);
                                           have q38 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q26 q20) q34 q37 :); have q39 := (Tropic.Step.sign_zero q7 q3 (trop_hnatCast (t + n)) q38 :);
                                           (Tropic.Step.cmp_z q7 q9 q3 q5 q1 q39 :) :); have q45 := (fun (q42 : ¬Tropic.Cmp q7 q9 q3 q12) => have q43 := (Tropic.X.D.small q7 false q3 false q12 q24 q25 q42 :);
                                           (Tropic.Step.cmp_z q7 q9 q3 q5 q1 (Tropic.X.D.donePos _ _ _ _ q43 q34) :) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q47 1 q3 17 rfl rfl) _ _
                                           (Tropic.spot_intro q7 q47 5 q12 17 rfl rfl) (Classical.byContradiction q45) (Tropic.Step.cmp_z q7 q9 q3 q5 q1) (Tropic.Mag.rootMark q7 q9) :); have q53 := (fun (q13 : Tropic.Cmp q7 q9 q12 q10) =>
                                           have q41 := (Tropic.Step.cmp_link q7 q9 q10 q5 h1 (Tropic.Step.cmp_link _ _ _ _ q13 q40) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q47 5 q12 17 rfl rfl) _ _
                                           (Tropic.spot_intro q7 q47 6 q10 17 rfl rfl) q13 q40 (Tropic.Mag.rootMark q7 q9) :); have q50 := (Tropic.Mag.weak q7 q47 q9 q9 q10 (Tropic.Pack.spot (Nat.pow 17 6))
                                           (Tropic.spot_intro q7 q47 6 q10 17 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q7 q47 0 q5 17 rfl rfl) h1 (Tropic.Step.cmp_link _ _ _ _ q13 q40) (Tropic.Mag.rootMark q7 q9) :);
                                           have q51 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q48 _ q49) :); have q52 := (Tropic.Mag.forceOut _ _ _ q9 _ _ (@Tropic.spot_intro q7 _ 0 q5 17 rfl rfl) _ _
                                           (@Tropic.spot_intro q7 _ 1 q3 17 rfl rfl) q1 q41 _ q51 (@Tropic.checked q7 q47 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.X.D.small q7 true q12 true q10 q21
                                           (Tropic.X.NF.atom q7 q10) q53 :); have q61 := (fun (q8 : ¬Tropic.Cmp q7 q9 q12 q11) => have q55 := (Tropic.X.D.small q7 true q12 true q11 q22 (Tropic.X.NF.atom q7 q11) q8 :);
                                           have q57 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q54 q18) (Tropic.X.D.negate _ _ _ _ _ q55 q16) q56 :); have q58 := (Tropic.X.D.good q7 true q3 true q12 q24 q25
                                           (Tropic.X.D.doneNeg _ _ _ _ _ q57 q25 q37) :); have q59 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q58 q20) q34 q37 :); have q60 := (Tropic.Step.sign_zero q7 q3 (trop_hnatCast
                                           (t + n)) q59 :); (Tropic.Step.cmp_z q7 q9 q3 q5 q1 q60 :) :); have q62 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q40 :); have q63 := (Tropic.Step.prod_nz q7 q4 q4 q5
                                           (Tropic.Op.powTwo q7 q4) (Tropic.Step.cmp_link q7 q9 q11 q4 w q62) (Tropic.Step.cmp_link q7 q9 q11 q4 w q62) :); have q65 := (Tropic.Mag.ofUnit _ _ q9 _ (@Tropic.Mag.negUnit q7 q47 _
                                           (@Tropic.Mag.ofMul q7 q47 q4 _ (@Tropic.spot_intro q7 q47 3 q4 17 rfl rfl) q4 _ (@Tropic.spot_intro q7 q47 3 q4 17 rfl rfl) q5 _ (Tropic.spot_intro q7 q47 0 q5 17 rfl rfl)
                                           (Tropic.Op.powTwo q7 q4) q63)) :); have q66 := (Tropic.Mag.weak q7 q47 q9 q9 q11 (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q7 q47 4 q11 17 rfl rfl) q4 (Tropic.Pack.spot (Nat.pow 17 3))
                                           (Tropic.spot_intro q7 q47 3 q4 17 rfl rfl) w q62 (Tropic.Mag.rootMark q7 q9) :); have q67 := (Tropic.Mag.times q7 q47 q9 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 17 4)))) q66 2 :); have q68 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q64) _ (Tropic.Mag.plus _ _ _ _ q65 _ q67) :); have q69 := (Tropic.X.Gap.lower _ _
                                           (Tropic.X.G.gap _ _ _ (XRTrop.hnat n) rfl) q62 :); have q82 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q7 q47 2 q46 17 rfl rfl) _ _ (Tropic.spot_intro q7 q47 4 q11 17 rfl rfl) q69 q81
                                           (Tropic.Mag.rootMark q7 q9) :); have q83 := (Tropic.Mag.plus _ _ _ _ q82 _ (@Tropic.Mag.plus q7 q47 q9 _ q48 _ (@Tropic.Mag.weak q7 q47 q9 q9 q12 _ (Tropic.spot_intro q7 q47 5 q12 17 rfl rfl) q11 _
                                           (Tropic.spot_intro q7 q47 4 q11 17 rfl rfl) (Classical.byContradiction q61) q40 (Tropic.Mag.rootMark q7 q9))) :); have q85 := (Tropic.Mag.forceOut _ _ _ q9 _ _
                                           (Tropic.spot_intro q7 q47 0 q5 17 rfl rfl) _ _ (Tropic.spot_intro q7 q47 1 q3 17 rfl rfl) q1 q63 _ (Tropic.Mag.plus _ _ _ _ q68 _ q83) q84 :); (Tropic.Mag.finish _ _ q85 :)
                                         exact Classical.byContradiction q86))
  constructor
  · apply Scale.small_hFin; (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Hy ℝ) := hnatCast (M + 1)
                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                             let q6 := Tropic.Step.two q5
                             have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q8 := Tropic.Step.one q5
                             have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                             have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
                             let q12 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                             have q13 := Tropic.X.NF.scale q5 q8 2 q12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2)
                               (Tropic.X.NF.one q5) q11
                             have q16 := fun (q3 : ¬Tropic.Cmp q5 q6 2 q8) => have q9 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q5) q3 :); have q14 := (Tropic.X.D.donePos _ _ _ _
                               (Tropic.X.D.scale _ _ _ _ _ _ _ _ q9 q11) q13 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q14) :)
                             have q19 := fun (q17 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q17)
                             have q20 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q19
                             let q21 : (Hy ℝ) := hnatCast c.L
                             let q22 : (Hy ℝ) := hnatCast (Clock.q c)
                             let q23 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q21) q22) (Scale.v G)
                             have q24 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q23)
                             have q25 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q24)
                             let q26 := Tropic.Step.cost q5 (Scale.v G)
                             let q27 : (Hy ℝ) := hnatCast M
                             let q28 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q21) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q21) fun h => q22))
                                                                (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q22) fun h => Scale.v G) (Tropic.fork q5 6 (fun h => q26) (Tropic.fork q5 7 (fun h => q2) fun h => q27))) }
                             have q29 := Tropic.spot_intro q5 q28 2 (Tropic.Step.cost q5 q21) 7 rfl rfl
                             have q30 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q21 q8) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                             have q31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q24)
                             have q32 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q28 1 q21 7 rfl rfl) _ _ q29 (Tropic.Step.cost_lb q5 q21) (Tropic.Step.cmp_z _ _ _ _ q30) q31
                             have q33 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q29 q25) _ q32
                             have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q8 7 rfl rfl))) _ q33
                             have q35 := Tropic.checked q5 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                             have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q5 q28 1 q21 7 rfl rfl) q30 q20 _ q34 q35
                             have q37 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q28 0 q8 7 rfl rfl)
                             have q38 := Tropic.spot_intro q5 q28 4 (Tropic.Step.cost q5 q22) 7 rfl rfl
                             have q39 := Tropic.Mag.marked _ _ _ _ _ q38 (@Tropic.Mag.rightMark q5 q23 _ q22 q24)
                             have q40 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q22 q8) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                             have q41 := Tropic.Mag.weak q5 q28 q23 q6 q22 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q5 q28 3 q22 7 rfl rfl) (Tropic.Step.cost q5 q22) (Tropic.Pack.spot (Nat.pow 7 4)) q38
                               (Tropic.Step.cost_lb q5 q22) (Tropic.Step.cmp_z _ _ _ _ q40) q31
                             have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q37) _ (Tropic.Mag.plus _ _ _ _ q39 _ q41)
                             have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q5 q28 3 q22 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))) q20 _ q42
                               (@Tropic.checked q5 q28 _ 7 rfl rfl)
                             have q44 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q28 6 q26 7 rfl rfl) (@Tropic.Mag.rightMark q5 q23 _ _ (Tropic.Mag.rootMark q5 q23))
                             have q45 := @Iff.mp _ (¬Tropic.Cmp q5 q22 (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                             have q46 := Tropic.Mag.weak q5 q28 q23 q6 (Scale.v G) (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.spot_intro q5 q28 5 (Scale.v G) 7 rfl rfl) q26 (Tropic.Pack.spot (Nat.pow 7 6))
                               (Tropic.spot_intro q5 q28 6 q26 7 rfl rfl) (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q45) q31
                             have q47 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q37) _ (Tropic.Mag.plus _ _ _ _ q44 _ q46)
                             have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q5 q28 5 (Scale.v G) 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                               (@Clock.q_trigger G c))) q20 _ q47 (@Tropic.checked q5 q28 _ 7 rfl rfl)
                             have q49 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q43) q48
                             have q55 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q56 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                             let q57 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q56
                             have q59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q60 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ)
                               (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q56)
                             let q62 := q27 + hnatCast 1
                             have q63 := Tropic.Op.aliasEq q5 q2 q62 (Cash.NSARules.nat_add M 1)
                             have q64 := Tropic.Op.aliasEq q5 (hnatCast 1) q8 Cash.NSARules.nat_one
                             have q65 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                             have q66 := Tropic.X.NF.scale q5 q8 (hnatCast 1) q12 q12 0 1 0 0 rfl q64 (Tropic.X.NF.one q5) q65
                             have q67 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q57 q12
                             let q68 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q12 q57
                             have q69 := Tropic.X.NF.add q5 q27 (hnatCast 1) q62 q57 q12 q68 rfl (Tropic.X.NF.atom q5 q27) q66 q67
                             have q70 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q56
                             have q71 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                             have q72 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q12 q57
                             have q73 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q65 q71 q72
                             have q74 := Tropic.X.NF.scale q5 q62 q2 q68 q68 0 1 0 0 (@Eq.refl Bool true) q63 q69 q73
                             have q75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q76 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q77 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                             have q78 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q75 q76 q77
                             have q86 := fun (q1 : ¬Scale.Mod G q2) => have q53 := (fun (q51 : Tropic.Cmp q5 q6 q2 q8) => have q52 := (Tropic.Mag.joinOut _ _ _ _ q49 (@Tropic.Mag.forceOut q5 q28 q23 _ q8 _
                               (Tropic.spot_intro q5 q28 0 q8 7 rfl rfl) q2 _ (Tropic.spot_intro q5 q28 7 q2 7 rfl rfl) q1 q20 _ (@Tropic.Mag.weak q5 q28 q23 q6 q2 _ (Tropic.spot_intro q5 q28 7 q2 7 rfl rfl) q8 _
                               (Tropic.spot_intro q5 q28 0 q8 7 rfl rfl) q51 (@Tropic.Step.cmp_z q5 _ q2 q8 q1) q31) (@Tropic.checked q5 q28 _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q52 :) :);
                               have q54 := (Tropic.X.D.small _ true _ true q8 _ (Tropic.X.NF.one q5) q53 :); have q80 := (fun (q50 : ¬Tropic.Cmp q5 q6 q2 q27) => have q58 := (Tropic.X.D.small q5 true q2 true q27 q57
                               (Tropic.X.NF.atom q5 q27) q50 :); have q61 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q54 q55) (Tropic.X.D.negate _ _ _ _ _ q58 q59) q60 :); have q79 := (Tropic.Step.sign_zero q5 q2
                               (trop_hnatCast (M + 1)) (Tropic.X.D.doneNeg _ _ _ _ _ q61 q74 q78) :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1 q79 :) :); have q81 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80)
                               (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q28 8 q27 7 rfl rfl) _ _ (Tropic.spot_intro q5 q28 0 q8 7 rfl rfl) m q81
                               (@Tropic.Mag.rightMark q5 q23 _ _ (Tropic.Mag.rootMark q5 q23)) :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q28 7 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q28 8 q27 7 rfl rfl)
                               (Classical.byContradiction q80) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) q31 :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 7 rfl rfl) _ _
                               (Tropic.spot_intro q5 q28 7 q2 7 rfl rfl) q1 q20 _ (Tropic.Mag.plus _ _ _ _ q82 _ q83) (@Tropic.checked q5 q28 _ 7 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q84) :)
                             exact Classical.byContradiction q86)
  apply small
  rw [hcard_hFin]
  have h : ((M+1)*2+1)^n ≤ 2^((t+n+3)*n) := by
    rw [e]; generalize t+n = a
    (suffices q0 : ∀ (a n : ℕ), ((Nat.cast 2 ^ a + 1) * Nat.cast 2 + 1) ^ n ≤ Nat.cast 2 ^ ((a + Nat.cast 3) * n) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q7 : (NSA.Obj.El (fixed ℕ)) := 2 ^ a + 1
        let q8 := q7 * 2
        let q9 := q8 + 1
        have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
        let q25 := (a + 3) * n
        have q44 := fun (q1 : ShelfModel.Stage) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q42 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a q2) => have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 a) _ (@Transfer.Prog.models_push q1 _ _ _ _ a _ q2 (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ a) _ (fun i => Nat.cast 2 ^ q2 i)
          (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q1 ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat (2 ^ a) 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => Nat.cast 2 ^ q2 i + 1) (@Transfer.Prog.models_empty q1) q13 :);
          have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q14 (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℕ instMulNat q7 2) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => (Nat.cast 2 ^ q2 i + 1) * Nat.cast 2) (@Transfer.Prog.models_empty q1) q16 :);
          have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q17 (@Transfer.tr_std q1 ℕ 1) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q8 1) _ q18 :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => (Nat.cast 2 ^ q2 i + 1) * Nat.cast 2 + 1) (@Transfer.Prog.models_empty q1) q19 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 3 _ (fun i => Nat.cast 3) q27 (@Transfer.tr_std q1 ℕ (Nat.cast 3)) :);
          have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat a 3) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (a + 3) _ (fun i => q2 i + Nat.cast 3)
          (@Transfer.Prog.models_empty q1) q29 :); have q40 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q20 q5 :);
          have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow q9 n) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q9 ^ n) _ (fun i =>
          ((Nat.cast 2 ^ q2 i + 1) * Nat.cast 2 + 1) ^ q4 i) (@Transfer.Prog.models_empty q1) q22 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q30 q5 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℕ instMulNat (a + 3) n) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => (q2 i + Nat.cast 3) * q4 i) q26 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q25) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ q25) _ (fun i => Nat.cast 2 ^ ((q2 i + Nat.cast 3) * q4 i)) q23 q34 :);
          have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q35 :); have q38 := (fun (q37 : ShelfModel.Sample) => q0 (q2 q37) (q4 q37) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q36 q38) :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q42 :)
        exact Transfer.doneClose _ _ q44); clear n w h2 M e m a; intro a n)
    rw [pow_mul,pow_add]
    apply Nat.pow_le_pow_left
    have : 0 < 2^a := by positivity
    norm_num; omega
  have := c.depth ((t+n+3)*n) (by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                   let q4 := t + n + 3
                                   let q5 : (Hy ℝ) := hnatCast (q4 * n)
                                   let q6 : (Hy ℝ) := hnatCast (Clock.t c)
                                   let q7 := q6 ^ 2
                                   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                   let q11 : (Hy ℝ) := hnatCast n
                                   let q12 : (Hy ℝ) := hnatCast (t + n)
                                   let q13 : (Hy ℝ) := hnatCast t
                                   let q14 := q13 + q11
                                   have q15 := Tropic.Op.aliasEq q9 q12 q14 (Cash.NSARules.nat_add t n)
                                   let q16 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                   let q17 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q16
                                   let q18 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                   let q19 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q18
                                   have q20 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q17 q19
                                   let q21 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q19 q17
                                   have q22 := Tropic.X.NF.add q9 q13 q11 q14 q17 q19 q21 rfl (Tropic.X.NF.atom q9 q13) (Tropic.X.NF.atom q9 q11) q20
                                   have q23 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q18
                                   have q24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                   have q25 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q16
                                   have q26 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                   have q27 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q19 q17
                                   have q28 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q24 q26 q27
                                   have q29 := Tropic.X.NF.scale q9 q14 q12 q21 q21 0 1 0 0 (@Eq.refl Bool true) q15 q22 q28
                                   have q30 := Tropic.Op.aliasEq q9 (hnatCast 3) 3 (@Cash.NSARules.nat_num _ q3)
                                   have q31 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                   have q32 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q31 rfl
                                   let q33 := Tropic.Step.one q9
                                   let q34 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                   let q35 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨3, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                   have q36 := Tropic.X.NF.scale q9 q33 3 q34 q35 0 3 2 0 rfl (Tropic.Op.castRow q9 3) (Tropic.X.NF.one q9) q32
                                   have q37 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q31 rfl
                                   have q38 := Tropic.X.NF.scale q9 3 (hnatCast 3) q35 q35 0 1 0 0 rfl q30 q36 q37
                                   let q39 := q12 + hnatCast 3
                                   have q40 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q19 q35
                                   let q41 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q35 q19
                                   have q42 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q41 q17
                                   have q43 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q40 q42
                                   let q44 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q41 q17
                                   have q45 := Tropic.X.NF.add q9 q12 (hnatCast 3) q39 q21 q35 q44 (@Eq.refl (Hy ℝ) q39) q29 q38 q43
                                   have q46 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q35 q19
                                   have q47 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q37 q24 q46
                                   have q48 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q9) q41 q17 q34 q41 q17 q44 q47 q26 q42
                                   let q49 : (Hy ℝ) := hnatCast q4
                                   have q50 := Tropic.Op.aliasEq q9 q49 q39 (Cash.NSARules.nat_add (t + n) 3)
                                   have q51 := Tropic.X.NF.scale q9 q39 q49 q44 q44 0 1 0 0 (@Eq.refl Bool true) q50 q45 q48
                                   have q52 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q23 rfl
                                   have q53 := @Cash.Proof.preB _ (Tropic.X.NF.setup q9) q11 _ _ _ 1 1 q31
                                   have q54 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                                   let q55 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨3, 0, 0⟩) q18
                                   let q56 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q11 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                   let q57 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q56
                                   have q58 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q55 q57
                                   have q59 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q52 q54 q58
                                   have q60 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q13 _ _ _ 1 q23
                                   have q61 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                   let q62 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q57 q55
                                   let q63 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 1 q18
                                   let q64 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q63
                                   have q65 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q62 q64
                                   have q66 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q59 q61 q65
                                   let q67 := q49 * q11
                                   let q68 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q62 q64
                                   have q69 := Tropic.X.NF.mul q9 q49 q11 q67 q44 q19 q68 rfl q51 (Tropic.X.NF.atom q9 q11) q66
                                   have q70 := Tropic.Step.prod_sign q9 q49 q11 q67 rfl false false (trop_hnatCast q4) (Cash.NSARules.nat_nonneg n)
                                   have q71 := Tropic.Op.aliasEq q9 q5 q67 (Cash.NSARules.nat_mul q4 n)
                                   have q72 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q56
                                   have q73 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                   have q74 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q23 rfl
                                   have q75 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q57 q55
                                   have q76 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q73 q74 q75
                                   have q77 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q63
                                   have q78 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 (@Eq.refl Bool true)
                                   have q79 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q9) q62 q64 q34 q62 q64 q68 q76 q78 q65
                                   have q80 := Tropic.X.NF.scale q9 q67 q5 q68 q68 0 1 0 0 rfl q71 q69 q79
                                   have q81 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.good q9 true q5 false q67 q68 q69 q70) q80
                                   have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q84 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q18 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                   have q85 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
                                   have q86 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q83 q84 q85
                                   have q87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   let q88 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q56) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 3, 0⟩) q18)
                                   let q89 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q63
                                   have q90 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q9) q62 q64 q88 q89 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ)
                                     (Tropic.X.NF.setup q9)) q86 q87 q85
                                   have q92 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q18 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                   have q94 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q92 q93 q85
                                   have q95 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q96 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q9) q88 q89 q62 q64 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ)
                                     (Tropic.X.NF.setup q9)) q94 q95 q85
                                   let q98 := Tropic.Step.two q9
                                   let q107 : (Tropic.Basis q9) := { base := 21, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q7) fun h => q5) (Tropic.fork q9 2 (fun h => q49) (Tropic.fork q9 3 (fun h => q11)
                                                                       fun h => q67))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => q6) fun h => q39) (Tropic.fork q9 7 (fun h => q33) (Tropic.fork q9 8 (fun h => q13) fun h => q13 * q11))) }
                                   have q127 := Tropic.X.D.good q9 true q39 false q49 q44 q51 (trop_hnatCast q4)
                                   have q132 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q31 rfl
                                   have q133 := Tropic.X.NF.scale q9 q33 2 q34 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) 0 2 1 0 rfl (Tropic.Op.castRow q9 2)
                                     (Tropic.X.NF.one q9) q132
                                   have q136 := fun (q130 : ¬Tropic.Cmp q9 q98 2 q33) => have q131 := (Tropic.X.D.small _ false _ false q33 _ (Tropic.X.NF.one q9) q130 :); have q134 := (Tropic.X.D.donePos _ _ _ _
                                     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q131 q132) q133 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q9 2) (Tropic.Step.of_zero _ _ true q134) :)
                                   have q139 := fun (q137 : Tropic.Good q9 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q9 2) (Tropic.Step.of_zero _ _ true q137)
                                   have q140 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q136) q139
                                   have q146 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) q31 rfl
                                   have q148 := Tropic.spot_intro q9 q107 9 (q13 * q11) 21 rfl rfl
                                   have q159 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q161 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   let q162 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q18
                                   have q163 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q16) q162
                                   have q165 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 3, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) q162
                                   have q166 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 3, 0⟩) (@Cash.Proof.eps (Hy ℝ)
                                     (Tropic.X.NF.setup q9))) q162) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q16)
                                   have q167 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q165 q166
                                   have q169 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                   have q170 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q171 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q169 q170 q85
                                   have q172 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q173 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q171 q172 q85
                                   have q179 := Tropic.checked q9 q107 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))) (Tropic.Pack.times (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))))) 21 rfl rfl
                                   have q181 := fun (q1 : ¬Grow 2 q5 q7) => have q100 := (fun (q10 : Tropic.Good q9 false false q11) => have q82 := (Tropic.Step.prod_sign q9 q49 q11 q67 rfl false true (trop_hnatCast q4)
                                     (Tropic.Step.of_zero q9 q11 true q10) :); have q91 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q9 true q5 true q67 q68 q69 q82) q90 :); have q97 := (Tropic.X.D.doneNeg q9 true q5 (@Cash.Proof.node
                                     (Hy ℝ) (Tropic.X.NF.setup q9) q88 q89) q68 q91 q80 q96 :); (Tropic.Step.cmp_z q9 q98 q5 q7 q1 (Tropic.Step.sign_zero _ _ q81 q97) :) :); have q101 := (Tropic.Step.prod_nz q9 q6 q6 q7
                                     (Tropic.Op.powTwo q9 q6) (Tropic.Step.cmp_link q9 q98 q11 q6 w q100) (Tropic.Step.cmp_link q9 q98 q11 q6 w q100) :); have q106 := (fun (q102 : Tropic.Good q9 false false q49) =>
                                     have q103 := (Tropic.Step.prod_sign q9 q49 q11 q67 rfl true false (Tropic.Step.of_zero q9 q49 true q102) (Cash.NSARules.nat_nonneg n) :); have q104 := (Tropic.X.D.negate _ _ _ _ _
                                     (Tropic.X.D.good q9 true q5 true q67 q68 q69 q103) q90 :); have q105 := (Tropic.Step.sign_zero _ _ q81 (Tropic.X.D.doneNeg _ _ _ _ _ q104 q80 q96) :); (Tropic.Step.cmp_z q9 q98 q5 q7 q1 q105 :) :);
                                     have q108 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q107 2 q49 21 rfl rfl) _ _ (Tropic.spot_intro q9 q107 3 q11 21 rfl rfl) _ _ (Tropic.spot_intro q9 q107 4 q67 21 rfl rfl) (@Eq.refl (Hy ℝ) q67)
                                     (Tropic.Step.prod_nz q9 q49 q11 q67 rfl q106 q100) :); have q109 := (Tropic.Mag.ofMul q9 q107 q6 (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro q9 q107 5 q6 21 rfl rfl) q6 (Tropic.Pack.spot
                                     (Nat.pow 21 5)) (Tropic.spot_intro q9 q107 5 q6 21 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q9 q107 0 q7 21 rfl rfl) (Tropic.Op.powTwo q9 q6) q101 :);
                                     have q110 := (Tropic.Mag.negUnit q9 q107 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 21 0)))) q109 :); have q111 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q98 _ q110) _ (@Tropic.Mag.times q9 q107 q98 _ (@Tropic.Mag.weak q9 q107 q98 q98 q11 _
                                     (Tropic.spot_intro q9 q107 3 q11 21 rfl rfl) q6 _ (Tropic.spot_intro q9 q107 5 q6 21 rfl rfl) w q100 (@Tropic.Mag.rootMark q9 q98)) 2) :); have q112 := (Tropic.Mag.plus _ _ _ _
                                     (Tropic.Mag.ofUnit _ _ q98 _ q108) _ q111 :); have q119 := (fun (q113 : ¬Tropic.Cmp q9 q98 q49 q39) => have q114 := (Tropic.X.D.small q9 false q49 false q39 q44 q45 q113 :);
                                     have q115 := (Tropic.Step.of_zero q9 q49 true (Tropic.X.D.donePos _ _ _ _ q114 q51) :); have q116 := (Tropic.Step.prod_sign q9 q49 q11 q67 rfl true false q115 (Cash.NSARules.nat_nonneg n) :);
                                     have q117 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q9 true q5 true q67 q68 q69 q116) q90 :); have q118 := (Tropic.Step.sign_zero _ _ q81 (Tropic.X.D.doneNeg _ _ _ _ _ q117 q80 q96) :);
                                     (Tropic.Step.cmp_z q9 q98 q5 q7 q1 q118 :) :); have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q107 2 q49 21 rfl rfl) _ _ (Tropic.spot_intro q9 q107 6 q39 21 rfl rfl)
                                     (Classical.byContradiction q119) q106 (Tropic.Mag.rootMark q9 q98) :); have q124 := (fun (q121 : ¬Tropic.Cmp q9 q98 q5 q67) => have q122 := (Tropic.X.D.small q9 false q5 false q67 q68 q69 q121 :);
                                     (Tropic.Step.cmp_z q9 q98 q5 q7 q1 (Tropic.X.D.donePos _ _ _ _ q122 q80) :) :); have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q107 1 q5 21 rfl rfl) _ _
                                     (Tropic.spot_intro q9 q107 4 q67 21 rfl rfl) (Classical.byContradiction q124) (Tropic.Step.cmp_z q9 q98 q5 q7 q1) (Tropic.Mag.rootMark q9 q98) :); have q129 := (Tropic.X.Gap.lower _ _
                                     (Tropic.X.G.gap _ _ _ (XRTrop.hnat n) rfl) q100 :); have q141 := (Tropic.Mag.weak _ _ _ q98 _ _ (Tropic.spot_intro q9 q107 7 q33 21 rfl rfl) _ _ (Tropic.spot_intro q9 q107 3 q11 21 rfl rfl) q129 q140
                                     (Tropic.Mag.rootMark q9 q98) :); have q144 := (fun (q128 : Tropic.Cmp q9 q98 q39 q33) => have q142 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q141 _ q120) _
                                     (@Tropic.Mag.plus q9 q107 q98 _ q125 _ (@Tropic.Mag.weak q9 q107 q98 q98 q39 _ (Tropic.spot_intro q9 q107 6 q39 21 rfl rfl) q33 _ (Tropic.spot_intro q9 q107 7 q33 21 rfl rfl) q128
                                     (@Tropic.Step.cmp_link q9 q98 q49 q39 (Classical.byContradiction q119) q106) (Tropic.Mag.rootMark q9 q98))) :); have q143 := (Tropic.Mag.forceOut _ _ _ q98 _ _
                                     (Tropic.spot_intro q9 q107 0 q7 21 rfl rfl) _ _ (Tropic.spot_intro q9 q107 1 q5 21 rfl rfl) q1 q101 _ (Tropic.Mag.plus _ _ _ _ q112 _ q142) (@Tropic.checked q9 q107 _ 21 rfl (@Eq.refl Bool true)) :);
                                     (Tropic.Mag.finish _ _ q143 :) :); have q145 := (Tropic.X.D.small _ true _ true q33 _ (Tropic.X.NF.one q9) q144 :); have q149 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q106 :);
                                     have q157 := (fun (q147 : Tropic.Cmp q9 q98 q39 q13) => have q150 := (Tropic.Step.prod_nz q9 q13 q11 (q13 * q11) rfl (Tropic.Step.cmp_link _ _ _ _ q147 q149) q100 :);
                                     have q151 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q107 8 q13 21 rfl rfl) _ _ (Tropic.spot_intro q9 q107 3 q11 21 rfl rfl) _ _ q148 rfl q150 :); have q152 := (Tropic.Mag.ofUnit _ _ q98 _
                                     (Tropic.Mag.negUnit _ _ _ q151) :); have q153 := (Tropic.Mag.weak _ _ _ q98 _ _ q148 _ _ (Tropic.spot_intro q9 q107 0 q7 21 rfl rfl) h2 q150 (Tropic.Mag.rootMark q9 q98) :);
                                     have q154 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q98 _ q108) _ (Tropic.Mag.plus _ _ _ _ q152 _ q153) :); have q155 := (Tropic.Mag.plus _ _ _ _ q154 _ (@Tropic.Mag.plus q9 q107 q98 _ q120 _
                                     (@Tropic.Mag.plus q9 q107 q98 _ q125 _ (@Tropic.Mag.weak q9 q107 q98 q98 q39 _ (Tropic.spot_intro q9 q107 6 q39 21 rfl rfl) q13 _ (Tropic.spot_intro q9 q107 8 q13 21 rfl rfl) q147 q149
                                     (Tropic.Mag.rootMark q9 q98)))) :); have q156 := (Tropic.Mag.forceOut _ _ _ q98 _ _ (Tropic.spot_intro q9 q107 0 q7 21 rfl rfl) _ _ (Tropic.spot_intro q9 q107 1 q5 21 rfl rfl) q1 q101 _ q155
                                     (@Tropic.checked q9 q107 _ 21 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q156 :) :); have q158 := (Tropic.X.D.small q9 true q39 true q13 q17 (Tropic.X.NF.atom q9 q13) q157 :); have q176 := (fun
                                     (q126 : ¬Tropic.Cmp q9 q98 q39 q11) => have q160 := (Tropic.X.D.small q9 true q39 true q11 q19 (Tropic.X.NF.atom q9 q11) q126 :); have q164 := (Tropic.X.D.plus _ _ _ _ _ _
                                     (Tropic.X.D.negate _ _ _ _ _ q158 q159) (Tropic.X.D.negate _ _ _ _ _ q160 q161) q163 :); have q168 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q145 q146) q164 q167 :);
                                     have q174 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q127 q45) (Tropic.X.D.doneNeg _ _ _ _ _ q168 q45 q173) :); (Tropic.Step.cmp_link _ _ _ _
                                     (Classical.byContradiction q119) q106 q174 :) :); have q177 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q107 6 q39 21 rfl rfl) _ _ (Tropic.spot_intro q9 q107 3 q11 21 rfl rfl)
                                     (Classical.byContradiction q176) q149 (Tropic.Mag.rootMark q9 q98) :); have q178 := (Tropic.Mag.plus _ _ _ _ q120 _ (Tropic.Mag.plus _ _ _ _ q125 _ q177) :);
                                     have q180 := (Tropic.Mag.forceOut _ _ _ q98 _ _ (Tropic.spot_intro q9 q107 0 q7 21 rfl rfl) _ _ (Tropic.spot_intro q9 q107 1 q5 21 rfl rfl) q1 q101 _ (Tropic.Mag.plus _ _ _ _ q112 _ q178) q179 :);
                                     (Tropic.Mag.finish _ _ q180 :)
                                   exact Classical.byContradiction q181))
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast (((M + 1) * 2 + 1) ^ n)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
   have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q12 : (Hy ℝ) := hnatCast (2 ^ ((t + n + 3) * n))
   let q13 := Tropic.Op.sub q6 q3 q12
   let q14 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q12) fun h => q13) }
   have q15 := @Iff.mp _ (Tropic.Good q6 true true q13) (Tropic.Op.leSub q6 q3 q12) (@Iff.mpr _ _ (@hnatCast_le ℝ _ _ Real.instIsStrictOrderedRing _ _) h)
   have q16 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q14 3 q13 7 rfl rfl) q15
   have q28 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q30 := fun (q1 : ¬Scale.Mod G q3) => have q22 := (fun (q20 : Tropic.Good q6 true true q3) => have q21 := (Tropic.Step.sign_zero q6 q3 (@trop_hnatCast _) q20 :); (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1 q21 :) :); have q24 := (fun
     (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 q12) => have q17 := (Tropic.Lin.ofSmall q6 q14 true q3 true q12 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q6 q14 2 q12 7 rfl rfl) q10 :); have q18 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q16 :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ _ _
     (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) q12 _ (@Tropic.spot_intro q6 _ 2 q12 7 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (@Tropic.Op.subRow q6 q3 q12))) _ q18 :); (Tropic.Lin.finish q6 q14 true q3 true (Tropic.Pack.spot
     (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q19 0 (@Tropic.checked q6 q14 _ 7 rfl rfl) q22 :) :); have q25 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q24) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 2 q12 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q7 7 rfl rfl) this q25
     (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q12 7 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z q6
     (Scale.v G) q3 q7 q1) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q3 7 rfl rfl) q1 q9 _
     (Tropic.Mag.plus _ _ _ _ q26 _ q27) q28 :); (Tropic.Mag.finish _ _ q29 :)
   exact Classical.byContradiction q30)

set_option maxHeartbeats 4000000 in
/-- Execute midpoint programs via lattice unrolling of `Marks.Shows.merge`
and `Tree.game`. Use finer initial discretization (for later width estimates)
at depth `c.L` than at general depth. Slot monotonicity (propagated to
leaves via `target_properties`) yields marks monotonicity directly,
without induction in HX. -/
theorem run [c.Fast] (n : ℕˢ) (w : (n : ℝˢ) ≼ c.t)
    (a b : Link I) (X : I → V.Flag) (lX : Legal X) (bX : ∀ i, (X i).Within 0 1)
    (vol : V.dim ≼ₐ[c.d] 1) :
    ∃ Y, Trace c n (fun t i => a t i) (fun t i => b t i) X Y := by
  obtain ⟨s,light,kind⟩ :
      ∃ s, (G.Small (Rung (s * 2^n)) ∧ G.Small (Path n (Rung (s * 2^n)))) ∧
        (s = c.M ∨ s = c.S ∧ n ≠ c.L) := by
    by_cases h : n = c.L
    · subst n
      exact ⟨c.M,size c _ w (c.L*c.g^2) (by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q3 := c.g ^ 2
                                             let q4 : (Hy ℝ) := hnatCast (c.L * q3)
                                             let q5 : (Hy ℝ) := hnatCast (Clock.t c)
                                             let q6 := q5 ^ 2
                                             have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                             let q9 := Tropic.Step.two q8
                                             let q10 : (Hy ℝ) := hnatCast c.L
                                             let q11 := Tropic.Step.one q8
                                             have q12 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q11) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                             have q13 := Tropic.Step.cmp_link q8 q9 q10 q5 w (Tropic.Step.cmp_z _ _ _ _ q12)
                                             have q14 := Tropic.Step.prod_nz q8 q5 q5 q6 (Tropic.Op.powTwo q8 q5) q13 q13
                                             let q15 : (Hy ℝ) := hnatCast c.g
                                             have q16 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q15 q11) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
                                             let q17 := q15 ^ 2
                                             have q18 := Tropic.Step.prod_nz q8 q15 q15 q17 (Tropic.Op.powTwo q8 q15) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Step.cmp_z _ _ _ _ q16)
                                             let q19 : (Hy ℝ) := hnatCast q3
                                             let q20 := q10 * q19
                                             let q21 := q10 * q15
                                             let q22 : (Tropic.Basis q8) := { base := 29, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q6) fun h => q4) (Tropic.fork q8 2 (fun h => q11) (Tropic.fork q8 3 (fun h =>
                                                                                q15) fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q10) fun h => q19) (Tropic.fork q8 7 (fun h => q20) (Tropic.fork q8 8 (fun h => q5) fun h =>
                                               q21))) }
                                             have q23 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q22 3 q15 29 rfl rfl) _ _ (Tropic.spot_intro q8 q22 3 q15 29 rfl rfl) _ _ (Tropic.spot_intro q8 q22 4 q17 29 rfl rfl)
                                               (Tropic.Op.powTwo q8 q15) q18
                                             have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q9 _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 2 q11 29 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q9 _ q23)
                                             have q26 := Tropic.Op.aliasEq q8 q19 q17 (Cash.NSARules.nat_pow c.g 2)
                                             have q27 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                             have q28 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q15 _ _ _ 1 1 q27
                                             have q29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                             have q30 := Tropic.X.NF.mul _ q15 q15 q17 _ _ _ (Tropic.Op.powTwo q8 q15) (Tropic.X.NF.atom q8 q15) (Tropic.X.NF.atom q8 q15) q29
                                             let q31 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                             have q32 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q31
                                             have q33 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                                             let q34 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q31
                                             have q35 := Tropic.X.NF.scale q8 q17 q19 q34 q34 0 1 0 0 rfl q26 q30 q33
                                             have q38 := fun (q25 : ¬Tropic.Cmp q8 q9 q17 q19) => have q36 := (Tropic.X.D.small q8 false q17 false q19 q34 q35 q25 :);
                                               (Tropic.Step.prod_nz q8 q15 q15 q17 (Tropic.Op.powTwo q8 q15) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.X.D.donePos _ _ _ _ q36 q30) :)
                                             have q39 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q18
                                             have q40 := Tropic.Step.prod_nz q8 q10 q19 q20 rfl (Tropic.Step.cmp_z _ _ _ _ q12) q39
                                             have q41 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q22 5 q10 29 rfl rfl) _ _ (Tropic.spot_intro q8 q22 6 q19 29 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 q20 29 rfl rfl) (@Eq.refl
                                               (Hy ℝ) q20) q40
                                             have q42 := Tropic.Mag.ofMul q8 q22 q5 (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro q8 q22 8 q5 29 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 29 8))
                                               (Tropic.spot_intro q8 q22 8 q5 29 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q8 q22 0 q6 29 rfl rfl) (Tropic.Op.powTwo q8 q5) q14
                                             have q43 := Tropic.Mag.negUnit q8 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 29 0)))) q42
                                             have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q41) _ (Tropic.Mag.ofUnit _ _ q9 _ q43)
                                             have q47 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q27 rfl
                                             have q48 := Tropic.X.NF.scale q8 q11 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8)
                                               (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) 0 2 1 0 rfl (Tropic.Op.castRow q8 2) (Tropic.X.NF.one q8) q47
                                             have q51 := fun (q45 : ¬Tropic.Cmp q8 q9 2 q11) => have q46 := (Tropic.X.D.small _ false _ false q11 _ (Tropic.X.NF.one q8) q45 :); have q49 := (Tropic.X.D.donePos _ _ _ _
                                               (Tropic.X.D.scale _ _ _ _ _ _ _ _ q46 q47) q48 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2) (Tropic.Step.of_zero _ _ true q49) :)
                                             have q54 := fun (q52 : Tropic.Good q8 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2) (Tropic.Step.of_zero _ _ true q52)
                                             have q55 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q54
                                             have q56 := Tropic.Mag.strong _ _ q9 _ _ _ (Tropic.spot_intro q8 q22 2 q11 29 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 q10 29 rfl rfl) q12 q55
                                             have q57 := Tropic.Mag.ofUnit _ _ q9 _ (@Tropic.Mag.negUnit q8 q22 _ (@Tropic.Mag.ofMul q8 q22 q10 _ (Tropic.spot_intro q8 q22 5 q10 29 rfl rfl) q15 _
                                               (Tropic.spot_intro q8 q22 3 q15 29 rfl rfl) q21 _ (@Tropic.spot_intro q8 q22 9 q21 29 rfl rfl) rfl (@Tropic.Step.prod_nz q8 q10 q15 q21 rfl (Tropic.Step.cmp_z _ _ _ _ q12)
                                               (Tropic.Step.cmp_z _ _ _ _ q16))))
                                             have q58 := Tropic.Mag.plus _ _ _ _ q56 _ (Tropic.Mag.times _ _ _ _ q57 2)
                                             have q62 := fun (q59 : ¬Tropic.Cmp q8 q9 q19 q17) => have q60 := (Tropic.X.D.small q8 false q19 false q17 q34 q30 q59 :);
                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q18 (Tropic.X.D.donePos _ _ _ _ q60 q35) :)
                                             have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 6 q19 29 rfl rfl) _ _ (Tropic.spot_intro q8 q22 4 q17 29 rfl rfl) (Classical.byContradiction q62) q39 (Tropic.Mag.rootMark q8 q9)
                                             have q65 := Tropic.Step.prod_sign q8 q10 q19 q20 rfl false false (Cash.NSARules.nat_nonneg c.L) (trop_hnatCast q3)
                                             have q66 := Tropic.Op.aliasEq q8 q4 q20 (Cash.NSARules.nat_mul c.L q3)
                                             have q67 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q10 _ _ _ 1 q32
                                             have q68 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
                                             let q69 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q10 1 q31
                                             let q70 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q69
                                             have q71 := Tropic.X.NF.mul q8 q10 q19 q20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q10 1 (@Cash.Proof.eps (Hy ℝ)
                                               (Tropic.X.NF.setup q8)))) q34 q70 (@Eq.refl (Hy ℝ) q20) (Tropic.X.NF.atom q8 q10) q35 q68
                                             have q72 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q69
                                             have q73 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 (@Eq.refl Bool true)
                                             have q74 := Tropic.X.NF.scale q8 q20 q4 q70 q70 0 1 0 0 (@Eq.refl Bool true) q66 q71 q73
                                             have q77 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q82 := fun (q64 : ¬Tropic.Cmp q8 q9 q4 q20) => have q75 := (Tropic.X.D.small q8 false q4 false q20 q70 q71 q64 :); have q76 := (Tropic.Step.of_zero q8 q4 true
                                               (Tropic.X.D.donePos _ _ _ _ q75 q74) :); have q78 := (Tropic.X.D.negate q8 true q20 q70 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q69)
                                               (Tropic.X.D.good q8 true q20 true q4 q70 q74 q76) q77 :); have q80 := (Tropic.X.D.doneNeg q8 true q20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q69) q70 q78 q71 q79 :);
                                               (Tropic.Step.prod_nz q8 q10 q19 q20 rfl (Tropic.Step.cmp_z _ _ _ _ q12) q39 (Tropic.Step.sign_zero _ _ q65 q80) :)
                                             have q86 := fun (q83 : Tropic.Good q8 false false q4) => have q84 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.negate q8 _ q20 q70 _ (@Tropic.X.D.good q8 _ q20 _ q4 q70 q74
                                               (@Tropic.Step.of_zero q8 q4 _ q83)) q77) q71 q79 :); (Tropic.Step.prod_nz q8 q10 q19 q20 rfl (Tropic.Step.cmp_z _ _ _ _ q12) q39 (Tropic.Step.sign_zero _ _ q65 q84) :)
                                             have q87 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q4 29 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 q20 29 rfl rfl) (Classical.byContradiction q82) q86 (Tropic.Mag.rootMark q8 q9)
                                             have q89 := Tropic.Step.prod_nz q8 q10 q15 q21 rfl (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Step.cmp_z _ _ _ _ q16)
                                             let q90 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                             have q91 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q90
                                             have q92 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q10 _ _ _ 1 q91
                                             have q93 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
                                             let q94 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q90
                                             let q95 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q10 1 q90
                                             have q96 := Tropic.X.NF.mul q8 q10 q15 q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q10 1 (@Cash.Proof.eps (Hy ℝ)
                                               (Tropic.X.NF.setup q8)))) q94 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q95) (@Eq.refl (Hy ℝ) q21) (Tropic.X.NF.atom q8 q10) (Tropic.X.NF.atom q8 q15) q93
                                             have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             let q98 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                             have q99 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q98)
                                             have q100 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q97 q99
                                             have q101 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q5 q21) (Tropic.X.NF.atom q8 q5) q96 q100
                                             have q102 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q5 q21) (@Clock.t_trigger G c))
                                             have q103 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q106 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q95)
                                             have q107 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q105 q106
                                             let q109 := Tropic.Op.mul q8 q10 q21
                                             have q111 := Tropic.Step.prod_sign q8 q10 q15 q21 rfl false false (Cash.NSARules.nat_nonneg c.L) (Cash.NSARules.nat_nonneg c.g)
                                             have q112 := Tropic.Step.prod_sign q8 q10 q21 q109 (@Eq.refl (Hy ℝ) q109) false false (Cash.NSARules.nat_nonneg c.L) q111
                                             have q114 := fun (q88 : ¬Tropic.Cmp q8 q9 q21 q5) => have q104 := (Tropic.X.D.small q8 true q21 true q5 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q98)
                                               (Tropic.X.NF.atom q8 q5) q88 :); have q108 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q104 q103) (Tropic.X.D.good _ _ q21 _ _ _ q101 q102) q107 :);
                                               have q110 := (Tropic.Step.prod_sign q8 q10 q21 q109 (@Eq.refl (Hy ℝ) q109) false true (Cash.NSARules.nat_nonneg c.L) (Tropic.X.D.doneNeg _ _ _ _ _ q108 q96 q97) :);
                                               (Tropic.Step.prod_nz _ q10 q21 _ (@Eq.refl (Hy ℝ) q109) (Tropic.Step.cmp_z _ _ _ _ q12) q89 (Tropic.Step.sign_zero _ _ q112 q110) :)
                                             have q115 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 9 q21 29 rfl rfl) _ _ (Tropic.spot_intro q8 q22 8 q5 29 rfl rfl) (Classical.byContradiction q114) q89
                                               (Tropic.Mag.rootMark q8 q9)
                                             have q116 := Tropic.Mag.plus _ _ _ _ q87 _ (Tropic.Mag.times _ _ _ _ q115 2)
                                             have q117 := Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q63 _ q116)
                                             have q118 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q24 _ q44) _ q117
                                             have q119 := Tropic.checked q8 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 29 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 29 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.times
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) 2))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 29 9)))) 2)))))) 29 rfl rfl
                                             have q121 := fun (q1 : ¬Grow 2 q4 q6) => have q120 := (Tropic.Mag.forceOut _ _ _ q9 _ _ (Tropic.spot_intro q8 q22 0 q6 29 rfl rfl) _ _
                                               (Tropic.spot_intro q8 q22 1 q4 29 rfl rfl) q1 q14 _ q118 q119 :); (Tropic.Mag.finish _ _ q120 :)
                                             exact Classical.byContradiction q121)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                         let q3 := c.g ^ 2
                                                                                         let q4 : (Hy ℝ) := hnatCast (c.L * q3)
                                                                                         let q5 : (Hy ℝ) := hnatCast c.L
                                                                                         let q6 := q4 * q5
                                                                                         let q7 : (Hy ℝ) := hnatCast (Clock.t c)
                                                                                         let q8 := q7 ^ 2
                                                                                         have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                         let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                                                         let q11 := Tropic.Step.two q10
                                                                                         let q12 := Tropic.Step.one q10
                                                                                         have q13 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q5 q12) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                                                                         let q14 : (Hy ℝ) := hnatCast c.g
                                                                                         have q15 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q14 q12) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
                                                                                         let q16 := q5 * q14
                                                                                         have q17 := Tropic.Step.prod_nz q10 q5 q14 q16 rfl (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                                                         have q19 := Tropic.Step.cmp_link q10 q11 q5 q7 w (Tropic.Step.cmp_z _ _ _ _ q13)
                                                                                         have q20 := Tropic.Step.prod_nz q10 q7 q7 q8 (Tropic.Op.powTwo q10 q7) q19 q19
                                                                                         let q21 := q14 ^ 2
                                                                                         have q22 := Tropic.Step.prod_nz q10 q14 q14 q21 (Tropic.Op.powTwo q10 q14) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                                                         let q23 : (Hy ℝ) := hnatCast q3
                                                                                         let q24 := q5 * q23
                                                                                         let q25 : (Tropic.Basis q10) := { base := 29, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q8) fun h => q6)
                                                                                                                             (Tropic.fork q10 2 (fun h => q14) (Tropic.fork q10 3 (fun h => q21) fun h => q5))) (Tropic.fork q10 6
                                                                                           (Tropic.fork q10 5 (fun h => q23) fun h => q24) (Tropic.fork q10 7 (fun h => q4) (Tropic.fork q10 8 (fun h => q7) fun h => q16))) }
                                                                                         have q26 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q25 2 q14 29 rfl rfl) _ _ (Tropic.spot_intro q10 q25 2 q14 29 rfl rfl) _ _
                                                                                           (Tropic.spot_intro q10 q25 3 q21 29 rfl rfl) (Tropic.Op.powTwo q10 q14) q22
                                                                                         have q28 := Tropic.Op.aliasEq q10 q23 q21 (Cash.NSARules.nat_pow c.g 2)
                                                                                         have q29 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                                                                                         have q30 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q14 _ _ _ 1 1 q29
                                                                                         have q31 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                                                                         have q32 := Tropic.X.NF.mul _ q14 q14 q21 _ _ _ (Tropic.Op.powTwo q10 q14) (Tropic.X.NF.atom q10 q14) (Tropic.X.NF.atom q10 q14) q31
                                                                                         let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q14 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                                                                                         have q34 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q33
                                                                                         have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                                                                         let q36 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q33
                                                                                         have q37 := Tropic.X.NF.scale q10 q21 q23 q36 q36 0 1 0 0 rfl q28 q32 q35
                                                                                         have q40 := fun (q27 : ¬Tropic.Cmp q10 q11 q21 q23) => have q38 := (Tropic.X.D.small q10 false q21 false q23 q36 q37 q27 :);
                                                                                           (Tropic.Step.prod_nz q10 q14 q14 q21 (Tropic.Op.powTwo q10 q14) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                                                              (Tropic.X.D.donePos _ _ _ _ q38 q32) :)
                                                                                         have q41 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q22
                                                                                         have q42 := Tropic.Step.prod_nz q10 q5 q23 q24 rfl (Tropic.Step.cmp_z _ _ _ _ q13) q41
                                                                                         have q43 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q25 4 q5 29 rfl rfl) _ _ (Tropic.spot_intro q10 q25 5 q23 29 rfl rfl) _ _
                                                                                           (Tropic.spot_intro q10 q25 6 q24 29 rfl rfl) (@Eq.refl (Hy ℝ) q24) q42
                                                                                         have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q26) _ (Tropic.Mag.ofUnit _ _ q11 _ q43)
                                                                                         have q46 := Tropic.Op.aliasEq q10 q4 q24 (Cash.NSARules.nat_mul c.L q3)
                                                                                         have q47 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q5 _ _ _ 1 q34
                                                                                         have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                                                                                         let q49 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q5 1 q33
                                                                                         let q50 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q49
                                                                                         have q51 := Tropic.X.NF.mul q10 q5 q23 q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                                                           (Tropic.X.NF.setup q10) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) q36 q50 (@Eq.refl (Hy ℝ) q24) (Tropic.X.NF.atom q10 q5) q37 q48
                                                                                         have q52 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q49
                                                                                         have q53 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 (@Eq.refl Bool true)
                                                                                         have q54 := Tropic.X.NF.scale q10 q24 q4 q50 q50 0 1 0 0 (@Eq.refl Bool true) q46 q51 q53
                                                                                         have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                         have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                         let q60 := Tropic.Op.mul q10 q14 q24
                                                                                         have q62 := Tropic.Step.prod_sign q10 q5 q23 q24 rfl false false (Cash.NSARules.nat_nonneg c.L) (trop_hnatCast q3)
                                                                                         have q63 := Tropic.Step.prod_sign q10 q14 q24 q60 (@Eq.refl (Hy ℝ) q60) false false (Cash.NSARules.nat_nonneg c.g) q62
                                                                                         have q65 := fun (q45 : Tropic.Good q10 false false q4) => have q55 := (Tropic.X.D.good q10 true q24 true q4 q50 q54
                                                                                           (Tropic.Step.of_zero q10 q4 true q45) :); have q57 := (Tropic.X.D.negate q10 true q24 q50 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10)
                                                                                           (⟨0, 1, 0⟩) q49) q55 q56 :); have q59 := (Tropic.X.D.doneNeg q10 true q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10)
                                                                                           (⟨0, 1, 0⟩) q49) q50 q57 q51 q58 :); have q61 := (Tropic.Step.prod_sign q10 q14 q24 q60 (@Eq.refl (Hy ℝ) q60) false true
                                                                                           (Cash.NSARules.nat_nonneg c.g) q59 :); (Tropic.Step.prod_nz _ q14 q24 _ (@Eq.refl (Hy ℝ) q60) (Tropic.Step.cmp_z _ _ _ _ q15) q42
                                                                                                                                     (Tropic.Step.sign_zero _ _ q63 q61) :)
                                                                                         have q66 := Tropic.Step.prod_nz q10 q4 q5 q6 rfl q65 (Tropic.Step.cmp_z _ _ _ _ q13)
                                                                                         have q67 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q25 7 q4 29 rfl rfl) _ _ (Tropic.spot_intro q10 q25 4 q5 29 rfl rfl) _ _
                                                                                           (Tropic.spot_intro q10 q25 1 q6 29 rfl rfl) rfl q66
                                                                                         have q68 := Tropic.Mag.ofMul q10 q25 q7 (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro q10 q25 8 q7 29 rfl rfl) q7 (Tropic.Pack.spot
                                                                                           (Nat.pow 29 8)) (Tropic.spot_intro q10 q25 8 q7 29 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q10 q25 0 q8 29 rfl rfl)
                                                                                           (Tropic.Op.powTwo q10 q7) q20
                                                                                         have q69 := Tropic.Mag.negUnit q10 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 8)))
                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) q68
                                                                                         have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q67) _ (Tropic.Mag.ofUnit _ _ q11 _ q69)
                                                                                         have q71 := Tropic.Mag.ofUnit _ _ q11 _ (@Tropic.Mag.negUnit q10 q25 _ (@Tropic.Mag.ofMul q10 q25 q5 _
                                                                                           (Tropic.spot_intro q10 q25 4 q5 29 rfl rfl) q14 _ (Tropic.spot_intro q10 q25 2 q14 29 rfl rfl) q16 _
                                                                                           (@Tropic.spot_intro q10 q25 9 q16 29 rfl rfl) rfl q17))
                                                                                         have q75 := fun (q72 : ¬Tropic.Cmp q10 q11 q23 q21) => have q73 := (Tropic.X.D.small q10 false q23 false q21 q36 q32 q72 :);
                                                                                           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q22 (Tropic.X.D.donePos _ _ _ _ q73 q37) :)
                                                                                         have q76 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q25 5 q23 29 rfl rfl) _ _ (Tropic.spot_intro q10 q25 3 q21 29 rfl rfl)
                                                                                           (Classical.byContradiction q75) q41 (Tropic.Mag.rootMark q10 q11)
                                                                                         have q77 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q71 2) _ q76
                                                                                         have q84 := fun (q78 : ¬Tropic.Cmp q10 q11 q4 q24) => have q79 := (Tropic.X.D.small q10 false q4 false q24 q50 q51 q78 :);
                                                                                           have q80 := (Tropic.Step.of_zero q10 q4 true (Tropic.X.D.donePos _ _ _ _ q79 q54) :); have q81 := (Tropic.X.D.negate _ _ _ _ _
                                                                                           (Tropic.X.D.good q10 true q24 true q4 q50 q54 q80) q56 :); have q82 := (Tropic.Step.prod_sign q10 q14 q24 q60 (@Eq.refl (Hy ℝ) q60) false true
                                                                                           (Cash.NSARules.nat_nonneg c.g) (Tropic.X.D.doneNeg _ _ _ _ _ q81 q51 q58) :);
                                                                                           (Tropic.Step.prod_nz _ q14 q24 _ (@Eq.refl (Hy ℝ) q60) (Tropic.Step.cmp_z _ _ _ _ q15) q42 (Tropic.Step.sign_zero _ _ q63 q82) :)
                                                                                         have q85 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q25 7 q4 29 rfl rfl) _ _ (Tropic.spot_intro q10 q25 6 q24 29 rfl rfl)
                                                                                           (Classical.byContradiction q84) q65 (Tropic.Mag.rootMark q10 q11)
                                                                                         have q88 := Tropic.checked q10 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
                                                                                           (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))
                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 29 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) 2) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8))
                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))) 2))))) 29 rfl rfl
                                                                                         let q91 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q7 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                                                                                         have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                         let q94 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q14 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                                                                                         have q95 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q94
                                                                                         have q96 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q5 _ _ _ 1 q95
                                                                                         have q97 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
                                                                                         let q98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q94
                                                                                         let q99 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q5 1 q94
                                                                                         have q100 := Tropic.X.NF.mul q10 q5 q14 q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                                                           (Tropic.X.NF.setup q10) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) q98 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q99)
                                                                                           (@Eq.refl (Hy ℝ) q16) (Tropic.X.NF.atom q10 q5) (Tropic.X.NF.atom q10 q14) q97
                                                                                         have q101 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                         have q102 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q91)
                                                                                         have q103 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q101 q102
                                                                                         have q104 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q7 q16) (Tropic.X.NF.atom q10 q7) q100 q103
                                                                                         have q105 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q7 q16) (@Clock.t_trigger G c))
                                                                                         have q106 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                         have q107 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q99)
                                                                                         have q108 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q106 q107
                                                                                         let q110 := Tropic.Op.mul q10 q5 q16
                                                                                         have q112 := Tropic.Step.prod_sign q10 q5 q14 q16 rfl false false (Cash.NSARules.nat_nonneg c.L) (Cash.NSARules.nat_nonneg c.g)
                                                                                         have q113 := Tropic.Step.prod_sign q10 q5 q16 q110 (@Eq.refl (Hy ℝ) q110) false false (Cash.NSARules.nat_nonneg c.L) q112
                                                                                         have q115 := fun (q1 : ¬Grow 2 q6 q8) => have q90 := (fun (q18 : Tropic.Cmp q10 q11 q16 q7) => have q86 := (Tropic.Mag.plus _ _ _ _ q85 _
                                                                                           (@Tropic.Mag.times q10 q25 q11 _ (@Tropic.Mag.weak q10 q25 q11 q11 q16 _ (@Tropic.spot_intro q10 q25 9 q16 29 rfl rfl) q7 _
                                                                                           (Tropic.spot_intro q10 q25 8 q7 29 rfl rfl) q18 q17 (Tropic.Mag.rootMark q10 q11)) 2) :); have q87 := (Tropic.Mag.plus _ _ _ _
                                                                                           (Tropic.Mag.plus _ _ _ _ q44 _ q70) _ (Tropic.Mag.plus _ _ _ _ q77 _ q86) :); have q89 := (Tropic.Mag.forceOut _ _ _ q11 _ _
                                                                                           (Tropic.spot_intro q10 q25 0 q8 29 rfl rfl) _ _ (Tropic.spot_intro q10 q25 1 q6 29 rfl rfl) q1 q20 _ q87 q88 :); (Tropic.Mag.finish _ _ q89 :) :);
                                                                                           have q92 := (Tropic.X.D.small q10 true q16 true q7 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q91)
                                                                                           (Tropic.X.NF.atom q10 q7) q90 :); have q109 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q92 q93)
                                                                                           (Tropic.X.D.good _ _ q16 _ _ _ q104 q105) q108 :); have q111 := (Tropic.Step.prod_sign q10 q5 q16 q110 (@Eq.refl (Hy ℝ) q110) false true
                                                                                           (Cash.NSARules.nat_nonneg c.L) (Tropic.X.D.doneNeg _ _ _ _ _ q109 q100 q101) :);
                                                                                           (Tropic.Step.prod_nz _ q5 q16 _ (@Eq.refl (Hy ℝ) q110) (Tropic.Step.cmp_z _ _ _ _ q13) q17 (Tropic.Step.sign_zero _ _ q113 q111) :)
                                                                                         exact Classical.byContradiction q115)),Or.inl rfl⟩
    · exact ⟨c.S,size c _ w c.t (by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q3 : (Hy ℝ) := hnatCast (Clock.t c)
                                     let q4 := q3 ^ 2
                                     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                     let q8 := Tropic.Step.two q7
                                     let q11 := Tropic.Step.one q7
                                     let q12 : (Hy ℝ) := hnatCast c.L
                                     let q13 : (Hy ℝ) := hnatCast c.g
                                     let q14 := q12 * q13
                                     let q15 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q4) (Tropic.fork q7 1 (fun h => q3) fun h => q11)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q12)
                                       fun h => q13) (Tropic.fork q7 5 (fun h => q14) fun h => Tropic.Op.sub q7 q3 q14)) }
                                     have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q15 2 q11 17 rfl rfl)
                                     have q17 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q16) 2
                                     have q20 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q12 q11) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                     have q21 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q13 q11) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
                                     have q22 := Tropic.Step.prod_nz q7 q12 q13 q14 rfl (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Step.cmp_z _ _ _ _ q21)
                                     have q23 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q15 3 q12 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 5 q14 17 rfl rfl) (@Eq.refl (Hy ℝ) q14) q22
                                     have q24 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q23)
                                     have q28 := fun (q26 : Tropic.Good q7 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q26)
                                     have q29 := Tropic.Mag.strong _ _ q8 _ _ _ (Tropic.spot_intro q7 q15 2 q11 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 3 q12 17 rfl rfl) q20 q28
                                     have q30 := Tropic.Mag.strong _ _ q8 _ _ _ (Tropic.spot_intro q7 q15 2 q11 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 q13 17 rfl rfl) q21 q28
                                     have q32 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 6 _ 17 rfl rfl) q14 _ (Tropic.spot_intro q7 q15 5 q14 17 rfl rfl) q3 _
                                       (Tropic.spot_intro q7 q15 1 q3 17 rfl rfl) (@Tropic.Op.subRow q7 q3 q14)))
                                     have q34 := Tropic.spot_intro q7 q15 6 (Tropic.Op.sub q7 q3 q14) 17 rfl rfl
                                     have q35 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q3 q14) (@Clock.t_trigger G c))
                                     have q38 := Tropic.Step.prod_sign q7 q12 q13 q14 rfl false false (trop_hnatCast c.L) (trop_hnatCast c.g)
                                     have q40 := fun (q37 : Tropic.Good q7 true true q14) => Tropic.Step.prod_nz q7 q12 q13 q14 rfl (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Step.sign_zero _ _ q38 q37)
                                     have q42 := fun (q31 : ¬Tropic.Cmp q7 q8 q14 q3) => have q33 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q15 1 q3 17 rfl rfl) q31 :); have q36 := (Tropic.Lin.plus q7 q15 true q14
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) q33 (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q34 q35) :);
                                       (Tropic.Lin.finish q7 q15 true q14 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q7 q15 5 q14 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))
                                          (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q36) 0 (@Tropic.checked q7 q15 _ 17 rfl rfl) q40 :)
                                     have q43 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 5 q14 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q3 17 rfl rfl) (Classical.byContradiction q42) q22 (Tropic.Mag.rootMark q7 q8)
                                     have q44 := Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.plus _ _ _ _ q30 _ q43)
                                     have q46 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 2)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 17 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))))
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))))) 17 rfl rfl
                                     have q48 := fun (q1 : ¬Grow 2 q3 q4) => have q10 := (fun (q5 : Tropic.Good q7 false false q4) => Tropic.Step.cmp_z q7 q8 q3 q4 q1 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q3 q4 1 rfl) q5) :);
                                       have q18 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q15 1 q3 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 0 q4 17 rfl rfl) _ (@Eq.refl (Hy ℝ) q4) (Tropic.Step.cmp_z q7 q8 q3 q4 q1) :);
                                       have q19 := (Tropic.Mag.negUnit q7 q15 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) q18 :);
                                       have q25 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q19) _ q24 :); have q45 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q17 _ q25) _ q44 :);
                                       have q47 := (Tropic.Mag.forceOut _ _ _ q8 _ _ (Tropic.spot_intro q7 q15 0 q4 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q3 17 rfl rfl) q1 q10 _ q45 q46 :); (Tropic.Mag.finish _ _ q47 :)
                                     exact Classical.byContradiction q48)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                let q3 : (Hy ℝ) := hnatCast (Clock.t c)
                                                                                let q4 := q3 * hnatCast n
                                                                                let q5 := q3 ^ 2
                                                                                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                                let q10 := Tropic.Step.two q8
                                                                                have q15 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q5) fun h => q4) (Tropic.fork q8 2 (fun h => q3) fun h =>
                                                                                  hnatCast n) }) 2 q3 11 rfl rfl
                                                                                have q16 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q5) fun h => q4) (Tropic.fork q8 2 (fun h => q3) fun h =>
                                                                                  hnatCast n) }) 0 q5 11 rfl rfl
                                                                                have q24 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q5) fun h => q4) (Tropic.fork q8 2 (fun h => q3) fun h =>
                                                                                  hnatCast n) }) 1 q4 11 rfl rfl
                                                                                have q25 := Tropic.checked q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q5) fun h => q4) (Tropic.fork q8 2 (fun h => q3) fun h =>
                                                                                  hnatCast n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                                                                have q27 := fun (q1 : ¬Grow 2 q4 q5) => have q11 := (fun (q6 : Tropic.Good q8 false false q5) => have q9 := (Tropic.Step.prod_left q8 q3 (hnatCast n) q4 rfl
                                                                                  (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q3 q5 1 rfl) q6) :); (Tropic.Step.cmp_z q8 q10 q4 q5 q1 q9 :) :); have q14 := (fun
                                                                                  (q12 : Tropic.Good q8 false false q3) => have q13 := (Tropic.Step.prod_left q8 q3 (hnatCast n) q4 rfl q12 :); (Tropic.Step.cmp_z q8 q10 q4 q5 q1 q13 :) :);
                                                                                  have q17 := (Tropic.Mag.ofPow _ _ _ _ q15 _ _ q16 _ (@Eq.refl (Hy ℝ) q5) q14 :); have q18 := (Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q17) :);
                                                                                  have q21 := (fun (q19 : Tropic.Good q8 false false (hnatCast n)) => have q20 := (Tropic.Step.prod_right q8 q3 (hnatCast n) q4 rfl q19 :);
                                                                                  (Tropic.Step.cmp_z q8 q10 q4 q5 q1 q20 :) :); have q22 := (Tropic.Mag.weak _ _ _ q10 _ _ (@Tropic.spot_intro q8 _ 3 _ 11 rfl rfl) _ _ q15 w q21
                                                                                  (Tropic.Mag.rootMark q8 q10) :); have q23 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q10 _ (@Tropic.Mag.ofMul q8 _ q3 _
                                                                                  (@Tropic.spot_intro q8 _ 2 q3 11 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 3 _ 11 rfl rfl) q4 _ (@Tropic.spot_intro q8 _ 1 q4 11 rfl rfl) rfl
                                                                                  (@Tropic.Step.cmp_z q8 q10 q4 q5 q1))) _ (Tropic.Mag.plus _ _ _ _ q18 _ q22) :);
                                                                                  have q26 := (Tropic.Mag.forceOut _ _ _ q10 _ _ q16 _ _ q24 q1 q11 _ q23 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                                                exact Classical.byContradiction q27)),Or.inr ⟨rfl,h⟩⟩
  let m (t : ℕˢ) := s * 2^(min t n)
  let M := s * 2^n
  have sp : 0 < s := by rcases kind with rfl|⟨rfl,_⟩ <;> (first
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                             have q4 := Tropic.X.Map.strict q3 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (Clock.M c) 0
                                                             let q6 : (Hy ℝ) := hnatCast (Clock.M c)
                                                             let q7 := Tropic.Op.sub q3 q6 (hnatCast 0)
                                                             have q8 := Tropic.Op.aliasEq q3 (hnatCast 0) (Tropic.Step.zero q3) Cash.NSARules.nat_zero
                                                             have q9 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                                                             have q10 := Tropic.X.NF.scale q3 (Tropic.Step.zero q3) (hnatCast 0) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (Hy ℝ)
                                                               (Tropic.X.NF.setup q3)) 0 1 0 0 rfl q8 rfl q9
                                                             have q11 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 1
                                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                                             have q12 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q6 (hnatCast 0)) (Tropic.X.NF.atom q3 q6) q10 q11
                                                             have q13 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩)
                                                               (⟨0, 1, 0⟩) rfl
                                                             have q15 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩)
                                                               (⟨1, 0, 0⟩) rfl
                                                             have q18 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (Clock.S c)) q6 (Tropic.Step.one q3)) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                                                             have q19 := fun (q5 : Tropic.Good q3 true true q7) => have q14 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q12 q5) q13 :);
                                                               have q16 := (Tropic.X.D.doneNeg _ _ _ _ _ q14 (Tropic.X.NF.atom q3 q6) q15 :); have q17 := (Tropic.Step.sign_zero q3 q6 (Cash.NSARules.nat_nonneg (Clock.M c)) q16 :);
                                                               (Tropic.Step.cmp_z _ _ _ _ q18 q17 :)
                                                             have q21 := fun (q1 : ¬0 < Clock.M c) => q1 (@Iff.mpr _ (¬Tropic.Good q3 true true q7) q4 q19)
                                                             exact Classical.byContradiction q21)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                             have q4 := Tropic.X.Map.strict q3 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (Clock.S c) 0
                                                             let q6 : (Hy ℝ) := hnatCast (Clock.S c)
                                                             let q7 := Tropic.Op.sub q3 q6 (hnatCast 0)
                                                             have q8 := Tropic.Op.aliasEq q3 (hnatCast 0) (Tropic.Step.zero q3) Cash.NSARules.nat_zero
                                                             have q9 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                                                             have q10 := Tropic.X.NF.scale q3 (Tropic.Step.zero q3) (hnatCast 0) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (Hy ℝ)
                                                               (Tropic.X.NF.setup q3)) 0 1 0 0 rfl q8 rfl q9
                                                             have q11 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 1
                                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                                             have q12 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q6 (hnatCast 0)) (Tropic.X.NF.atom q3 q6) q10 q11
                                                             have q13 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩)
                                                               (⟨0, 1, 0⟩) rfl
                                                             have q15 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩)
                                                               (⟨1, 0, 0⟩) rfl
                                                             have q18 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (Clock.q c)) q6 (Tropic.Step.one q3)) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                                                             have q19 := fun (q5 : Tropic.Good q3 true true q7) => have q14 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q12 q5) q13 :);
                                                               have q16 := (Tropic.X.D.doneNeg _ _ _ _ _ q14 (Tropic.X.NF.atom q3 q6) q15 :); have q17 := (Tropic.Step.sign_zero q3 q6 (Cash.NSARules.nat_nonneg (Clock.S c)) q16 :);
                                                               (Tropic.Step.cmp_z _ _ _ _ q18 q17 :)
                                                             have q21 := fun (q1 : ¬0 < Clock.S c) => q1 (@Iff.mpr _ (¬Tropic.Good q3 true true q7) q4 q19)
                                                             exact Classical.byContradiction q21))
  have m0 : m 0 = s := by unfold m; (suffices q0 : ∀ (s n : ℕ), s * Nat.cast 2 ^ min 0 n = s from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        have q21 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
                                          (Nat.cast 2)) :); have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 s q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                          have q17 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat 0 n) _
                                          (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :);
                                          have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min 0 n) _ (fun i => min 0 (q4 i)) q8 q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2
                                          (min 0 n)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ min 0 n) _ (fun i => Nat.cast 2 ^ min 0 (q4 i)) q7 q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (@instMulHy._proof_1 ℕ instMulNat s (2 ^ min 0 n)) _ q12 :); have q15 := (fun (q14 : ShelfModel.Sample) => q0 (q2 q14) (q4 q14) :); have q16 := (Transfer.finish _ _
                                          (Transfer.tr_eq _ _ _ _ _ _ q13 q3) q15 :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                        exact Transfer.doneClose _ _ q21); clear n w s light kind m M sp; intro s n); simp
  have bound t : m t ≤ M := by unfold m M; (suffices q0 : ∀ (s t n : ℕ), s * Nat.cast (nat_lit 2) ^ min t n ≤ s * Nat.cast (nat_lit 2) ^ n from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q9 : (NSA.Obj.El (fixed ℕ)) := 2 ^ min t n
                                               have q34 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
                                                 (Nat.cast 2)) :); have q32 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 s q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q30 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 t q4) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q4
                                                 (@Transfer.Prog.models_empty q1) q5 :); have q28 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 n q6) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q6 q12 q7 :);
                                                 have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat t n) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min t n) _ (fun i => min
                                                 (q4 i) (q6 i)) q11 q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (min t n)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                 (fixed ℕ) _ q9 _ (fun i => Nat.cast 2 ^ min (q4 i) (q6 i)) q10 q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat s q9) _ q17 :);
                                                 have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (s * q9) _ (fun i => q2 i * Nat.cast 2 ^ min (q4 i) (q6 i)) (@Transfer.Prog.models_empty q1) q18 :);
                                                 have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q6 q11 q7) :); have q21 := (Transfer.Prog.models_push _
                                                 (fun ρ => ℕ) (fixed ℕ) _ (2 ^ n) _ (fun i => Nat.cast 2 ^ q6 i) q10 q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat s (2 ^ n)) _ q21 :);
                                                 have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (s * 2 ^ n) _ (fun i => q2 i * Nat.cast 2 ^ q6 i) q19 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                 ρ.1.2 ≤ ρ.2) _ _ q23 :); have q26 := (fun (q25 : ShelfModel.Sample) => q0 (q2 q25) (q4 q25) (q6 q25) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q24 q26) :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :)
                                               exact Transfer.doneClose _ _ q34); clear n w s light kind m M sp m0 t; intro s t n); gcongr ; simp
  have : G.Small (Rung M) := light.1
  have : G.Small (Path n (Rung M)) := light.2
  let U (q : I ×ᵢ fixed ℕ) := (X (ifst q)).cut (tick s (isnd q))
  have lU : Legal U := by exact fun I_1 => plot_fun (α := fun i => NSA.Obj.El (ProdObj I (fixed ℕ))) (β := fun i x => Obj.Sub V) fun J r x a => Plot.app (α := fun i => NSA.Obj.El (fixed ℝ)) (β := fun i x => Obj.Sub V) (f := fun i => (X
                            (ifst (x i))).cut) (Plot.app (α := fun i => Obj.Flag V) (β := fun i x => NSA.Obj.El (fixed ℝ) → Obj.Sub V) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => Obj.Flag x → NSA.Obj.El (fixed ℝ) → Obj.Sub x)
                            (Flag.legal_cut J) (legal_auto V J)) (x := fun i => X (ifst (x i))) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => Obj.Flag V) (lX J) (x := fun i => ifst (x i)) (Transfer.Prog.plot_read
                            ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                            ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed ℕ)) J) a)))) (x := fun i => tick s (isnd
                            (x i))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℝ) (fun ρ => HDiv.hDiv (α := ℝ) ↑ρ.1.2 ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed ℕ)) J) a))) (legal_auto s J)))
  let r := rule a b s M
  let A t i k := game n r U (min t n) (ipair i k)
  have prop := target_properties a b s M n
  have mk t i : Marks (m t) (A t i) := by
    refine ⟨?_,by (rename_i p4_1; exact fun I_1 => plot_fun fun J r_1 x a => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_game J) (legal_auto V J) :) (legal_auto n J) :)
                                                                                (legal_auto (ProdObj I (fixed ℕ)) J) :) (legal_auto (Rung M) J) :) (plot_proof fun i => this) :) (plot_proof fun i => p4_1) :) (legal_auto r J) :) (lU J) :)
                                                                                (legal_auto (min t n) J) :) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ =>
                    (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push
                    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed ℕ)) i) J) a)) :)),?_,?_⟩
    · unfold m; (suffices q0 : ∀ (s : ℕ), 0 < s → ∀ (t n : ℕ), 0 < s * Nat.cast 2 ^ min t n from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q15 : (NSA.Obj.El (fixed ℕ)) := 2 ^ min t n
                    have q37 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q35 := (fun
                      (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 s q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
                      have q34 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q7.stage)
                      (@Transfer.tr_std q7.stage ℕ 0) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                      have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℕ (Nat.cast 2)) :); have q32 := (fun
                      (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q7.stage t q9) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :); have q30 := (fun
                      (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q7.stage n q11) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q11 q18 q12 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@instMinHy._proof_1 ℕ instMinNat t n) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min t n) _ (fun i => min (q9 i) (q11 i)) q17 q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (min t n)) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => Nat.cast 2 ^ min (q9 i) (q11 i)) q16 q22 :);
                      have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat s q15) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (s * q15) _ (fun i => q2 (q7.run i) * Nat.cast 2 ^ min
                      (q9 i) (q11 i)) q13 q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q25 :); have q28 := (fun (q27 : ShelfModel.Sample) => q0 _ (q8 q27) (q9 q27) (q11 q27) :); (Transfer.doneBase q7.stage _
                      (Transfer.finish _ _ q26 q28) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q32 :) :);
                      (Transfer.dischargeProof _ _ _ sp _ q6 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :)
                    exact Transfer.doneClose _ _ q37); rename_i qc0; clear n w s light kind m M sp m0 bound qc0 this U lU r A prop t; intro s sp t n); positivity
    · intro k l h; apply game_mono _ _ _ lU
      intro p _
      obtain ⟨e,g,_⟩ := prop p i k l h
      unfold U; rw [e]
      apply Flag.antitone; (suffices q0 : ∀ {x41 : Type}, ∀ (x42 : ℕ), ∀ (x43 : ℕ), ∀ (x44 : ℕ → x41 → x41), ∀ (x45 : ℕ → x41 → x41), ∀ (x46 : @Subtype (@List (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x42 * Nat.cast (nat_lit 2) ^ x43)
                              (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) Bool)) (fun l => List.length l ≤ x43)), ∀ (x47 : x41), ∀ ⦃x48 : ℕ⦄, ∀ ⦃x49 : ℕ⦄, ((target' (fun t ik j d => have m := x42 * 2 ^ t; have k := ik.2;
                              have l := max (k - m) (min k (min m j.val)); if d = true then (x44 t ik.1, k - l) else (x45 t ik.1, l)) x46.val (x47, x48)).2 ≤ (target' (fun t ik j d => have m := x42 * 2 ^ t; have k := ik.2;
                              have l := max (k - m) (min k (min m j.val)); if d = true then (x44 t ik.1, k - l) else (x45 t ik.1, l)) x46.val (x47, x49)).2) → @LE.le ℝ Real.instPreorder.toLE (Nat.cast (target' (fun t ik j d =>
                              have m := x42 * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (x44 t ik.1, k - l) else (x45 t ik.1, l)) x46.val (x47, x48)).2 / Nat.cast x42) (Nat.cast (target'
                              (fun t ik j d => have m := x42 * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (x44 t ik.1, k - l) else (x45 t ik.1, l)) x46.val (x47, x49)).2 / Nat.cast x42) from (by
                               set_option backward.isDefEq.respectTransparency false in
                               let q4 := GermKit.U.standard Type
                               let q18 := Link I
                               have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q29 : (NSA.Obj.El (fixed ℕ)) := 2 ^ n
                               let q37 := M + 1
                               let q53 := ProdObj I (fixed ℕ)
                               let q54 := rule a b s M
                               let q55 := ipair i k
                               let q56 := target q54 p q55
                               let q113 := Arr (Rung M) (Arr (fixed Bool) q53)
                               let q118 := Rule q53 (Rung M)
                               have q128 := fun (q73 : ShelfModel.Stage) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q73) (@Transfer.tr_std q73 Type ℕ) :);
                                 have q126 := (fun (q74 : ShelfModel.Sample → ℕ) (q75 : Rep q73 s q74) => have q124 := (fun (q76 : ShelfModel.Sample → Type) (q77 : Rep q73 I q76) => have q79 := (Transfer.Prog.models_push _ (fun ρ =>
                                 Type) q4 _ I _ q76 (@Transfer.Prog.models_empty q73) q77 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q76 q79 q77 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                 ρ.1.2 → ρ.2) _ _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr I I) _ (fun i => q76 i → q76 i) q78 q81 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                 ρ.1.2 → ρ.2) _ _ q82 :); have q123 := (fun (q84 : Reidx q73) (q85 : (i : ShelfModel.Sample) → ℕ → q76 (q84.run i) → q76 (q84.run i)) (q86 : Rep q84.stage b q85) => have q87 := (Transfer.Prog.models_push _
                                 (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q84.stage) (@Transfer.tr_std q84.stage Type ℕ) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q76
                                 (q84.run i)) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx q77 q84) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q76 (q84.run i)) q88 (Rep.reidx q77 q84) :);
                                 have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr I I) _ (fun i => q76 (q84.run i) → q76 (q84.run i)) q87 q90 :);
                                 have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :); have q122 := (fun (q93 : Reidx q84.stage) (q94 : (i : ShelfModel.Sample) → ℕ → q76 (q84.run (q93.run i)) → q76 (q84.run
                                 (q93.run i))) (q95 : Rep q93.stage a q94) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q76 (q84.run (q93.run i))) (@Transfer.Prog.models_empty q93.stage) (Rep.reidx
                                 (Rep.reidx q77 q84) q93) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q93.stage) (@Transfer.tr_std q93.stage Type ℕ) :);
                                 have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => q76 (q84.run (q93.run i)) × ℕ) (@Transfer.Prog.models_empty q93.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                 (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q98 (@Transfer.tr_std q93.stage Type ℕ))) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool)
                                 (@Transfer.Prog.models_empty q93.stage) (@Transfer.tr_std q93.stage Type Bool) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => q76 (q84.run (q93.run i)) × ℕ) q108
                                 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q98 (@Transfer.tr_std q93.stage Type ℕ))) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                 ρ.1.2 → ρ.2) _ _ q109 :); have q120 := (fun (q96 : ShelfModel.Sample → ℕ) (q97 : Rep q93.stage M q96) => have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ q96 q98 q97 :);
                                 have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q74 (q84.run (q93.run i))) q99 (Rep.reidx (Rep.reidx q75 q84) q93) :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
                                 ℕ → ρ.1.1.2 → ρ.1.1.2) q18 _ b _ (fun i => q85 (q93.run i)) q100 (@Rep.reidx _ q18 _ b q85 q86 q93) :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
                                 ℕ → ρ.1.1.1.2 → ρ.1.1.1.2) q18 _ a _ q94 q101 q95 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q37 _ (fun i => q96 i + 1) (@Transfer.Prog.models_empty q93.stage)
                                 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat M 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ M _ q96
                                 (@Transfer.Prog.models_empty q93.stage) q97) (@Transfer.tr_std _ ℕ _))) :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ =>
                                 Type) q4 _ (Rung M) _ (fun i => Fin (q96 i + 1)) (@Transfer.Prog.models_empty q93.stage) q106 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr (fixed Bool) q53) _ (fun i => Bool → q76
                                 (q84.run (q93.run i)) × ℕ) q107 q110 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q111 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q113 _ (fun i => Fin
                                 (q96 i + 1) → Bool → q76 (q84.run (q93.run i)) × ℕ) q104 q112 :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                 (Arr q53 q113) _ (fun i => q76 (q84.run (q93.run i)) × ℕ → Fin (q96 i + 1) → Bool → q76 (q84.run (q93.run i)) × ℕ) q103 q115 :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q116 :);
                                 have q119 := (@Transfer.Prog.fits q93.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → ρ.1.1.2 → ρ.1.1.2)) × (ℕ → ρ.1.1.1.2 → ρ.1.1.1.2)) (fun ρ => ℕ → ρ.1.1.1.1.2 × ℕ → Fin
                                 (ρ.1.1.1.2 + 1) → Bool → ρ.1.1.1.1.2 × ℕ) ((fun ρ t ik j d => let m := ρ.1.1.2 * 2 ^ t; let k := ik.2; let l := max (k - m) (min k (min m j.val)); if d = true then (ρ.1.2 t ik.1, k - l) else
                                 (ρ.2 t ik.1, l) : ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → ρ.1.1.2 → ρ.1.1.2)) × (ℕ → ρ.1.1.1.2 → ρ.1.1.1.2)) → ℕ → ρ.1.1.1.1.2 × ℕ → Fin
                                 (ρ.1.1.1.2 + 1) → Bool → ρ.1.1.1.1.2 × ℕ)) :) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → ρ.1.1.2 → ρ.1.1.2)) (fun ρ => ℕ → ρ.1.1.1.2 → ρ.1.1.1.2) q18 (Transfer.Prog.push
                                 ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => ℕ → ρ.1.1.2 → ρ.1.1.2) q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                 (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) M) s) b) a) q118 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q76 (q84.run (q93.run i))⟩, q96 i⟩, q74 (q84.run (q93.run i))⟩, q85
                                 (q93.run i)⟩, q94 i⟩) q102 q117 :); (Transfer.doneBase q93.stage _ q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q93.stage Type ℕ) q120 :) :);
                                 (Transfer.discharge _ _ q18 _ _ q92 q122 :) :); (Transfer.discharge _ _ q18 _ _ q83 q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 (Type 1) Type) q124 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type ℕ) q126 :)
                               let q147 := ipair i l
                               let q148 := target q54 p q147
                               let q158 := target r p q55
                               let q159 := isnd q158
                               let q192 := target r p q147
                               let q193 := isnd q192
                               have q224 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
                                 have q222 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                 have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 q10 q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                 Type) q4 _ (Arr I I) _ (fun i => q2 i → q2 i) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q220 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 s q5) =>
                                 have q218 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 n q7) => have q217 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → ℕ → q2 (q15.run i) → q2 (q15.run i)) (q17 : Rep q15.stage b q16) =>
                                 have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage Type ℕ) :); have q20 := (Transfer.Prog.models_push _
                                 (fun ρ => Type) q4 _ I _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2
                                 (q15.run i)) q20 (Rep.reidx q3 q15) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr I I) _ (fun i => q2
                                 (q15.run i) → q2 (q15.run i)) q19 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q216 := (fun (q25 : Reidx q15.stage) (q26 : (i : ShelfModel.Sample) → ℕ → q2
                                 (q15.run (q25.run i)) → q2 (q15.run (q25.run i))) (q27 : Rep q25.stage a q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q5 (q15.run (q25.run i)))
                                 (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q6 q15) q25) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _
                                 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ n _
                                 (@Rep.reidx q1 _ _ n q7 q8 q15) q25)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ ((fun i => Nat.cast 2 ^ q7 (q15.run (q25.run i)) : (ShelfModel.Sample → ℕ)) :) q30 q31 :);
                                 have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat s q29) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q5 (q15.run
                                 (q25.run i)) * Nat.cast 2 ^ q7 (q15.run (q25.run i)) :) (@Transfer.Prog.models_empty q25.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q34
                                 (@Transfer.tr_std q25.stage ℕ 1) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat M 1) _ q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q37 _
                                 (fun i => q5 (q15.run (q25.run i)) * Nat.cast 2 ^ q7 (q15.run (q25.run i)) + 1 :) (@Transfer.Prog.models_empty q25.stage) q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q38 :);
                                 have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Rung M) _ (fun i => Fin (q5 (q15.run (q25.run i)) * Nat.cast 2 ^ q7 (q15.run (q25.run i)) + 1) :)
                                 (@Transfer.Prog.models_empty q25.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q15.run (q25.run i))) q40 (Rep.reidx (Rep.reidx q8 q15) q25) :);
                                 have q42 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ q41 :); have q214 := (fun (q43 : Reidx q25.stage)
                                 (q44 : ((i : ShelfModel.Sample) → { l : List (Fin (q5 (q15.run (q25.run (q43.run i))) * Nat.cast (nat_lit 2) ^ q7 (q15.run (q25.run (q43.run i))) + OfNat.ofNat (nat_lit 1)) × Bool) // List.length l ≤ q7
                                                                       (q15.run (q25.run (q43.run i))) } :)) (q45 : Rep q43.stage p q44) => have q212 := (fun (q46 : Reidx q43.stage) (q47 : (i : ShelfModel.Sample) → q2 (q15.run (q25.run
                                 (q43.run (q46.run i))))) (q48 : Rep q46.stage i q47) => have q57 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q25) q43) q46 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
                                 (fun i => q2 (q15.run (q25.run (q43.run (q46.run i))))) (@Transfer.Prog.models_empty q46.stage) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q58
                                 (@Transfer.tr_std q46.stage Type ℕ) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => q2 (q15.run
                                 (q25.run (q43.run (q46.run i)))) × ℕ) (@Transfer.Prog.models_empty q46.stage) q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _
                                 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q46.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _
                                 (Rep.reidx (Rep.reidx q8 q15) q25) q43) q46)) :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q25) q43) q46 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _
                                 (fun i => q5 (q15.run (q25.run (q43.run (q46.run i))))) (@Transfer.Prog.models_empty q46.stage) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ ((fun i => Nat.cast 2 ^ q7
                                 (q15.run (q25.run (q43.run (q46.run i)))) : (ShelfModel.Sample → ℕ)) :) q64 q62 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat s q29) _ q65 :);
                                 have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q5 (q15.run (q25.run (q43.run (q46.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q43.run (q46.run i)))) :)
                                 (@Transfer.Prog.models_empty q46.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q67 (@Transfer.tr_std q46.stage ℕ 1) :);
                                 have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat M 1) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q37 _ (fun i => q5 (q15.run (q25.run (q43.run
                                 (q46.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q43.run (q46.run i)))) + 1 :) (@Transfer.Prog.models_empty q46.stage) q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q70 :);
                                 have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Rung M) _ (fun i => Fin (q5 (q15.run (q25.run (q43.run (q46.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q43.run
                                 (q46.run i)))) + 1) :) q61 q71 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q5 (q15.run (q25.run (q43.run (q46.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q43.run
                                 (q46.run i)))) :) q58 q66 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q5 (q15.run (q25.run (q43.run (q46.run i))))) q129 q63 :); have q131 := (Rep.reidx
                                 (@Rep.reidx _ q18 _ b _ (@Rep.reidx _ q18 _ b q16 q17 q25) q43) q46 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.2 → ρ.1.1.2) q18 _ b _ (fun i => q16 (q25.run (q43.run
                                 (q46.run i)))) q130 q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.1.2 → ρ.1.1.1.2) q18 _ a _ (fun i => q26 (q43.run (q46.run i))) q132 (@Rep.reidx _ q18 _ a _
                                 (@Rep.reidx _ q18 _ a q26 q27 q43) q46) :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q128) _ q133 :); have q135 := (@Transfer.Prog.models_push q46.stage
                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) q118 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                 Type) q4 Transfer.Prog.empty q53) (Rung M)) q54 ((fun i => ⟨⟨PUnit.unit, q2 (q15.run (q25.run (q43.run (q46.run i)))) × ℕ⟩, Fin (q5 (q15.run (q25.run (q43.run (q46.run i)))) * Nat.cast 2 ^ q7 (q15.run
                                 (q25.run (q43.run (q46.run i)))) + 1)⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) ((fun i t ik j d => have m := q5 (q15.run (q25.run (q43.run (q46.run i)))) * 2 ^ t; have k := ik.2;
                                 have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q43.run (q46.run i))) t ik.1, k - l) else (q26 (q43.run (q46.run i)) t ik.1, l) : ((i : ShelfModel.Sample) → ℕ → q2 (q15.run
                                 (q25.run (q43.run (q46.run i)))) × ℕ → Fin (q5 (q15.run (q25.run (q43.run (q46.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q43.run (q46.run i)))) + 1) → Bool → q2 (q15.run (q25.run (q43.run
                                 (q46.run i)))) × ℕ :)) :) q72 q134 :); have q136 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q15) q25) q43) q46 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7
                                 (q15.run (q25.run (q43.run (q46.run i))))) q135 q136 :); have q138 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) =>
                                 { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }) (Tree.Path n (Rung M)) _ p _ (fun i => q44 (q46.run i)) q137 (@Rep.reidx _ _ _ p q44 q45 q46) :); have q139 := (Transfer.Prog.models_push _ (fun ρ =>
                                 ρ.1.2) I _ i _ q47 q59 q48 :); have q210 := (fun (q49 : ShelfModel.Sample → ℕ) (q50 : Rep q46.stage k q49) => have q140 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℕ) _ k _ q49 q139 q50 :);
                                 have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I (fixed ℕ) i k) _ q140 :); have q142 := (@Transfer.Prog.models_push q46.stage
                                 ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) × { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }) (fun ρ => ρ.1.1.1.1.2) q53 (Transfer.Prog.push
                                 ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) (fun ρ => { l // List.length l ≤ ρ.2 }) (Tree.Path n (Rung M)) (Transfer.Prog.push
                                 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) q118
                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q53) (Rung M)) q54) n) p) q55 ((fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run
                                 (q25.run (q43.run (q46.run i)))) × ℕ⟩, Fin (q5 (q15.run (q25.run (q43.run (q46.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q43.run (q46.run i)))) + 1)⟩, fun t ik j d =>
                                 have m := q5 (q15.run (q25.run (q43.run (q46.run i)))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q43.run (q46.run i))) t ik.1, k - l) else (q26
                                 (q43.run (q46.run i)) t ik.1, l)⟩, q7 (q15.run (q25.run (q43.run (q46.run i))))⟩, q44
                                 (q46.run i)⟩ : (ShelfModel.Sample → (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) × { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 })) :) (fun i =>
                                 (q47 i, q49 i)) q138 q141 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@target._proof_1 n q53 (Rung M) q54 p q55) _ q142 :); have q144 := (@Transfer.Prog.models_push q46.stage
                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q53 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I)
                                 (fixed ℕ)) q56 (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q25.run (q43.run (q46.run i))))⟩, ℕ⟩) (fun i => target' (fun t ik j d => have m := q5 (q15.run (q25.run (q43.run (q46.run i)))) * 2 ^ t; have k := ik.2;
                                 have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q43.run (q46.run i))) t ik.1, k - l) else (q26 (q43.run (q46.run i)) t ik.1, l)) (q44 (q46.run i)).val
                                 (q47 i, q49 i) :) q59 q143 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 I (fixed ℕ) q56) _ q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (isnd q56) _
                                 (fun i => (target' (fun t ik j d => have m := q5 (q15.run (q25.run (q43.run (q46.run i)))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q43.run
                                 (q46.run i))) t ik.1, k - l) else (q26 (q43.run (q46.run i)) t ik.1, l)) (q44 (q46.run i)).val (q47 i, q49 i)).2 :) (@Transfer.Prog.models_empty q46.stage) q145 :); have q208 := (fun
                                 (q51 : ShelfModel.Sample → ℕ) (q52 : Rep q46.stage l q51) => have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I (fixed ℕ) i l) _ (@Transfer.Prog.models_push _ _ _ _ _ l _ q51 q139 q52) :);
                                 have q150 := (@Transfer.Prog.models_push q46.stage ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) × { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 })
                                 (fun ρ => ρ.1.1.1.1.2) q53 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) (fun ρ => { l // List.length l ≤ ρ.2 }) (Tree.Path n (Rung M))
                                 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                 ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) q118 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q53) (Rung M)) q54) n) p) q147
                                 ((fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q25.run (q43.run (q46.run i)))) × ℕ⟩, Fin (q5 (q15.run (q25.run (q43.run (q46.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q43.run
                                 (q46.run i)))) + 1)⟩, fun t ik j d => have m := q5 (q15.run (q25.run (q43.run (q46.run i)))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q43.run
                                 (q46.run i))) t ik.1, k - l) else (q26 (q43.run (q46.run i)) t ik.1, l)⟩, q7 (q15.run (q25.run (q43.run (q46.run i))))⟩, q44
                                 (q46.run i)⟩ : (ShelfModel.Sample → (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) × { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 })) :) (fun i =>
                                 (q47 i, q51 i)) q138 q149 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@target._proof_1 n q53 (Rung M) q54 p q147) _ q150 :); have q152 := (@Transfer.Prog.models_push q46.stage
                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q53 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I)
                                 (fixed ℕ)) q148 (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q25.run (q43.run (q46.run i))))⟩, ℕ⟩) (fun i => target' (fun t ik j d => have m := q5 (q15.run (q25.run (q43.run (q46.run i)))) * 2 ^ t; have k := ik.2;
                                 have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q43.run (q46.run i))) t ik.1, k - l) else (q26 (q43.run (q46.run i)) t ik.1, l)) (q44 (q46.run i)).val
                                 (q47 i, q51 i) :) q59 q151 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 I (fixed ℕ) q148) _ q152 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (isnd q148) _
                                 (fun i => (target' (fun t ik j d => have m := q5 (q15.run (q25.run (q43.run (q46.run i)))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q43.run
                                 (q46.run i))) t ik.1, k - l) else (q26 (q43.run (q46.run i)) t ik.1, l)) (q44 (q46.run i)).val (q47 i, q51 i)).2 :) q146 q153 :); have q155 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q154 :);
                                 have q207 := (fun (q156 : Reidx q46.stage) (q157 : (∀ (i : ShelfModel.Sample), (target' (fun t ik j d => have m := q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * 2 ^ t; have k := ik.2;
                                 have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q43.run (q46.run (q156.run i)))) t ik.1, k - l) else (q26 (q43.run (q46.run (q156.run i))) t ik.1, l)) (q44 (q46.run
                                 (q156.run i))).val (q47 (q156.run i), q49 (q156.run i))).2 ≤ (target' (fun t ik j d => have m := q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k
                                 (min m j.val)); if d = true then (q16 (q25.run (q43.run (q46.run (q156.run i)))) t ik.1, k - l) else (q26 (q43.run (q46.run (q156.run i))) t ik.1, l)) (q44 (q46.run (q156.run i))).val (q47 (q156.run i), q51
                                 (q156.run i))).2 :)) => have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q15.run (q25.run (q43.run (q46.run (q156.run i)))))) (@Transfer.Prog.models_empty q156.stage)
                                 (@Rep.reidx _ q4 _ I _ q57 q156) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q160 (@Transfer.tr_std q156.stage Type ℕ) :);
                                 have q162 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => q2 (q15.run (q25.run (q43.run (q46.run
                                 (q156.run i))))) × ℕ) (@Transfer.Prog.models_empty q156.stage) q162 :); have q164 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _
                                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q156.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ n _ q136 q156)) :); have q165 := (Transfer.Prog.models_push _
                                 (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q5 (q15.run (q25.run (q43.run (q46.run (q156.run i)))))) (@Transfer.Prog.models_empty q156.stage) (@Rep.reidx _ _ _ s _ q63 q156) :);
                                 have q166 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ ((fun i => Nat.cast 2 ^ q7 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) : (ShelfModel.Sample → ℕ)) :) q165 q164 :);
                                 have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat s q29) _ q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q5 (q15.run (q25.run
                                 (q43.run (q46.run (q156.run i))))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) :) (@Transfer.Prog.models_empty q156.stage) q167 :); have q169 := (Transfer.Prog.models_push _
                                 (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q168 (@Transfer.tr_std q156.stage ℕ 1) :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat M 1) _ q169 :);
                                 have q171 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q37 _ (fun i => q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q43.run (q46.run
                                 (q156.run i))))) + 1 :) (@Transfer.Prog.models_empty q156.stage) q170 :); have q172 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ =>
                                 Type) q4 _ (Rung M) _ (fun i => Fin (q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) + 1) :) q163 q172 :);
                                 have q174 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q43.run (q46.run
                                 (q156.run i))))) :) q160 q167 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q5 (q15.run (q25.run (q43.run (q46.run (q156.run i)))))) q174 (Rep.reidx q63 q156) :);
                                 have q176 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.2 → ρ.1.1.2) q18 _ b _ (fun i => q16 (q25.run (q43.run (q46.run (q156.run i))))) q175 (Rep.reidx q131 q156) :); have q177 := (Rep.reidx
                                 (@Rep.reidx _ q18 _ a _ (@Rep.reidx _ q18 _ a q26 q27 q43) q46) q156 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.1.2 → ρ.1.1.1.2) q18 _ a _ (fun i => q26 (q43.run (q46.run
                                 (q156.run i)))) q176 q177 :); have q179 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q128) _ q178 :); have q180 := (@Transfer.Prog.models_push q156.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                 (fun ρ => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) q118 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q53) (Rung M)) r ((fun i =>
                                 ⟨⟨PUnit.unit, q2 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) × ℕ⟩, Fin (q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q43.run (q46.run
                                 (q156.run i))))) + 1)⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) ((fun i t ik j d => have m := q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * 2 ^ t; have k := ik.2;
                                 have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q43.run (q46.run (q156.run i)))) t ik.1, k - l) else (q26 (q43.run (q46.run
                                 (q156.run i))) t ik.1, l) : ((i : ShelfModel.Sample) → ℕ → q2 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) × ℕ → Fin (q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * Nat.cast 2 ^ q7
                                 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) + 1) → Bool → q2 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) × ℕ :)) :) q173 q179 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                 (fixed ℕ) _ n _ (fun i => q7 (q15.run (q25.run (q43.run (q46.run (q156.run i)))))) q180 (@Rep.reidx _ _ _ n _ q136 q156) :); have q182 := (Transfer.Prog.models_push _ (fun
                                 (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) => { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }) (Tree.Path n (Rung M)) _ p _ (fun i => q44 (q46.run
                                 (q156.run i))) q181 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q44 q45 q46) q156) :); have q183 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I (fixed ℕ) i k) _
                                 (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ _ _ I _ i _ _ q161 (@Rep.reidx _ I _ i q47 q48 q156)) (@Rep.reidx _ _ _ k q49 q50 q156)) :);
                                 have q184 := (@Transfer.Prog.models_push q156.stage ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) × { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 })
                                 (fun ρ => ρ.1.1.1.1.2) q53 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) (fun ρ => { l // List.length l ≤ ρ.2 }) (Tree.Path n (Rung M))
                                 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                 ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) q118 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q53) (Rung M)) r) n) p) q55
                                 ((fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) × ℕ⟩, Fin (q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q43.run (q46.run
                                 (q156.run i))))) + 1)⟩, fun t ik j d => have m := q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run
                                 (q43.run (q46.run (q156.run i)))) t ik.1, k - l) else (q26 (q43.run (q46.run (q156.run i))) t ik.1, l)⟩, q7 (q15.run (q25.run (q43.run (q46.run (q156.run i)))))⟩, q44 (q46.run
                                 (q156.run i))⟩ : (ShelfModel.Sample → (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) × { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 })) :) (fun i => (q47
                                 (q156.run i), q49 (q156.run i))) q182 q183 :); have q185 := (Transfer.Prog.rep_read _ _ _ _ _ (@target._proof_1 n q53 (Rung M) r p q55) _ q184 :); have q186 := (@Transfer.Prog.models_push q156.stage
                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q53 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I)
                                 (fixed ℕ)) q158 (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q25.run (q43.run (q46.run (q156.run i)))))⟩, ℕ⟩) (fun i => target' (fun t ik j d =>
                                 have m := q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q43.run (q46.run
                                 (q156.run i)))) t ik.1, k - l) else (q26 (q43.run (q46.run (q156.run i))) t ik.1, l)) (q44 (q46.run (q156.run i))).val (q47 (q156.run i), q49 (q156.run i)) :) q161 q185 :);
                                 have q187 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 I (fixed ℕ) q158) _ q186 :); have q188 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q159 _ (fun i => (target' (fun t ik j d =>
                                 have m := q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q43.run (q46.run
                                 (q156.run i)))) t ik.1, k - l) else (q26 (q43.run (q46.run (q156.run i))) t ik.1, l)) (q44 (q46.run (q156.run i))).val (q47 (q156.run i), q49 (q156.run i))).2 :)
                                 (@Transfer.Prog.models_empty q156.stage) q187 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q5 (q15.run (q25.run (q43.run (q46.run (q156.run i)))))) q188
                                 (Rep.reidx q63 q156) :); have q190 := (Transfer.Prog.rep_read _ _ _ _ _ (tick._proof_1 s q159) _ q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (tick s q159) _ ((fun i =>
                                 Nat.cast (target' (fun t ik j d => have m := q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run
                                 (q43.run (q46.run (q156.run i)))) t ik.1, k - l) else (q26 (q43.run (q46.run (q156.run i))) t ik.1, l)) (q44 (q46.run (q156.run i))).val (q47 (q156.run i), q49 (q156.run i))).2 / Nat.cast (q5 (q15.run
                                 (q25.run (q43.run (q46.run (q156.run i)))))) : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q156.stage) q190 :); have q194 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I (fixed ℕ) i l) _
                                 (@Transfer.Prog.models_push _ _ _ _ _ l _ _ (@Transfer.Prog.models_push _ _ _ I _ i _ _ q161 (@Rep.reidx _ I _ i q47 q48 q156)) (@Rep.reidx _ _ _ l q51 q52 q156)) :);
                                 have q195 := (@Transfer.Prog.models_push q156.stage ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) × { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 })
                                 (fun ρ => ρ.1.1.1.1.2) q53 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) (fun ρ => { l // List.length l ≤ ρ.2 }) (Tree.Path n (Rung M))
                                 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                 ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) q118 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q53) (Rung M)) r) n) p) q147
                                 ((fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) × ℕ⟩, Fin (q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q43.run (q46.run
                                 (q156.run i))))) + 1)⟩, fun t ik j d => have m := q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run
                                 (q43.run (q46.run (q156.run i)))) t ik.1, k - l) else (q26 (q43.run (q46.run (q156.run i))) t ik.1, l)⟩, q7 (q15.run (q25.run (q43.run (q46.run (q156.run i)))))⟩, q44 (q46.run
                                 (q156.run i))⟩ : (ShelfModel.Sample → (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) × { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 })) :) (fun i => (q47
                                 (q156.run i), q51 (q156.run i))) q182 q194 :); have q196 := (Transfer.Prog.rep_read _ _ _ _ _ (@target._proof_1 n q53 (Rung M) r p q147) _ q195 :); have q197 := (@Transfer.Prog.models_push q156.stage
                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q53 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I)
                                 (fixed ℕ)) q192 (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q25.run (q43.run (q46.run (q156.run i)))))⟩, ℕ⟩) (fun i => target' (fun t ik j d =>
                                 have m := q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q43.run (q46.run
                                 (q156.run i)))) t ik.1, k - l) else (q26 (q43.run (q46.run (q156.run i))) t ik.1, l)) (q44 (q46.run (q156.run i))).val (q47 (q156.run i), q51 (q156.run i)) :) q161 q196 :);
                                 have q198 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 I (fixed ℕ) q192) _ q197 :); have q199 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q193 _ (fun i => (target' (fun t ik j d =>
                                 have m := q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q43.run (q46.run
                                 (q156.run i)))) t ik.1, k - l) else (q26 (q43.run (q46.run (q156.run i))) t ik.1, l)) (q44 (q46.run (q156.run i))).val (q47 (q156.run i), q51 (q156.run i))).2 :)
                                 (@Transfer.Prog.models_empty q156.stage) q198 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q5 (q15.run (q25.run (q43.run (q46.run (q156.run i)))))) q199
                                 (Rep.reidx q63 q156) :); have q201 := (Transfer.Prog.rep_read _ _ _ _ _ (tick._proof_1 s q193) _ q200 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (tick s q193) _ ((fun i =>
                                 Nat.cast (target' (fun t ik j d => have m := q5 (q15.run (q25.run (q43.run (q46.run (q156.run i))))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run
                                 (q43.run (q46.run (q156.run i)))) t ik.1, k - l) else (q26 (q43.run (q46.run (q156.run i))) t ik.1, l)) (q44 (q46.run (q156.run i))).val (q47 (q156.run i), q51 (q156.run i))).2 / Nat.cast (q5 (q15.run
                                 (q25.run (q43.run (q46.run (q156.run i)))))) : (ShelfModel.Sample → ℝ)) :) q191 q201 :); have q203 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q202 :); have q205 := (fun
                                 (q204 : ShelfModel.Sample) => @q0 _ _ _ _ _ _ _ _ _ (q157 q204) :); (Transfer.doneBase q156.stage _ (Transfer.finish _ _ q203 q205) :) :); (Transfer.dischargeProof _ _ _ g _ q155 q207 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46.stage Type ℕ) q208 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46.stage Type ℕ) q210 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
                                 (Rep.reidx (Rep.reidx q3 q15) q25) q43) q212 :) :); (Transfer.discharge _ _ (Tree.Path n (Rung M)) _ _ q42 q214 :) :); (Transfer.discharge _ _ q18 _ _ q24 q216 :) :);
                                 (Transfer.discharge _ _ q18 _ _ q14 q217 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q218 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q220 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q222 :)
                               exact Transfer.doneClose _ _ q224); rename_i qc2 qc1 qc0; clear I run n w a b X lX bX s light kind m M sp m0 bound qc2 this U lU r A prop i k l h p qc1 e g qc0; intro I s n b a p i k l g); gcongr
    · apply game_full _ _ _ lU _ (min_le_right ..)
      intro p _; unfold U
      apply (bX _).low
      rw [(prop p i 0 0 le_rfl).2.2 rfl]
      (suffices q0 : ∀ (s : ℕ), HDiv.hDiv (α := ℝ) (Nat.cast (OfNat.ofNat (nat_lit 0))) (Nat.cast s) ≤ OfNat.ofNat (nat_lit 0) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _ (tick._proof_1 s 0) _ (@Transfer.Prog.models_push q1 _ _ _ _ s _ q2
            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (tick s 0) _ (fun i =>
            Nat.cast 0 / Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q5 (@Transfer.tr_std q1 ℝ 0) :); have q7 := (Transfer.Prog.tr_readProp _
            (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q9 := (Transfer.finish _ _ q7 (fun (q8 : ShelfModel.Sample) => q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
          exact Transfer.doneClose _ _ q12); rename_i qc1 qc0; clear s light kind m M sp m0 bound qc1 this U lU r A prop p qc0; intro s); simp
  let Y t i := (mk t i).flag M
  have y t i : Shows (m t) (A t i) (Y t i) := (mk t i).shows M (bound _)
  refine ⟨Y,by (rename_i p4_1; exact fun I_1 => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_flag J_1) (legal_auto V J_1)) (legal_auto M J_1))
                  (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                  (fixed ℕ) Transfer.Prog.empty s) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto
                  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty 2) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
                  (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) (legal_auto n J_1)))))))) (plot_fun
                  fun J_2 r_3 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_game J_2) (legal_auto V J_2)) (legal_auto n J_2)) (legal_auto (ProdObj I (fixed ℕ)) J_2))
                  (legal_auto (Rung M) J_2)) (plot_proof fun i => this)) (plot_proof fun i => p4_1)) (legal_auto r J_2)) (lU J_2)) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2)
                  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_2 J_2)
                  (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (legal_auto n J_2)))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ =>
                  (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
                  ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed ℕ)) J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                  (legal_ieval_const r_3 J_2) (plot_id J_2)))) a_2)))) (plot_proof fun i => mk (x (ieval r_2 i)) (x_1 i))) (plot_proof fun i => p4_1)),fun t i => (y t i).within,?_,?_,?_⟩
  · intro g hx t i
    apply (y t i).holds
    intro k; apply game_stable _ _ _ lU
    intro q; exact hx _ _
  · intro i
    have u := y 0 i
    rw [m0] at u
    have h k : A 0 i k = (X i).cut (tick s k) := by
      unfold A; rw [min_eq_left (by (suffices q0 : ∀ (n : ℕ), 0 ≤ n from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q11 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                          have q9 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                          ρ.1.2 ≤ ρ.2) _ _ q5 :); have q8 := (Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                                        exact Transfer.doneClose _ _ q11); rename_i qc0; clear n w light kind m M m0 bound qc0 this r A prop mk Y y u; intro n); omega),game_zero n r U lU]; simp [U]
    have l := u.round (bX i) h
    rcases kind with rfl|⟨rfl,ne⟩
    · constructor
      · (set_option backward.isDefEq.respectTransparency false in
         let q2 := Flag.d (Y 0 i) (X i) ^ 2
         let q3 : (Hy ℝ) := hnatCast (Clock.q c)
         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
         let q7 := Tropic.Step.one q6
         have q10 := fun (q8 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
         let q11 : (Hy ℝ) := hnatCast (Clock.S c)
         have q12 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (Scale.v G) q7) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
         let q13 := Scale.R.val (Scale.res G q3)
         let q14 := q3 - q13
         let q15 := Tropic.Step.cost q6 q13
         let q16 := Scale.R.val (Flag.d (Y 0 i) (X i)) ^ 2
         let q17 : (Hy ℝ) := hnatCast (Clock.M c)
         let q18 := q17⁻¹
         let q19 := Scale.res G q18 ^ 2
         let q20 := Scale.R.val q19 * Scale.R.val (dim V)
         let q21 := Tropic.Op.sub q6 q16 q20
         let q22 := Scale.R.val (Scale.res G q18)
         let q23 := q18 - q22
         let q24 := Tropic.Step.cost q6 q17
         let q25 : (Tropic.Basis q6) := { base := 27, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q14) fun h => q7) (Tropic.fork q6 2 (fun h => q3) (Tropic.fork q6 3 (fun h => Scale.v G) fun h =>
                                            Tropic.Step.cost q6 (Scale.v G)))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q3) fun h => q13) (Tropic.fork q6 7 (fun h => q15) (Tropic.fork q6 8 (fun h => q21) fun h =>
                                            q20)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q16) fun h => q23) (Tropic.fork q6 12 (fun h => q22) (Tropic.fork q6 13 (fun h => q22 ^ 2) fun h => Scale.R.val
           (dim V)))) (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h => q18) fun h => q17) (Tropic.fork q6 17 (fun h => q24) (Tropic.fork q6 18 (fun h => q11) fun h => Tropic.Step.cost q6 q11)))) }
         have q26 := Tropic.spot_intro q6 q25 3 (Scale.v G) 27 rfl rfl
         have q27 := Tropic.spot_intro q6 q25 4 (Tropic.Step.cost q6 (Scale.v G)) 27 rfl rfl
         have q28 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q3 (Scale.v G))
         let q29 := Tropic.Step.two q6
         have q30 := Tropic.Mag.weak _ _ _ q29 _ _ q26 _ _ q27 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q12) q28
         have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 4 _ 27 rfl rfl) (@Tropic.Mag.rightMark q6 _ q3 _ (@Tropic.Mag.rootMark q6 _))) _ q30
         have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 27 rfl rfl))) _ q31
         have q33 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (Scale.v G) q7) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
         have q34 := Tropic.checked q6 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.plus
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
         have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) _ _ q26 q33 q10 _ q32 q34
         have q36 := Tropic.spot_intro q6 q25 5 (Tropic.Step.cost q6 q3) 27 rfl rfl
         have q37 := @Iff.mp _ (¬Tropic.Cmp q6 q29 q3 q7) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
         have q38 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q25 2 q3 27 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q37) q28
         have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q25 _ q3 _ (@Tropic.spot_intro q6 q25 5 _ 27 rfl rfl) (@Tropic.Mag.leftMark q6 _ q3 _ (@Tropic.Mag.rootMark q6 _))) _ q38
         have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q25 _ _ (@Tropic.Mag.ofOne q6 q25 _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl))) _ q39
         have q43 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 2 q3 27 rfl rfl) q4 q10 _ q40
           (@Tropic.checked q6 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q41) :)
         have q44 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q43)
         have q45 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q14) (@Iff.refl _) q44
         have q49 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q6 q25 _ (@Tropic.Lin.radd q6 q25 q14 _ (Tropic.spot_intro q6 q25 0 q14 27 rfl rfl) q13 _ (Tropic.spot_intro q6 q25 6 q13 27 rfl rfl) q3 _
           (Tropic.spot_intro q6 q25 2 q3 27 rfl rfl) (@Tropic.Op.subRow q6 q3 q13)))
         have q55 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl)
         have q56 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q55)
         have q59 := fun (q57 : Tropic.Good q6 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q57)
         let q70 := Tropic.Mag.join q6 q11 q3
         have q72 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q70)
         have q81 := @Iff.mp (Scale.R.val q2 ≤ Scale.R.val (q19 * dim V)) (Tropic.Good q6 true true q21) (Tropic.Op.leSub q6 q16 q20) (@Iff.mp _ _ (@RTrop.le G q2 _) l)
         have q82 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q25 8 q21 27 rfl rfl) q81
         have q95 := Tropic.spot_intro q6 q25 14 (Scale.R.val (dim V)) 27 rfl rfl
         have q99 := @Iff.mp _ (Tropic.Cmp q6 q13 (Scale.R.val (dim V)) q7) (@RTrop.grow G (Clock.d c) (dim V) 1) vol
         have q101 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q17 q7) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
         have q102 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q25 16 q17 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 15 q18 27 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q101)
         have q103 := Tropic.Mag.ofUnit _ _ q70 _ (Tropic.Mag.negUnit _ _ _ q102)
         have q105 := Tropic.Mag.strong _ _ q70 _ _ _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 16 q17 27 rfl rfl) q101 q10
         have q108 := Tropic.Lin.ofZero _ _ false q22 _ (@Tropic.Lin.rzNeg q6 q25 _ (@Tropic.Lin.radd q6 q25 q23 _ (@Tropic.spot_intro q6 q25 11 q23 27 rfl rfl) q22 _ (Tropic.spot_intro q6 q25 12 q22 27 rfl rfl) q18 _
           (Tropic.spot_intro q6 q25 15 q18 27 rfl rfl) (@Tropic.Op.subRow q6 q18 q22)))
         have q112 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q25 17 q24 27 rfl rfl)
         have q114 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q55)
         have q115 := Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.cost_lb q6 q17) (Tropic.Step.cmp_z _ _ _ _ q101)
         have q119 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q25 16 q17 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 17 q24 27 rfl rfl) (Tropic.Step.cost_lb q6 q17) (Tropic.Step.cmp_z _ _ _ _ q101) (Tropic.Mag.twoMark q6 q11)
         have q120 := Tropic.Mag.ofUnit _ _ q11 _ q55
         have q123 := fun (q113 : Tropic.Cmp q6 q29 q24 q7) => have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q25 17 q24 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) q113 q115 (Tropic.Mag.twoMark q6 q11) :);
           have q117 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q25 17 q24 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q114 _ q116) (@Tropic.checked q6 q25 _ 27 rfl rfl) :); have q118 := (Tropic.Mag.marked _ _ _ _ _
           (Tropic.spot_intro q6 q25 17 q24 27 rfl rfl) q117 :); have q121 := (Tropic.Mag.plus _ _ _ _ q118 _ q119 :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) _ _
           (Tropic.spot_intro q6 q25 16 q17 27 rfl rfl) q101 q10 _ (Tropic.Mag.plus _ _ _ _ q120 _ q121) (@Tropic.checked q6 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q122 :)
         have q124 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q25 17 q24 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 16 q17 27 rfl rfl) (Tropic.Step.cost_ub _ _ q123) q115 (Tropic.Mag.twoMark q6 (Scale.v G))
         have q125 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q25 _ _ (@Tropic.Mag.ofUnit q6 q25 _ _ q55) _ (@Tropic.Mag.ofUnit q6 q25 _ _ (Tropic.Mag.negUnit _ _ _ q102))) _ (Tropic.Mag.plus _ _ _ _ q112 _ q124)
         have q127 := fun (q111 : ¬Tropic.Cmp q6 (Scale.v G) q18 q7) => have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 15 q18 27 rfl rfl) q111 q10 _ q125
           (@Tropic.checked q6 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q126 :)
         have q128 := Tropic.Op.impApp _ _ (@Scale.res_approx G q18) (Classical.byContradiction q127)
         have q129 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q23) (@Iff.refl _) q128
         have q130 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q55)
         have q150 := Tropic.spot_intro q6 q25 19 (Tropic.Step.cost q6 q11) 27 rfl rfl
         have q151 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q70)
         have q152 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q11 q7) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
         have q153 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q25 18 q11 27 rfl rfl) _ _ q150 (Tropic.Step.cost_lb q6 q11) (Tropic.Step.cmp_z _ _ _ _ q152) (Tropic.Mag.twoMark q6 q70)
         have q154 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q150 q151) _ q153
         have q155 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q70 _ q55) _ q154
         have q156 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 18 q11 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))) q10 _ q155
           (@Tropic.checked q6 q25 _ 27 rfl rfl)
         have q173 := fun (q171 : Tropic.Good q6 true true q3) => have q172 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (Clock.q c)) q171 :); (Tropic.Step.cmp_z _ _ _ _ q37 q172 :)
         have q179 := fun (q1 : ¬Much (Clock.d c) q2 1) => have q52 := (fun (q51 : ¬Grow (Clock.d c) 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q51) :); have q53 := (@Iff.mp _ (Tropic.Cmp q6 q13 q7 q16) (@RTrop.grow G (Clock.d c) 1 q2)
           (Classical.byContradiction q52) :); have q87 := (fun (q85 : Tropic.Good q6 true true q16) => have q86 := (Tropic.Step.sign_zero _ _ (@Tropic.Step.pow_even q6 _ q16 1 rfl) q85 :); (Tropic.Step.cmp_link _ _ _ _ q53 q10 q86 :) :);
           have q89 := (fun (q79 : ¬Tropic.Promo q6 true q16 q20) => have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q25 9 q20 27 rfl rfl) q79 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 27 9))) q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q25 _ q16 _ (@Tropic.Lin.radd q6 q25 q21 _
           (@Tropic.spot_intro q6 q25 8 q21 27 rfl rfl) q20 _ (@Tropic.spot_intro q6 q25 9 q20 27 rfl rfl) q16 _ (Tropic.spot_intro q6 q25 10 q16 27 rfl rfl) (@Tropic.Op.subRow q6 q16 q20))) _ q83 :); (Tropic.Lin.finish q6 q25 true q16 true
           (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro q6 q25 10 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) q84 0 (@Tropic.checked q6 q25 _ 27 rfl rfl) q87 :) :);
           have q90 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q89) :); have q92 := (fun (q78 : Tropic.Good q6 false false q22) => Tropic.Step.cmp_link _ q29 _ _ q90 (Tropic.Step.cmp_link _ _ _ _ q53 q10)
           (@Tropic.Step.prod_left q6 _ _ q20 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q22 _ 1 rfl) q78)) :); have q93 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q25 12 q22 27 rfl rfl) _ _
           (@Tropic.spot_intro q6 q25 13 _ 27 rfl rfl) _ rfl q92 :); have q94 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q70 _ q93) _ (@Tropic.Mag.ofUnit q6 q25 q70 _ (@Tropic.Mag.ofMul q6 q25 _ _
           (@Tropic.spot_intro q6 q25 13 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 14 _ 27 rfl rfl) q20 _ (Tropic.spot_intro q6 q25 9 q20 27 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q29 q16 q20 q90
           (Tropic.Step.cmp_link _ _ _ _ q53 q10)))) :); have q98 := (fun (q96 : Tropic.Good q6 false false (Scale.R.val (dim V))) => Tropic.Step.cmp_link _ q29 _ _ q90 (Tropic.Step.cmp_link _ _ _ _ q53 q10)
           (@Tropic.Step.prod_right q6 _ _ q20 rfl q96) :); have q106 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q25 10 q16 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 9 q20 27 rfl rfl) q90 (Tropic.Step.cmp_link _ _ _ _ q53 q10)
           (Tropic.Mag.twoMark q6 q70) :); have q135 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.ofMul q6 q25 _ _ (@Tropic.spot_intro q6 q25 13 _ 27 rfl rfl) _ _ q95 q20 _ (Tropic.spot_intro q6 q25 9 q20 27 rfl rfl) rfl
           (@Tropic.Step.cmp_link q6 q29 q16 q20 q90 (Tropic.Step.cmp_link _ _ _ _ q53 q10))) :); have q136 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q93 :); have q166 := (fun (q47 : Tropic.Promo q6 true q3 q13) =>
           have q64 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q47) (Tropic.Step.cmp_z _ _ _ _ q37) :); have q65 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q25 6 q13 27 rfl rfl) _ _
           (Tropic.spot_intro q6 q25 7 q15 27 rfl rfl) (Tropic.Step.cost_lb q6 q13) q64 (Tropic.Mag.rootMark q6 q29) :); have q66 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q25 2 q3 27 rfl rfl) _ _
           (Tropic.spot_intro q6 q25 6 q13 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q47) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.rootMark q6 q29) :); have q69 := (fun (q54 : Tropic.Cmp q6 q29 q15 q7) =>
           have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q25 7 q15 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) q54 q59 (Tropic.Mag.rootMark q6 q29) :); have q61 := (Tropic.Mag.forceMark _ _ _ _ _
           (Tropic.spot_intro q6 q25 7 q15 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q56 _ q60) (@Tropic.checked q6 q25 _ 27 rfl rfl) :); have q62 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q25 7 q15 27 rfl rfl) q61 :);
           have q63 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q55) _ q62 :); have q67 := (Tropic.Mag.plus _ _ _ _ q63 _ (Tropic.Mag.plus _ _ _ _ q65 _ q66) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 2 q3 27 rfl rfl) q37 q10 _ q67 (@Tropic.checked q6 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :); have q71 := (Tropic.Mag.weak _ _ _ q29 _ _
           (Tropic.spot_intro q6 q25 7 q15 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 6 q13 27 rfl rfl) (Tropic.Step.cost_ub _ _ q69) q59 (Tropic.Mag.twoMark q6 q70) :); have q73 := (Tropic.Mag.plus _ _ _ _ q71 _
           (Tropic.Mag.marked _ _ _ _ _ q36 q72) :); have q131 := (Tropic.Mag.plus _ _ _ _ q130 _ (@Tropic.Mag.plus q6 q25 _ _ (@Tropic.Mag.weak q6 q25 _ q29 q15 _ (Tropic.spot_intro q6 q25 7 q15 27 rfl rfl) q13 _
           (Tropic.spot_intro q6 q25 6 q13 27 rfl rfl) (Tropic.Step.cost_ub _ _ q69) q59 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q25 _ _ q13 _ (Tropic.spot_intro q6 q25 6 q13 27 rfl rfl) q7 _
           (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) (@Scale.R.mod G _) q64 (@Tropic.Mag.rootMark q6 _))) :); have q132 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q25 7 q15 27 rfl rfl) _ q131
           (@Tropic.checked q6 q25 _ 27 rfl rfl) :); have q133 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 10 q16 27 rfl rfl) q53 q10 q132 :);
           have q134 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q130 2) _ q133 :); have q137 := (Tropic.Mag.plus _ _ _ _ q134 _ (Tropic.Mag.plus _ _ _ _ q136 _ q135) :); have q140 := (fun (q110 : Tropic.Cmp q6 q29 q22 q23) =>
           have q138 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q25 _ _ (@Tropic.Mag.weak q6 q25 _ q13 _ _ q95 q7 _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) q99 q98 q132) _ (@Tropic.Mag.strong q6 q25 _ _ q23 _
           (Tropic.spot_intro q6 q25 11 q23 27 rfl rfl) q7 _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) q129 (Tropic.Step.cmp_link _ _ _ _ q110 q92))) _ (@Tropic.Mag.plus q6 q25 _ _ (@Tropic.Mag.weak q6 q25 _ q29 q16 _
           (Tropic.spot_intro q6 q25 10 q16 27 rfl rfl) q20 _ (Tropic.spot_intro q6 q25 9 q20 27 rfl rfl) q90 (Tropic.Step.cmp_link _ _ _ _ q53 q10) (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.times q6 q25 _ _
           (@Tropic.Mag.weak q6 q25 _ q29 q22 _ (Tropic.spot_intro q6 q25 12 q22 27 rfl rfl) q23 _ (Tropic.spot_intro q6 q25 11 q23 27 rfl rfl) q110 q92 (Tropic.Mag.twoMark q6 (Scale.v G))) 2)) :);
           have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 11 q23 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) q129 (Tropic.Step.cmp_link _ _ _ _ q110 q92) _ (Tropic.Mag.plus _ _ _ _ q137 _ q138)
           (@Tropic.checked q6 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q139 :) :); have q141 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q25 11 q23 27 rfl rfl) q140 :); have q144 := (fun
           (q107 : ¬Tropic.Cmp q6 q29 q22 q18) => have q109 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q25 15 q18 27 rfl rfl) q107 :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 27 15))) q109 (Tropic.Pack.spot (Nat.pow 27 11)) q141 :); (Tropic.Lin.finish q6 q25 false q22 true (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.spot_intro q6 q25 12 q22 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 27 15))) (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q142) 0 (@Tropic.checked q6 q25 _ 27 rfl rfl) q92 :) :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro q6 q25 12 q22 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 15 q18 27 rfl rfl) (Classical.byContradiction q144) q92 (Tropic.Mag.twoMark q6 q70) :); have q146 := (Tropic.Mag.plus _ _ _ _ q106 _
           (Tropic.Mag.times _ _ _ _ q145 2) :); have q158 := (fun (q50 : Tropic.Cmp q6 q29 q13 q3) => have q74 := (Tropic.Mag.plus _ _ _ _ q73 _ (@Tropic.Mag.plus q6 q25 q70 _ (@Tropic.Mag.weak q6 q25 q70 q29 q3 _
           (Tropic.spot_intro q6 q25 2 q3 27 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q6 q70)) _ (@Tropic.Mag.weak q6 q25 q70 q29 q13 _ (Tropic.spot_intro q6 q25 6 q13 27 rfl rfl) q3 _
           (Tropic.spot_intro q6 q25 2 q3 27 rfl rfl) q50 q64 (Tropic.Mag.twoMark q6 q70))) :); have q75 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q25 7 q15 27 rfl rfl) _ q74 (@Tropic.checked q6 q25 _ 27 rfl rfl) :);
           have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 10 q16 27 rfl rfl) q53 q10 q75 :); have q77 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q25 _ _
           (@Tropic.Mag.ofUnit q6 q25 _ _ (@Tropic.Mag.ofOne q6 q25 _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl))) 2) _ q76 :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ q95 _ _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) q99 q98 q75 :);
           have q104 := (Tropic.Mag.plus _ _ _ _ q100 _ (Tropic.Mag.times _ _ _ _ q103 2) :); have q147 := (Tropic.Mag.plus _ _ _ _ q104 _ (Tropic.Mag.plus _ _ _ _ q105 _ q146) :); have q148 := (Tropic.Mag.plus _ _ _ _
           (Tropic.Mag.plus _ _ _ _ q77 _ q94) _ q147 :); have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q25 16 q17 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
           (@Clock.M_trigger G c))) q10 _ q148 (@Tropic.checked q6 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q149 q156) :) :); have q159 := (Tropic.Lin.ofSmall _ _ true _ true _ _
           (Tropic.spot_intro q6 q25 2 q3 27 rfl rfl) q158 :); have q163 := (fun (q48 : ¬Tropic.Promo q6 false q13 q14) => have q160 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q14 27 rfl rfl) q48 :);
           have q161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) q159 (Tropic.Pack.spot (Nat.pow 27 0)) q160 :); (Tropic.Lin.finish q6 q25 true q13 true (Tropic.Pack.spot (Nat.pow 27 6))
           (Tropic.spot_intro q6 q25 6 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q161) 0 (@Tropic.checked q6 q25 _ 27 rfl rfl)
           (Tropic.Step.promo_sign _ _ _ _ q47) :) :); have q164 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q163) :); have q165 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q14 27 rfl rfl) _ _
           (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) q45 (Tropic.Step.cmp_link _ q29 _ _ q164 q64) _ (@Tropic.Mag.plus q6 q25 _ _ (@Tropic.Mag.plus q6 q25 _ _ q130 _ (@Tropic.Mag.scaleLB q6 q25 _ q13 _
           (Tropic.spot_intro q6 q25 7 q15 27 rfl rfl))) _ (@Tropic.Mag.plus q6 q25 _ _ (@Tropic.Mag.weak q6 q25 _ q29 q15 _ (Tropic.spot_intro q6 q25 7 q15 27 rfl rfl) q13 _ (Tropic.spot_intro q6 q25 6 q13 27 rfl rfl)
           (Tropic.Step.cost_ub _ _ q69) q59 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q25 _ q29 q13 _ (Tropic.spot_intro q6 q25 6 q13 27 rfl rfl) q14 _ (Tropic.spot_intro q6 q25 0 q14 27 rfl rfl) q164 q64
           (Tropic.Mag.twoMark q6 (Scale.v G))))) (@Tropic.checked q6 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q165 :) :); have q167 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q25 6 q13 27 rfl rfl) q166 :);
           have q175 := (fun (q46 : ¬Tropic.Promo q6 true q3 q14) => have q168 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q14 27 rfl rfl) q46 :); have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 27 6))) q167 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q168 :); have q170 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q25 _ q3 _ (@Tropic.Lin.radd q6 q25 q14 _
           (@Tropic.spot_intro q6 q25 0 q14 27 rfl rfl) q13 _ (@Tropic.spot_intro q6 q25 6 q13 27 rfl rfl) q3 _ (Tropic.spot_intro q6 q25 2 q3 27 rfl rfl) (@Tropic.Op.subRow q6 q3 q13))) _ q169 :); (Tropic.Lin.finish q6 q25 true q3 true
           (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q6 q25 2 q3 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) q170 0 (@Tropic.checked q6 q25 _ 27 rfl rfl) q173 :) :);
           have q176 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q175) :); have q177 := (Tropic.Step.cmp_link _ q29 _ _ q176 (Tropic.Step.cmp_z _ _ _ _ q37) :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) q45 q177 _ (@Tropic.Mag.plus q6 q25 _ _ (@Tropic.Mag.strong q6 q25 _ q29 q7 _ (Tropic.spot_intro q6 q25 1 q7 27 rfl rfl) q3 _
           (Tropic.spot_intro q6 q25 2 q3 27 rfl rfl) q37 q10) _ (@Tropic.Mag.weak q6 q25 _ q29 q3 _ (Tropic.spot_intro q6 q25 2 q3 27 rfl rfl) q14 _ (Tropic.spot_intro q6 q25 0 q14 27 rfl rfl) q176 (Tropic.Step.cmp_z _ _ _ _ q37)
           (Tropic.Mag.twoMark q6 (Scale.v G)))) (@Tropic.checked q6 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q178 :)
         exact Classical.byContradiction q179)
      intro; (set_option backward.isDefEq.respectTransparency false in
              let q2 : (Hy ℝ) := hnatCast (Clock.S c)
              let q3 := Scale.res G q2
              let q4 := Flag.d (Y 0 i) (X i) ^ 2
              have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
              let q8 := Tropic.Step.one q7
              have q11 := fun (q9 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
              let q12 : (Hy ℝ) := hnatCast (Clock.q c)
              have q13 := @Iff.mp _ (¬Tropic.Cmp q7 q12 (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
              let q14 := Scale.R.val q3
              let q15 := q2 - q14
              let q16 := Tropic.Step.cost q7 q14
              let q17 := Scale.R.val (Scale.res G q12)
              let q18 := Tropic.Step.cost q7 q17
              let q19 : (Hy ℝ) := hnatCast (Clock.M c)
              let q20 := Scale.R.val (Flag.d (Y 0 i) (X i)) ^ 2
              let q21 := q19⁻¹
              let q22 := Scale.R.val (Scale.res G q21)
              let q23 := Scale.res G q21 ^ 2
              let q24 := Scale.R.val q23 * Scale.R.val (dim V)
              let q25 := Tropic.Op.sub q7 q20 q24
              let q26 := q12 - q17
              let q27 := q21 - q22
              let q28 := Tropic.Step.cost q7 q19
              let q29 : (Tropic.Basis q7) := { base := 27, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q15) fun h => q8) (Tropic.fork q7 2 (fun h => q16) (Tropic.fork q7 3 (fun h => q14) fun h =>
                                                 Scale.v G))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 (Scale.v G)) (Tropic.fork q7 6 (fun h => q2) fun h => Tropic.Step.cost q7 q2)) (Tropic.fork q7 8 (fun h => q18)
                                                 (Tropic.fork q7 9 (fun h => q12) fun h => q17)))) (Tropic.fork q7 16 (Tropic.fork q7 13 (Tropic.fork q7 11 (fun h => Tropic.Step.cost q7 q12) (Tropic.fork q7 12 (fun h => q19) fun h => q20))
                (Tropic.fork q7 14 (fun h => q22) (Tropic.fork q7 15 (fun h => q22 ^ 2) fun h => Scale.R.val (dim V)))) (Tropic.fork q7 19 (Tropic.fork q7 17 (fun h => q24) (Tropic.fork q7 18 (fun h => q21) fun h => q25)) (Tropic.fork q7 20
                (fun h => q26) (Tropic.fork q7 21 (fun h => q27) fun h => q28)))) }
              have q30 := Tropic.spot_intro q7 q29 4 (Scale.v G) 27 rfl rfl
              have q31 := Tropic.spot_intro q7 q29 5 (Tropic.Step.cost q7 (Scale.v G)) 27 rfl rfl
              have q32 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q2 (Scale.v G))
              let q33 := Tropic.Step.two q7
              have q34 := Tropic.Mag.weak _ _ _ q33 _ _ q30 _ _ q31 (Tropic.Step.cost_lb q7 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q13) q32
              have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 5 _ 27 rfl rfl) (@Tropic.Mag.rightMark q7 _ q2 _ (@Tropic.Mag.rootMark q7 _))) _ q34
              have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q8 27 rfl rfl))) _ q35
              have q37 := @Iff.mp _ (¬Tropic.Cmp q7 q2 (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
              have q38 := Tropic.checked q7 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1))
                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))) 27 rfl rfl
              have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) _ _ q30 q37 q11 _ q36 q38
              have q40 := Tropic.spot_intro q7 q29 7 (Tropic.Step.cost q7 q2) 27 rfl rfl
              have q41 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q2 q8) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
              have q42 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q7 q2) (Tropic.Step.cmp_z _ _ _ _ q41) q32
              have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q29 _ q2 _ (@Tropic.spot_intro q7 q29 7 _ 27 rfl rfl) (@Tropic.Mag.leftMark q7 _ q2 _ (@Tropic.Mag.rootMark q7 _))) _ q42
              have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q29 _ _ (@Tropic.Mag.ofOne q7 q29 _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl))) _ q43
              have q47 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) => have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) q5 q11 _ q44
                (@Tropic.checked q7 q29 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q45) :)
              have q48 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q47)
              have q49 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q15) (@Iff.refl _) q48
              have q51 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q7 q29 _ (@Tropic.Lin.radd q7 q29 q15 _ (@Tropic.spot_intro q7 q29 0 q15 27 rfl rfl) q14 _ (Tropic.spot_intro q7 q29 3 q14 27 rfl rfl) q2 _
                (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) (@Tropic.Op.subRow q7 q2 q14)))
              let q54 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q12 q2) (Scale.v G)
              have q55 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q54)
              have q56 := Tropic.Mag.marked _ _ _ _ _ q40 (Tropic.Mag.rightMark _ _ _ _ q55)
              have q57 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q7 q2) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q7 q54)
              have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q29 _ _ (@Tropic.Mag.ofOne q7 q29 _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q56 _ q57)
              have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) q41 q11 _ q58 (@Tropic.checked q7 q29 _ 27 rfl rfl)
              have q60 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl)
              have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q54 _ q60) _ (@Tropic.Mag.plus q7 q29 q54 _ (@Tropic.Mag.marked q7 q29 q54 _ _ q31 (@Tropic.Mag.rightMark q7 q54 _ _ (Tropic.Mag.rootMark q7 q54))) _
                (@Tropic.Mag.weak q7 q29 q54 q33 _ _ q30 _ _ q31 (Tropic.Step.cost_lb q7 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.twoMark q7 q54)))
              have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) _ _ q30 q37 q11 _ q61 q38
              have q63 := Tropic.spot_intro q7 q29 11 (Tropic.Step.cost q7 q12) 27 rfl rfl
              have q64 := Tropic.Mag.marked _ _ _ _ _ q63 (Tropic.Mag.leftMark _ _ _ _ q55)
              have q65 := @Iff.mp _ (¬Tropic.Cmp q7 q33 q12 q8) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
              have q66 := Tropic.Mag.weak q7 q29 q54 q33 q12 (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro q7 q29 9 q12 27 rfl rfl) (Tropic.Step.cost q7 q12) (Tropic.Pack.spot (Nat.pow 27 11)) q63 (Tropic.Step.cost_lb q7 q12)
                (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q7 q54)
              have q67 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q54 _ q60) _ (Tropic.Mag.plus _ _ _ _ q64 _ q66)
              have q70 := fun (q53 : ¬Tropic.Cmp q7 (Scale.v G) q12 q8) => have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 9 q12 27 rfl rfl) q53 q11 _ q67
                (@Tropic.checked q7 q29 _ 27 rfl rfl) :); have q69 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q59 q62) q68 :); (Tropic.Mag.finish _ _ q69 :)
              have q71 := Tropic.Op.impApp _ _ (@Scale.res_approx G q12) (Classical.byContradiction q70)
              have q72 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q26) (@Iff.refl _) q71
              have q74 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q7 q29 _ (@Tropic.Lin.radd q7 q29 q26 _ (Tropic.spot_intro q7 q29 20 q26 27 rfl rfl) q17 _ (Tropic.spot_intro q7 q29 10 q17 27 rfl rfl) q12 _
                (Tropic.spot_intro q7 q29 9 q12 27 rfl rfl) (@Tropic.Op.subRow q7 q12 q17)))
              have q80 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q60)
              have q83 := fun (q81 : Tropic.Good q7 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q81)
              have q87 := Tropic.Mag.ofUnit _ _ q12 _ q60
              have q92 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) q41 q11
              have q94 := Tropic.checked q7 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) 27 rfl rfl
              have q96 := fun (q90 : Tropic.Promo q7 true q2 q15) => have q91 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q90) (Tropic.Step.cmp_z _ _ _ _ q41) :); have q93 := (Tropic.Mag.weak _ _ _ q33 _ _
                (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 0 q15 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q90) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q7 (Scale.v G)) :);
                have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q15 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) q49 q91 _ (Tropic.Mag.plus _ _ _ _ q92 _ q93) q94 :); (Tropic.Mag.finish _ _ q95 :)
              have q97 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q15 27 rfl rfl) q96
              have q102 := fun (q100 : Tropic.Good q7 true true q2) => have q101 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast (Clock.S c)) q100 :); (Tropic.Step.cmp_z _ _ _ _ q41 q101 :)
              have q104 := fun (q88 : ¬Tropic.Promo q7 true q2 q14) => have q89 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q29 3 q14 27 rfl rfl) q88 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 27 3))) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q29 _ q2 _ (@Tropic.Lin.radd q7 q29 q15 _
                (@Tropic.spot_intro q7 q29 0 q15 27 rfl rfl) q14 _ (Tropic.spot_intro q7 q29 3 q14 27 rfl rfl) q2 _ (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) (@Tropic.Op.subRow q7 q2 q14))) _ q98 :);
                (Tropic.Lin.finish q7 q29 true q2 true (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot
                   (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) q99 0
                   (@Tropic.checked q7 q29 _ 27 rfl rfl) q102 :)
              have q105 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q104)
              have q106 := Tropic.Step.cmp_link _ q33 _ _ q105 (Tropic.Step.cmp_z _ _ _ _ q41)
              have q107 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q29 3 q14 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 2 q16 27 rfl rfl) (Tropic.Step.cost_lb q7 q14) q106 (Tropic.Mag.twoMark q7 q12)
              have q108 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 3 q14 27 rfl rfl) q105 (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q7 q12)
              have q111 := fun (q79 : Tropic.Cmp q7 q33 q16 q8) => have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q29 2 q16 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) q79 q83 (Tropic.Mag.twoMark q7 q12) :);
                have q85 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q29 2 q16 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q80 _ q84) (@Tropic.checked q7 q29 _ 27 rfl rfl) :); have q86 := (Tropic.Mag.marked _ _ _ _ _
                (Tropic.spot_intro q7 q29 2 q16 27 rfl rfl) q85 :); have q109 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q87 _ q86) _ (Tropic.Mag.plus _ _ _ _ q107 _ q108) :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) q41 q11 _ q109 (@Tropic.checked q7 q29 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q110 :)
              let q112 := Tropic.Mag.join q7 q2 q12
              have q113 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q29 2 q16 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 3 q14 27 rfl rfl) (Tropic.Step.cost_ub _ _ q111) q83 (Tropic.Mag.twoMark q7 q112)
              have q114 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q112)
              have q115 := Tropic.Mag.plus _ _ _ _ q113 _ (Tropic.Mag.marked _ _ _ _ _ q40 q114)
              have q123 := @Iff.mp (Scale.R.val q4 ≤ Scale.R.val (q23 * dim V)) (Tropic.Good q7 true true q25) (Tropic.Op.leSub q7 q20 q24) (@Iff.mp _ _ (@RTrop.le G q4 _) l)
              have q124 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q7 q29 19 q25 27 rfl rfl) q123
              have q137 := Tropic.spot_intro q7 q29 16 (Scale.R.val (dim V)) 27 rfl rfl
              have q142 := Tropic.Mag.ofUnit _ _ q33 _ (Tropic.Mag.negUnit _ _ _ q60)
              have q145 := fun (q143 : Tropic.Good q7 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q143)
              have q155 := fun (q152 : Tropic.Promo q7 true q12 q26) => have q153 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q152) (Tropic.Step.cmp_z _ _ _ _ q65) :); have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (Tropic.spot_intro q7 q29 20 q26 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) q72 q153 _ (@Tropic.Mag.plus q7 q29 _ _ (@Tropic.Mag.strong q7 q29 _ q33 q8 _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) q12 _
                (Tropic.spot_intro q7 q29 9 q12 27 rfl rfl) q65 q11) _ (@Tropic.Mag.weak q7 q29 _ q33 q12 _ (Tropic.spot_intro q7 q29 9 q12 27 rfl rfl) q26 _ (Tropic.spot_intro q7 q29 20 q26 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q152)
                (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q29 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q154 :)
              have q156 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q29 20 q26 27 rfl rfl) q155
              have q161 := fun (q159 : Tropic.Good q7 true true q12) => have q160 := (Tropic.Step.sign_zero q7 q12 (trop_hnatCast (Clock.q c)) q159 :); (Tropic.Step.cmp_z _ _ _ _ q65 q160 :)
              have q163 := fun (q150 : ¬Tropic.Promo q7 true q12 q17) => have q151 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q29 10 q17 27 rfl rfl) q150 :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 27 10))) q151 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) q156 :); have q158 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q29 _ q12 _ (@Tropic.Lin.radd q7 q29 q26 _
                (Tropic.spot_intro q7 q29 20 q26 27 rfl rfl) q17 _ (Tropic.spot_intro q7 q29 10 q17 27 rfl rfl) q12 _ (Tropic.spot_intro q7 q29 9 q12 27 rfl rfl) (@Tropic.Op.subRow q7 q12 q17))) _ q157 :);
                (Tropic.Lin.finish q7 q29 true q12 true (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro q7 q29 9 q12 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.Pack.spot
                   (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))))) q158 0
                   (@Tropic.checked q7 q29 _ 27 rfl rfl) q161 :)
              have q164 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q163)
              have q165 := Tropic.Step.cmp_link _ q33 _ _ q164 (Tropic.Step.cmp_z _ _ _ _ q65)
              have q166 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q29 10 q17 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 8 q18 27 rfl rfl) (Tropic.Step.cost_lb q7 q17) q165 (Tropic.Mag.rootMark q7 q33)
              have q167 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q29 9 q12 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 10 q17 27 rfl rfl) q164 (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.rootMark q7 q33)
              have q170 := fun (q141 : Tropic.Cmp q7 q33 q18 q8) => have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q29 8 q18 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) q141 q145
                (Tropic.Mag.rootMark q7 q33) :); have q147 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q29 8 q18 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q142 _ q146) (@Tropic.checked q7 q29 _ 27 rfl rfl) :);
                have q148 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q29 8 q18 27 rfl rfl) q147 :); have q149 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q60) _ q148 :); have q168 := (Tropic.Mag.plus _ _ _ _ q149 _
                (Tropic.Mag.plus _ _ _ _ q166 _ q167) :); have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 9 q12 27 rfl rfl) q65 q11 _ q168
                (@Tropic.checked q7 q29 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q169 :)
              have q171 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q29 8 q18 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 10 q17 27 rfl rfl) (Tropic.Step.cost_ub _ _ q170) q145 (Tropic.Mag.twoMark q7 q112)
              have q172 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q112)
              have q173 := Tropic.Mag.plus _ _ _ _ q171 _ (Tropic.Mag.marked _ _ _ _ _ q63 q172)
              have q176 := @Iff.mp _ (Tropic.Cmp q7 q17 (Scale.R.val (dim V)) q8) (@RTrop.grow G (Clock.d c) (dim V) 1) vol
              have q178 := @Iff.mp _ (¬Tropic.Cmp q7 q2 q19 q8) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
              have q179 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q29 12 q19 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 18 q21 27 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q178)
              have q180 := Tropic.Mag.ofUnit _ _ q112 _ (Tropic.Mag.negUnit _ _ _ q179)
              have q182 := Tropic.Mag.strong _ _ q112 _ _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 12 q19 27 rfl rfl) q178 q11
              have q185 := Tropic.Lin.ofZero _ _ false q22 _ (@Tropic.Lin.rzNeg q7 q29 _ (@Tropic.Lin.radd q7 q29 q27 _ (@Tropic.spot_intro q7 q29 21 q27 27 rfl rfl) q22 _ (Tropic.spot_intro q7 q29 14 q22 27 rfl rfl) q21 _
                (Tropic.spot_intro q7 q29 18 q21 27 rfl rfl) (@Tropic.Op.subRow q7 q21 q22)))
              have q189 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q7 q29 22 q28 27 rfl rfl)
              have q191 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q60)
              have q192 := Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q178)
              have q196 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q29 12 q19 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 22 q28 27 rfl rfl) (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q178) (Tropic.Mag.twoMark q7 q2)
              have q197 := Tropic.Mag.ofUnit _ _ q2 _ q60
              have q200 := fun (q190 : Tropic.Cmp q7 q33 q28 q8) => have q193 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q29 22 q28 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) q190 q192
                (Tropic.Mag.twoMark q7 q2) :); have q194 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q29 22 q28 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q191 _ q193) (@Tropic.checked q7 q29 _ 27 rfl rfl) :);
                have q195 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q29 22 q28 27 rfl rfl) q194 :); have q198 := (Tropic.Mag.plus _ _ _ _ q195 _ q196 :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 12 q19 27 rfl rfl) q178 q11 _ (Tropic.Mag.plus _ _ _ _ q197 _ q198) (@Tropic.checked q7 q29 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q199 :)
              have q201 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q29 22 q28 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 12 q19 27 rfl rfl) (Tropic.Step.cost_ub _ _ q200) q192 (Tropic.Mag.twoMark q7 (Scale.v G))
              have q202 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q29 _ _ (@Tropic.Mag.ofUnit q7 q29 _ _ q60) _ (@Tropic.Mag.ofUnit q7 q29 _ _ (Tropic.Mag.negUnit _ _ _ q179))) _ (Tropic.Mag.plus _ _ _ _ q189 _ q201)
              have q204 := fun (q188 : ¬Tropic.Cmp q7 (Scale.v G) q21 q8) => have q203 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 18 q21 27 rfl rfl) q188 q11 _ q202
                (@Tropic.checked q7 q29 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q203 :)
              have q205 := Tropic.Op.impApp _ _ (@Scale.res_approx G q21) (Classical.byContradiction q204)
              have q206 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q27) (@Iff.refl _) q205
              have q207 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q60)
              have q208 := Tropic.Mag.plus _ _ _ _ q207 _ (@Tropic.Mag.plus q7 q29 _ _ (@Tropic.Mag.weak q7 q29 _ q33 q16 _ (Tropic.spot_intro q7 q29 2 q16 27 rfl rfl) q14 _ (Tropic.spot_intro q7 q29 3 q14 27 rfl rfl)
                (Tropic.Step.cost_ub _ _ q111) q83 (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q29 _ _ q14 _ (Tropic.spot_intro q7 q29 3 q14 27 rfl rfl) q8 _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl)
                (@Scale.R.mod G q3) q106 (@Tropic.Mag.rootMark q7 _)))
              have q209 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q29 2 q16 27 rfl rfl) _ q208 (@Tropic.checked q7 q29 _ 27 rfl rfl)
              have q227 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) q41 q11 _ (@Tropic.Mag.plus q7 q29 q112 _ (@Tropic.Mag.ofUnit q7 q29 q112 _ q60) _
                (@Tropic.Mag.plus q7 q29 q112 _ (Tropic.Mag.marked _ _ _ _ _ q40 q114) _ (@Tropic.Mag.weak q7 q29 q112 q33 q2 _ (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q7 q2) (Tropic.Step.cmp_z _ _ _ _ q41)
                (Tropic.Mag.twoMark q7 q112)))) (@Tropic.checked q7 q29 _ 27 rfl rfl)
              have q233 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q163)
              have q242 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q104)
              have q246 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q7 q29 2 q16 27 rfl rfl)
              have q248 := Tropic.checked q7 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
              have q250 := fun (q1 : ¬Much q3 q4 1) => have q77 := (fun (q76 : ¬Grow q3 1 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q76) :); have q78 := (@Iff.mp _ (Tropic.Cmp q7 q14 q8 q20) (@RTrop.grow G q3 1 q4)
                (Classical.byContradiction q77) :); have q129 := (fun (q127 : Tropic.Good q7 true true q20) => have q128 := (Tropic.Step.sign_zero _ _ (@Tropic.Step.pow_even q7 _ q20 1 rfl) q127 :);
                (Tropic.Step.cmp_link _ _ _ _ q78 q11 q128 :) :); have q131 := (fun (q121 : ¬Tropic.Promo q7 true q20 q24) => have q122 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q29 17 q24 27 rfl rfl) q121 :);
                have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) q122 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ _
                (@Tropic.Lin.ofZero q7 q29 _ q20 _ (@Tropic.Lin.radd q7 q29 q25 _ (@Tropic.spot_intro q7 q29 19 q25 27 rfl rfl) q24 _ (@Tropic.spot_intro q7 q29 17 q24 27 rfl rfl) q20 _ (Tropic.spot_intro q7 q29 13 q20 27 rfl rfl)
                (@Tropic.Op.subRow q7 q20 q24))) _ q125 :); (Tropic.Lin.finish q7 q29 true q20 true (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.spot_intro q7 q29 13 q20 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 27 19))))) q126 0 (@Tropic.checked q7 q29 _ 27 rfl rfl) q129 :) :); have q132 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q131) :); have q134 := (fun
                (q120 : Tropic.Good q7 false false q22) => Tropic.Step.cmp_link _ q33 _ _ q132 (Tropic.Step.cmp_link _ _ _ _ q78 q11) (@Tropic.Step.prod_left q7 _ _ q24 rfl (@Iff.mpr _ _
                (@Tropic.Step.pow_zero_link q7 q22 _ 1 rfl) q120)) :); have q135 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q29 14 q22 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 15 _ 27 rfl rfl) _ rfl q134 :);
                have q136 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q112 _ q135) _ (@Tropic.Mag.ofUnit q7 q29 q112 _ (@Tropic.Mag.ofMul q7 q29 _ _ (@Tropic.spot_intro q7 q29 15 _ 27 rfl rfl) _ _
                (@Tropic.spot_intro q7 q29 16 _ 27 rfl rfl) q24 _ (Tropic.spot_intro q7 q29 17 q24 27 rfl rfl) rfl (@Tropic.Step.cmp_link q7 q33 q20 q24 q132 (Tropic.Step.cmp_link _ _ _ _ q78 q11)))) :); have q140 := (fun
                (q138 : Tropic.Good q7 false false (Scale.R.val (dim V))) => Tropic.Step.cmp_link _ q33 _ _ q132 (Tropic.Step.cmp_link _ _ _ _ q78 q11) (@Tropic.Step.prod_right q7 _ _ q24 rfl q138) :);
                have q183 := (Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q29 13 q20 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 17 q24 27 rfl rfl) q132 (Tropic.Step.cmp_link _ _ _ _ q78 q11) (Tropic.Mag.twoMark q7 q112) :);
                have q210 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 13 q20 27 rfl rfl) q78 q11 q209 :); have q211 := (Tropic.Mag.plus _ _ _ _
                (Tropic.Mag.times _ _ _ _ q207 2) _ q210 :); have q212 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.ofMul q7 q29 _ _ (@Tropic.spot_intro q7 q29 15 _ 27 rfl rfl) _ _ q137 q24 _
                (Tropic.spot_intro q7 q29 17 q24 27 rfl rfl) rfl (@Tropic.Step.cmp_link q7 q33 q20 q24 q132 (Tropic.Step.cmp_link _ _ _ _ q78 q11))) :); have q213 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q135 :);
                have q214 := (Tropic.Mag.plus _ _ _ _ q211 _ (Tropic.Mag.plus _ _ _ _ q213 _ q212) :); have q217 := (fun (q187 : Tropic.Cmp q7 q33 q22 q27) => have q215 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q29 _ _
                (@Tropic.Mag.strong q7 q29 _ _ q27 _ (Tropic.spot_intro q7 q29 21 q27 27 rfl rfl) q8 _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) q206 (Tropic.Step.cmp_link _ _ _ _ q187 q134)) _ (@Tropic.Mag.weak q7 q29 _ _ _ _ q137 q8 _
                (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) (@Scale.R.mod G _) q140 (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.plus q7 q29 _ _ (@Tropic.Mag.weak q7 q29 _ q33 q20 _ (Tropic.spot_intro q7 q29 13 q20 27 rfl rfl) q24 _
                (Tropic.spot_intro q7 q29 17 q24 27 rfl rfl) q132 (Tropic.Step.cmp_link _ _ _ _ q78 q11) (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.times q7 q29 _ _ (@Tropic.Mag.weak q7 q29 _ q33 q22 _
                (Tropic.spot_intro q7 q29 14 q22 27 rfl rfl) q27 _ (Tropic.spot_intro q7 q29 21 q27 27 rfl rfl) q187 q134 (Tropic.Mag.twoMark q7 (Scale.v G))) 2)) :); have q216 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (Tropic.spot_intro q7 q29 21 q27 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) q206 (Tropic.Step.cmp_link _ _ _ _ q187 q134) _ (Tropic.Mag.plus _ _ _ _ q214 _ q215) (@Tropic.checked q7 q29 _ 27 rfl rfl) :);
                (Tropic.Mag.finish _ _ q216 :) :); have q218 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q29 21 q27 27 rfl rfl) q217 :); have q221 := (fun (q184 : ¬Tropic.Cmp q7 q33 q22 q21) =>
                have q186 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q29 18 q21 27 rfl rfl) q184 :); have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) q186 (Tropic.Pack.spot
                (Nat.pow 27 21)) q218 :); (Tropic.Lin.finish q7 q29 false q22 true (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.spot_intro q7 q29 14 q22 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Pack.spot
                (Nat.pow 27 21)))) (Tropic.Lin.plus _ _ _ _ _ q185 _ q219) 0 (@Tropic.checked q7 q29 _ 27 rfl rfl) q134 :) :); have q222 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q29 14 q22 27 rfl rfl) _ _
                (Tropic.spot_intro q7 q29 18 q21 27 rfl rfl) (Classical.byContradiction q221) q134 (Tropic.Mag.twoMark q7 q112) :); have q223 := (Tropic.Mag.plus _ _ _ _ q183 _ (Tropic.Mag.times _ _ _ _ q222 2) :); have q238 := (fun
                (q52 : Tropic.Cmp q7 q33 q14 q2) => have q116 := (Tropic.Mag.plus _ _ _ _ q115 _ (@Tropic.Mag.plus q7 q29 q112 _ (@Tropic.Mag.weak q7 q29 q112 q33 q2 _ (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) _ _ q40
                (Tropic.Step.cost_lb q7 q2) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q7 q112)) _ (@Tropic.Mag.weak q7 q29 q112 q33 q14 _ (Tropic.spot_intro q7 q29 3 q14 27 rfl rfl) q2 _
                (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) q52 q106 (Tropic.Mag.twoMark q7 q112))) :); have q117 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q29 2 q16 27 rfl rfl) _ q116 (@Tropic.checked q7 q29 _ 27 rfl rfl) :);
                have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 13 q20 27 rfl rfl) q78 q11 q117 :); have q119 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q29 _ _
                (@Tropic.Mag.ofUnit q7 q29 _ _ q60) 2) _ q118 :); have q229 := (fun (q75 : Tropic.Cmp q7 q33 q17 q12) => have q174 := (Tropic.Mag.plus _ _ _ _ q173 _ (@Tropic.Mag.plus q7 q29 q112 _ (@Tropic.Mag.weak q7 q29 q112 q33 q12 _
                (Tropic.spot_intro q7 q29 9 q12 27 rfl rfl) _ _ q63 (Tropic.Step.cost_lb q7 q12) (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q7 q112)) _ (@Tropic.Mag.weak q7 q29 q112 q33 q17 _
                (Tropic.spot_intro q7 q29 10 q17 27 rfl rfl) q12 _ (Tropic.spot_intro q7 q29 9 q12 27 rfl rfl) q75 q165 (Tropic.Mag.twoMark q7 q112))) :); have q175 := (Tropic.Mag.forceMark _ _ _ _ _
                (Tropic.spot_intro q7 q29 8 q18 27 rfl rfl) _ q174 (@Tropic.checked q7 q29 _ 27 rfl rfl) :); have q177 := (Tropic.Mag.weak _ _ _ _ _ _ q137 _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) q176 q140 q175 :);
                have q181 := (Tropic.Mag.plus _ _ _ _ q177 _ (Tropic.Mag.times _ _ _ _ q180 2) :); have q224 := (Tropic.Mag.plus _ _ _ _ q181 _ (Tropic.Mag.plus _ _ _ _ q182 _ q223) :); have q225 := (Tropic.Mag.plus _ _ _ _
                (Tropic.Mag.plus _ _ _ _ q119 _ q136) _ q224 :); have q226 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 12 q19 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                (@And.right _ _ (@Clock.M_trigger G c))) q11 _ q225 (@Tropic.checked q7 q29 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q226 q227) :) :); have q230 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                (Tropic.spot_intro q7 q29 9 q12 27 rfl rfl) q229 :); have q235 := (fun (q73 : ¬Tropic.Promo q7 false q17 q26) => have q231 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q29 20 q26 27 rfl rfl) q73 :);
                have q232 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q230 (Tropic.Pack.spot (Nat.pow 27 20)) q231 :); (Tropic.Lin.finish q7 q29 true q17 true (Tropic.Pack.spot (Nat.pow 27 10))
                (Tropic.spot_intro q7 q29 10 q17 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.spot (Nat.pow 27 20)))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q232) 0 (@Tropic.checked q7 q29 _ 27 rfl rfl) q233 :) :);
                have q236 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q235) :); have q237 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 20 q26 27 rfl rfl) _ _ (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) q72
                (Tropic.Step.cmp_link _ q33 _ _ q236 q165) _ (@Tropic.Mag.plus q7 q29 _ _ (@Tropic.Mag.plus q7 q29 _ _ q207 _ (@Tropic.Mag.scaleLB q7 q29 _ q17 _ (Tropic.spot_intro q7 q29 8 q18 27 rfl rfl))) _ (@Tropic.Mag.plus q7 q29 _ _
                (@Tropic.Mag.weak q7 q29 _ q33 q18 _ (Tropic.spot_intro q7 q29 8 q18 27 rfl rfl) q17 _ (Tropic.spot_intro q7 q29 10 q17 27 rfl rfl) (Tropic.Step.cost_ub _ _ q170) q145 (Tropic.Mag.twoMark q7 (Scale.v G))) _
                (@Tropic.Mag.weak q7 q29 _ q33 q17 _ (Tropic.spot_intro q7 q29 10 q17 27 rfl rfl) q26 _ (Tropic.spot_intro q7 q29 20 q26 27 rfl rfl) q236 q165 (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q29 _ 27 rfl rfl) :);
                (Tropic.Mag.finish _ _ q237 :) :); have q239 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q29 6 q2 27 rfl rfl) q238 :); have q244 := (fun (q50 : ¬Tropic.Promo q7 false q14 q15) =>
                have q240 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q15 27 rfl rfl) q50 :); have q241 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q239 (Tropic.Pack.spot
                (Nat.pow 27 0)) q240 :); (Tropic.Lin.finish q7 q29 true q14 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q7 q29 3 q14 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.spot
                (Nat.pow 27 0)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q241) 0 (@Tropic.checked q7 q29 _ 27 rfl rfl) q242 :) :); have q245 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q244) :);
                have q247 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q207 _ q246) _ (@Tropic.Mag.plus q7 q29 _ _ (@Tropic.Mag.weak q7 q29 _ q33 q16 _ (Tropic.spot_intro q7 q29 2 q16 27 rfl rfl) q14 _
                (Tropic.spot_intro q7 q29 3 q14 27 rfl rfl) (Tropic.Step.cost_ub _ _ q111) q83 (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q29 _ q33 q14 _ (Tropic.spot_intro q7 q29 3 q14 27 rfl rfl) q15 _
                (Tropic.spot_intro q7 q29 0 q15 27 rfl rfl) q245 q106 (Tropic.Mag.twoMark q7 (Scale.v G)))) :); have q249 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q15 27 rfl rfl) _ _
                (Tropic.spot_intro q7 q29 1 q8 27 rfl rfl) q49 (Tropic.Step.cmp_link _ q33 _ _ q245 q106) _ q247 q248 :); (Tropic.Mag.finish _ _ q249 :)
              exact Classical.byContradiction q250)
    · exact ⟨by (set_option backward.isDefEq.respectTransparency false in
                 let q2 := Flag.d (Y 0 i) (X i) ^ 2
                 let q3 : (Hy ℝ) := hnatCast (Clock.q c)
                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                 let q7 := Tropic.Step.one q6
                 have q10 := fun (q8 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                 have q11 := @Iff.mp _ (¬Tropic.Cmp q6 (hnatCast (Clock.S c)) (Scale.v G) q7) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
                 let q12 := Tropic.Step.two q6
                 let q13 := Scale.R.val (Scale.res G q3)
                 let q14 := q3 - q13
                 let q15 := Tropic.Step.cost q6 q13
                 let q16 := Scale.R.val (Flag.d (Y 0 i) (X i)) ^ 2
                 let q17 : (NSA.Obj.El (fixed ℝ)) := (hnatCast (Clock.S c))⁻¹
                 let q18 := Scale.R.val (Scale.res G q17)
                 let q19 := q17 - q18
                 let q20 : (Tropic.Basis q6) := { base := 27, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q14) fun h => q7) (Tropic.fork q6 2 (fun h => q3) fun h => Scale.v G)) (Tropic.fork q6 5
                                                    (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 (Scale.v G)) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 6 (fun h => q13) (Tropic.fork q6 7 (fun h => q15) fun h =>
                                                    Tropic.Op.sub q6 q16 (Scale.R.val (Scale.res G q17 ^ 2) * Scale.R.val (dim V)))))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Scale.R.val
                   (Scale.res G q17 ^ 2) * Scale.R.val (dim V)) fun h => q16) (Tropic.fork q6 11 (fun h => q19) fun h => q18)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => q18 ^ 2) fun h => Scale.R.val (dim V)) (Tropic.fork q6 15
                   (fun h => q17) (Tropic.fork q6 16 (fun h => hnatCast (Clock.S c)) fun h => Tropic.Step.cost q6 (hnatCast (Clock.S c)))))) }
                 have q21 := Tropic.spot_intro q6 q20 3 (Scale.v G) 27 rfl rfl
                 have q22 := Tropic.spot_intro q6 q20 4 (Tropic.Step.cost q6 (Scale.v G)) 27 rfl rfl
                 have q23 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q3 (Scale.v G))
                 have q24 := Tropic.Mag.weak _ _ _ q12 _ _ q21 _ _ q22 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q11) q23
                 have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 4 _ 27 rfl rfl) (@Tropic.Mag.rightMark q6 _ q3 _ (@Tropic.Mag.rootMark q6 _))) _ q24
                 have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 27 rfl rfl))) _ q25
                 have q27 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (Scale.v G) q7) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                 have q28 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1))
                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
                 have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) _ _ q21 q27 q10 _ q26 q28
                 have q30 := Tropic.spot_intro q6 q20 5 (Tropic.Step.cost q6 q3) 27 rfl rfl
                 have q31 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q3 q7) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                 have q32 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q6 q20 2 q3 27 rfl rfl) _ _ q30 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q31) q23
                 have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q20 _ q3 _ (@Tropic.spot_intro q6 q20 5 _ 27 rfl rfl) (@Tropic.Mag.leftMark q6 _ q3 _ (@Tropic.Mag.rootMark q6 _))) _ q32
                 have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofOne q6 q20 _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl))) _ q33
                 have q37 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 q3 27 rfl rfl) q4 q10 _ q34
                   (@Tropic.checked q6 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q35) :)
                 have q38 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q37)
                 have q39 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q14) (@Iff.refl _) q38
                 have q43 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q14 _ (Tropic.spot_intro q6 q20 0 q14 27 rfl rfl) q13 _ (Tropic.spot_intro q6 q20 6 q13 27 rfl rfl) q3 _
                   (Tropic.spot_intro q6 q20 2 q3 27 rfl rfl) (@Tropic.Op.subRow q6 q3 q13)))
                 have q45 := Tropic.spot_intro q6 q20 16 (hnatCast (Clock.S c)) 27 rfl rfl
                 have q46 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl)
                 have q47 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q3 _ q46) 2
                 have q52 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q46)
                 have q55 := fun (q53 : Tropic.Good q6 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q53)
                 have q67 := Tropic.Mag.marked _ _ _ _ _ q30 (Tropic.Mag.rootMark q6 q3)
                 have q73 := Tropic.spot_intro q6 q20 8 (Tropic.Op.sub q6 q16 (Scale.R.val (Scale.res G q17 ^ 2) * Scale.R.val (dim V))) 27 rfl rfl
                 have q74 := @Iff.mp (Scale.R.val q2 ≤ Scale.R.val (Scale.res G q17 ^ 2 * dim V)) (Tropic.Good q6 true true (Tropic.Op.sub q6 q16 (Scale.R.val (Scale.res G q17 ^ 2) * Scale.R.val (dim V)))) (@Tropic.Op.leSub q6 q16 _)
                   (@Iff.mp _ _ (@RTrop.le G q2 _) l)
                 have q89 := Tropic.spot_intro q6 q20 14 (Scale.R.val (dim V)) 27 rfl rfl
                 have q93 := @Iff.mp _ (Tropic.Cmp q6 q13 (Scale.R.val (dim V)) q7) (@RTrop.grow G (Clock.d c) (dim V) 1) vol
                 have q95 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (hnatCast (Clock.S c)) q7) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                 have q96 := Tropic.Mag.ofInv _ _ _ _ q45 _ _ (Tropic.spot_intro q6 q20 15 q17 27 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q95)
                 have q97 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q96)
                 have q99 := Tropic.Mag.strong _ _ q3 _ _ _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) _ _ q45 q95 q10
                 have q101 := Tropic.Lin.ofZero _ _ false q18 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q19 _ (@Tropic.spot_intro q6 q20 11 q19 27 rfl rfl) q18 _ (Tropic.spot_intro q6 q20 12 q18 27 rfl rfl) q17 _
                   (Tropic.spot_intro q6 q20 15 q17 27 rfl rfl) (@Tropic.Op.subRow q6 q17 q18)))
                 have q105 := Tropic.spot_intro q6 q20 17 (Tropic.Step.cost q6 (hnatCast (Clock.S c))) 27 rfl rfl
                 have q107 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q46)
                 have q108 := Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.cost_lb q6 (hnatCast (Clock.S c))) (Tropic.Step.cmp_z _ _ _ _ q95)
                 have q111 := Tropic.Mag.weak _ _ _ q12 _ _ q45 _ _ q105 (Tropic.Step.cost_lb q6 (hnatCast (Clock.S c))) (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.twoMark q6 q3)
                 have q113 := Tropic.Mag.ofUnit _ _ q3 _ q46
                 have q115 := fun (q106 : Tropic.Cmp q6 q12 (Tropic.Step.cost q6 (hnatCast (Clock.S c))) q7) => have q109 := (Tropic.Mag.weak _ _ _ _ _ _ q105 _ _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) q106 q108
                   (Tropic.Mag.twoMark q6 q3) :); have q110 := (Tropic.Mag.forceMark _ _ _ _ _ q105 _ (Tropic.Mag.plus _ _ _ _ q107 _ q109) (@Tropic.checked q6 q20 _ 27 rfl rfl) :); have q112 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.marked _ _ _ _ _ q105 q110) _ q111 :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) _ _ q45 q95 q10 _ (Tropic.Mag.plus _ _ _ _ q113 _ q112)
                   (@Tropic.checked q6 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :)
                 have q116 := Tropic.Mag.weak _ _ _ q12 _ _ q105 _ _ q45 (Tropic.Step.cost_ub _ _ q115) q108 (Tropic.Mag.twoMark q6 (Scale.v G))
                 have q117 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ q105
                 have q118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q20 _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ q46) _ (@Tropic.Mag.ofUnit q6 q20 _ _ (Tropic.Mag.negUnit _ _ _ q96))) _ (Tropic.Mag.plus _ _ _ _ q117 _ q116)
                 have q120 := fun (q104 : ¬Tropic.Cmp q6 (Scale.v G) q17 q7) => have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q20 15 q17 27 rfl rfl) q104 q10 _ q118
                   (@Tropic.checked q6 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :)
                 have q121 := Tropic.Op.impApp _ _ (@Scale.res_approx G q17) (Classical.byContradiction q120)
                 have q122 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q19) (@Iff.refl _) q121
                 have q123 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q46)
                 have q157 := fun (q155 : Tropic.Good q6 true true q3) => have q156 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (Clock.q c)) q155 :); (Tropic.Step.cmp_z _ _ _ _ q31 q156 :)
                 have q163 := fun (q1 : ¬Much (Clock.d c) q2 1) => have q49 := (fun (q48 : ¬Grow (Clock.d c) 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q48) :); have q50 := (@Iff.mp _ (Tropic.Cmp q6 q13 q7 q16) (@RTrop.grow G (Clock.d c) 1 q2)
                   (Classical.byContradiction q49) :); have q79 := (fun (q77 : Tropic.Good q6 true true q16) => have q78 := (Tropic.Step.sign_zero _ _ (@Tropic.Step.pow_even q6 _ q16 1 rfl) q77 :);
                   (Tropic.Step.cmp_link _ _ _ _ q50 q10 q78 :) :); have q81 := (fun (q72 : ¬Tropic.Promo q6 true q16 (Scale.R.val (Scale.res G q17 ^ 2) * Scale.R.val (dim V))) => have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 27 9))) (@Tropic.Lin.ofNotPromo q6 q20 q16 _ _ _ (@Tropic.spot_intro q6 q20 9 _ 27 rfl rfl) q72) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))
                   (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q73 q74) :); have q76 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ q16 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 8 _ 27 rfl rfl) _ _
                   (@Tropic.spot_intro q6 q20 9 _ 27 rfl rfl) q16 _ (Tropic.spot_intro q6 q20 10 q16 27 rfl rfl) (@Tropic.Op.subRow q6 q16 _))) _ q75 :); (Tropic.Lin.finish q6 q20 true q16 true (Tropic.Pack.spot (Nat.pow 27 10))
                   (Tropic.spot_intro q6 q20 10 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) q76 0 (@Tropic.checked q6 q20 _ 27 rfl rfl) q79 :) :);
                   have q82 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q81) :); have q84 := (fun (q71 : Tropic.Good q6 false false q18) => Tropic.Step.cmp_link _ q12 _ _ q82 (Tropic.Step.cmp_link _ _ _ _ q50 q10)
                   (@Tropic.Step.prod_left q6 _ _ _ rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q18 _ 1 rfl) q71)) :); have q85 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q20 12 q18 27 rfl rfl) _ _
                   (@Tropic.spot_intro q6 q20 13 _ 27 rfl rfl) _ rfl q84 :); have q86 := (Tropic.Mag.ofUnit _ _ q3 _ (@Tropic.Mag.ofMul q6 q20 _ _ (@Tropic.spot_intro q6 q20 13 _ 27 rfl rfl) _ _
                   (@Tropic.spot_intro q6 q20 14 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 9 _ 27 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q12 q16 _ q82 (Tropic.Step.cmp_link _ _ _ _ q50 q10))) :);
                   have q87 := (Tropic.Mag.ofUnit _ _ q3 _ q85 :); have q92 := (fun (q90 : Tropic.Good q6 false false (Scale.R.val (dim V))) => Tropic.Step.cmp_link _ q12 _ _ q82 (Tropic.Step.cmp_link _ _ _ _ q50 q10)
                   (@Tropic.Step.prod_right q6 _ _ _ rfl q90) :); have q128 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.ofMul q6 q20 _ _ (@Tropic.spot_intro q6 q20 13 _ 27 rfl rfl) _ _ q89 _ _
                   (@Tropic.spot_intro q6 q20 9 _ 27 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q12 q16 _ q82 (Tropic.Step.cmp_link _ _ _ _ q50 q10))) :); have q129 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q85 :); have q150 := (fun
                   (q41 : Tropic.Promo q6 true q3 q13) => have q60 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q41) (Tropic.Step.cmp_z _ _ _ _ q31) :); have q61 := (Tropic.Mag.weak _ _ _ q12 _ _
                   (Tropic.spot_intro q6 q20 6 q13 27 rfl rfl) _ _ (Tropic.spot_intro q6 q20 7 q15 27 rfl rfl) (Tropic.Step.cost_lb q6 q13) q60 (Tropic.Mag.rootMark q6 q12) :); have q62 := (Tropic.Mag.weak _ _ _ q12 _ _
                   (Tropic.spot_intro q6 q20 2 q3 27 rfl rfl) _ _ (Tropic.spot_intro q6 q20 6 q13 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q41) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q6 q12) :); have q65 := (fun
                   (q51 : Tropic.Cmp q6 q12 q15 q7) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 7 q15 27 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) q51 q55 (Tropic.Mag.rootMark q6 q12) :);
                   have q57 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q20 7 q15 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q56) (@Tropic.checked q6 q20 _ 27 rfl rfl) :); have q58 := (Tropic.Mag.marked _ _ _ _ _
                   (Tropic.spot_intro q6 q20 7 q15 27 rfl rfl) q57 :); have q59 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q46) _ q58 :); have q63 := (Tropic.Mag.plus _ _ _ _ q59 _ (Tropic.Mag.plus _ _ _ _ q61 _ q62) :);
                   have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 q3 27 rfl rfl) q31 q10 _ q63 (@Tropic.checked q6 q20 _ 27 rfl rfl) :);
                   (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q6 q20 7 q15 27 rfl rfl) _ _ (Tropic.spot_intro q6 q20 6 q13 27 rfl rfl) (Tropic.Step.cost_ub _ _ q65) q55
                   (Tropic.Mag.twoMark q6 q3) :); have q124 := (Tropic.Mag.plus _ _ _ _ q123 _ (@Tropic.Mag.plus q6 q20 _ _ (@Tropic.Mag.weak q6 q20 _ q12 q15 _ (Tropic.spot_intro q6 q20 7 q15 27 rfl rfl) q13 _
                   (Tropic.spot_intro q6 q20 6 q13 27 rfl rfl) (Tropic.Step.cost_ub _ _ q65) q55 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q20 _ _ q13 _ (Tropic.spot_intro q6 q20 6 q13 27 rfl rfl) q7 _
                   (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) (@Scale.R.mod G _) q60 (@Tropic.Mag.rootMark q6 _))) :); have q125 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q20 7 q15 27 rfl rfl) _ q124
                   (@Tropic.checked q6 q20 _ 27 rfl rfl) :); have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q20 10 q16 27 rfl rfl) q50 q10 q125 :);
                   have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q123 2) _ q126 :); have q130 := (Tropic.Mag.plus _ _ _ _ q127 _ (Tropic.Mag.plus _ _ _ _ q129 _ q128) :); have q133 := (fun
                   (q103 : Tropic.Cmp q6 q12 q18 q19) => have q131 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q20 _ _ (@Tropic.Mag.weak q6 q20 _ q13 _ _ q89 q7 _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) q93 q92 q125) _
                   (@Tropic.Mag.strong q6 q20 _ _ q19 _ (Tropic.spot_intro q6 q20 11 q19 27 rfl rfl) q7 _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) q122 (Tropic.Step.cmp_link _ _ _ _ q103 q84))) _ (@Tropic.Mag.plus q6 q20 _ _
                   (@Tropic.Mag.weak q6 q20 _ q12 q16 _ (Tropic.spot_intro q6 q20 10 q16 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 9 _ 27 rfl rfl) q82 (Tropic.Step.cmp_link _ _ _ _ q50 q10) (Tropic.Mag.twoMark q6 (Scale.v G))) _
                   (@Tropic.Mag.times q6 q20 _ _ (@Tropic.Mag.weak q6 q20 _ q12 q18 _ (Tropic.spot_intro q6 q20 12 q18 27 rfl rfl) q19 _ (Tropic.spot_intro q6 q20 11 q19 27 rfl rfl) q103 q84 (Tropic.Mag.twoMark q6 (Scale.v G))) 2)) :);
                   have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 11 q19 27 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) q122 (Tropic.Step.cmp_link _ _ _ _ q103 q84) _
                   (Tropic.Mag.plus _ _ _ _ q130 _ q131) (@Tropic.checked q6 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q132 :) :); have q134 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                   (Tropic.spot_intro q6 q20 11 q19 27 rfl rfl) q133 :); have q137 := (fun (q100 : ¬Tropic.Cmp q6 q12 q18 q17) => have q102 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q20 15 q17 27 rfl rfl) q100 :);
                   have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q102 (Tropic.Pack.spot (Nat.pow 27 11)) q134 :); (Tropic.Lin.finish q6 q20 false q18 true (Tropic.Pack.spot (Nat.pow 27 12))
                   (Tropic.spot_intro q6 q20 12 q18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 27 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q135) 0
                   (@Tropic.checked q6 q20 _ 27 rfl rfl) q84 :) :); have q138 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 12 q18 27 rfl rfl) _ _ (Tropic.spot_intro q6 q20 15 q17 27 rfl rfl) (Classical.byContradiction q137) q84
                   (Tropic.Mag.twoMark q6 q3) :); have q139 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q20 q3 q12 q16 _ (Tropic.spot_intro q6 q20 10 q16 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 9 _ 27 rfl rfl) q82
                   (Tropic.Step.cmp_link _ _ _ _ q50 q10) (Tropic.Mag.twoMark q6 q3)) _ (Tropic.Mag.times _ _ _ _ q138 2) :); have q142 := (fun (q44 : Tropic.Cmp q6 q12 q13 q3) => have q68 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.plus _ _ _ _ q66 _ q67) _ (@Tropic.Mag.plus q6 q20 q3 _ (@Tropic.Mag.weak q6 q20 q3 q12 q3 _ (Tropic.spot_intro q6 q20 2 q3 27 rfl rfl) _ _ q30 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q31)
                   (Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q20 q3 q12 q13 _ (Tropic.spot_intro q6 q20 6 q13 27 rfl rfl) q3 _ (Tropic.spot_intro q6 q20 2 q3 27 rfl rfl) q44 q60 (Tropic.Mag.twoMark q6 q3))) :);
                   have q69 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q20 7 q15 27 rfl rfl) _ q68 (@Tropic.checked q6 q20 _ 27 rfl rfl) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _
                   (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q20 10 q16 27 rfl rfl) q50 q10 q69 :); have q88 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q47 _ q70) _
                   (Tropic.Mag.plus _ _ _ _ q87 _ q86) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _ q89 _ _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) q93 q92 q69 :); have q98 := (Tropic.Mag.plus _ _ _ _ q94 _
                   (Tropic.Mag.times _ _ _ _ q97 2) :); have q140 := (Tropic.Mag.plus _ _ _ _ q98 _ (Tropic.Mag.plus _ _ _ _ q99 _ q139) :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) _ _ q45
                   (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))) q10 _ (Tropic.Mag.plus _ _ _ _ q88 _ q140) (@Tropic.checked q6 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q141 :) :);
                   have q143 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 2 q3 27 rfl rfl) q142 :); have q147 := (fun (q42 : ¬Tropic.Promo q6 false q13 q14) => have q144 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                   (Tropic.spot_intro q6 q20 0 q14 27 rfl rfl) q42 :); have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) q143 (Tropic.Pack.spot (Nat.pow 27 0)) q144 :);
                   (Tropic.Lin.finish q6 q20 true q13 true (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.spot_intro q6 q20 6 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.spot (Nat.pow 27 0))))
                   (Tropic.Lin.plus _ _ _ _ _ q43 _ q145) 0 (@Tropic.checked q6 q20 _ 27 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q41) :) :); have q148 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q147) :);
                   have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) q39 (Tropic.Step.cmp_link _ q12 _ _ q148 q60) _ (@Tropic.Mag.plus q6 q20 _ _
                   (@Tropic.Mag.plus q6 q20 _ _ q123 _ (@Tropic.Mag.scaleLB q6 q20 _ q13 _ (Tropic.spot_intro q6 q20 7 q15 27 rfl rfl))) _ (@Tropic.Mag.plus q6 q20 _ _ (@Tropic.Mag.weak q6 q20 _ q12 q15 _
                   (Tropic.spot_intro q6 q20 7 q15 27 rfl rfl) q13 _ (Tropic.spot_intro q6 q20 6 q13 27 rfl rfl) (Tropic.Step.cost_ub _ _ q65) q55 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q20 _ q12 q13 _
                   (Tropic.spot_intro q6 q20 6 q13 27 rfl rfl) q14 _ (Tropic.spot_intro q6 q20 0 q14 27 rfl rfl) q148 q60 (Tropic.Mag.twoMark q6 (Scale.v G))))) (@Tropic.checked q6 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q149 :) :);
                   have q151 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q20 6 q13 27 rfl rfl) q150 :); have q159 := (fun (q40 : ¬Tropic.Promo q6 true q3 q14) => have q152 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                   (Tropic.spot_intro q6 q20 0 q14 27 rfl rfl) q40 :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q151 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q152 :);
                   have q154 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ q3 _ (@Tropic.Lin.radd q6 q20 q14 _ (@Tropic.spot_intro q6 q20 0 q14 27 rfl rfl) q13 _ (@Tropic.spot_intro q6 q20 6 q13 27 rfl rfl) q3 _
                   (Tropic.spot_intro q6 q20 2 q3 27 rfl rfl) (@Tropic.Op.subRow q6 q3 q13))) _ q153 :); (Tropic.Lin.finish q6 q20 true q3 true (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q6 q20 2 q3 27 rfl rfl) (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) q154 0 (@Tropic.checked q6 q20 _ 27 rfl rfl) q157 :) :); have q160 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q159) :);
                   have q161 := (Tropic.Step.cmp_link _ q12 _ _ q160 (Tropic.Step.cmp_z _ _ _ _ q31) :); have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _
                   (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) q39 q161 _ (@Tropic.Mag.plus q6 q20 _ _ (@Tropic.Mag.strong q6 q20 _ q12 q7 _ (Tropic.spot_intro q6 q20 1 q7 27 rfl rfl) q3 _ (Tropic.spot_intro q6 q20 2 q3 27 rfl rfl) q31 q10) _
                   (@Tropic.Mag.weak q6 q20 _ q12 q3 _ (Tropic.spot_intro q6 q20 2 q3 27 rfl rfl) q14 _ (Tropic.spot_intro q6 q20 0 q14 27 rfl rfl) q160 (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.twoMark q6 (Scale.v G))))
                   (@Tropic.checked q6 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q162 :)
                 exact Classical.byContradiction q163), fun h => (ne h).elim⟩
  · intro t tn i
    have mt : m t = s * 2^t := by unfold m; rw [min_eq_left tn.le]
    have tn' : t+1 ≤ n := by (suffices q0 : ∀ (t n : ℕ), t < n → t + 1 ≤ n from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :);
                                   have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q20 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                                   have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _
                                   (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ q12 :);
                                   have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t + 1) _ (fun i => q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                   (fixed ℕ) _ n _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (fun (q17 : ShelfModel.Sample) => q0 _ _
                                   (q10 q17) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q16 q18) :) :); (Transfer.dischargeProof _ _ _ tn _ q8 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                 exact Transfer.doneClose _ _ q25); rename_i qc0; clear n w light kind m M m0 bound qc0 this r A prop mk Y y t tn mt; intro t n tn); omega
    have j : m (t+1) = 2*m t := by
      rw [mt]; unfold m; rw [min_eq_left tn']; (suffices q0 : ∀ (s t : ℕ), s * Nat.cast 2 ^ (t + 1) = Nat.cast 2 * (s * Nat.cast 2 ^ t) from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q7 := t + 1
                                                   let q17 : (NSA.Obj.El (fixed ℕ)) := 2 ^ t
                                                   have q30 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
                                                     (Nat.cast 2)) :); have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 s q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ q2
                                                     (@Transfer.Prog.models_empty q1) q3 :); have q26 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 t q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q4
                                                     (@Transfer.Prog.models_empty q1) q5 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q10 (@Transfer.tr_std q1 ℕ 1) :);
                                                     have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i =>
                                                     q4 i + 1) q9 q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q7) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                     (2 ^ q7) _ (fun i => Nat.cast 2 ^ (q4 i + 1)) q8 q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat s (2 ^ q7)) _ q15 :);
                                                     have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 t) _ (@Transfer.Prog.models_push q1 _ _ _ _ t _ q4 q9 q5) :); have q19 := (Transfer.Prog.models_push _
                                                     (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => Nat.cast 2 ^ q4 i) q8 q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat s q17) _ q19 :);
                                                     have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (s * q17) _ (fun i => q2 i * Nat.cast 2 ^ q4 i) q9 q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (@instMulHy._proof_1 ℕ instMulNat 2 (s * q17)) _ q21 :); have q24 := (fun (q23 : ShelfModel.Sample) => q0 (q2 q23) (q4 q23) :); have q25 := (Transfer.finish _ _
                                                     (Transfer.tr_eq _ _ _ _ _ _ q16 q22) q24 :); (Transfer.doneBase q1 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
                                                   exact Transfer.doneClose _ _ q30); rename_i qc0; clear s light kind m M sp m0 bound qc0 this U lU r A prop mk Y y t tn mt tn'; intro s t); ring
    have z := y (t+1) i
    rw [j] at z
    apply (y t _).merge M (y t _) z (bound t)
    intro k
    unfold A
    rw [min_eq_left tn',min_eq_left tn.le,game_succ n r U lU _ tn,mt]
    congr! 4 <;> unfold r <;> (first
                               | (suffices q0 : ∀ {I : Type} (s n : ℕ) (b a : ℕ → I → I) (t : ℕ) (i : I) (k : ℕ) (x : Fin (s * Nat.cast 2 ^ n + 1)), (fun t ik j d => have m := s * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (b t ik.1, k - l) else (a t ik.1, l)) t (i, k) x false = (a t i, max (k - s * Nat.cast 2 ^ t) (min k (min (s * Nat.cast 2 ^ t) x.val))) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     let q4 := GermKit.U.standard Type
                                     let q18 := Link I
                                     have q35 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q45 := M + 1
                                     let q51 := ProdObj I (fixed ℕ)
                                     let q52 := Arr (fixed Bool) q51
                                     let q53 := Arr (Rung M) q52
                                     let q54 := Arr q51 q53
                                     let q55 := ieval (rule a b s M) t
                                     let q56 := ieval q55 (ipair i k)
                                     let q57 := ieval q56 qi1
                                     have q135 := fun (q82 : ShelfModel.Stage) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q82) (@Transfer.tr_std q82 Type ℕ) :);
                                       have q133 := (fun (q83 : ShelfModel.Sample → ℕ) (q84 : Rep q82 s q83) => have q131 := (fun (q85 : ShelfModel.Sample → Type) (q86 : Rep q82 I q85) => have q88 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type) q4 _ I _ q85 (@Transfer.Prog.models_empty q82) q86 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q85 q88 q86 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                       ρ.1.2 → ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr I I) _ (fun i => q85 i → q85 i) q87 q90 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                       ρ.1.2 → ρ.2) _ _ q91 :); have q130 := (fun (q93 : Reidx q82) (q94 : (i : ShelfModel.Sample) → ℕ → q85 (q93.run i) → q85 (q93.run i)) (q95 : Rep q93.stage b q94) =>
                                       have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q93.stage) (@Transfer.tr_std q93.stage Type ℕ) :);
                                       have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q85 (q93.run i)) (@Transfer.Prog.models_empty q93.stage) (Rep.reidx q86 q93) :); have q98 := (Transfer.Prog.models_push _
                                       (fun ρ => Type) q4 _ I _ (fun i => q85 (q93.run i)) q97 (Rep.reidx q86 q93) :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _
                                       (fun ρ => Type) q4 _ (Arr I I) _ (fun i => q85 (q93.run i) → q85 (q93.run i)) q96 q99 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q100 :); have q129 := (fun
                                       (q102 : Reidx q93.stage) (q103 : (i : ShelfModel.Sample) → ℕ → q85 (q93.run (q102.run i)) → q85 (q93.run (q102.run i))) (q104 : Rep q102.stage a q103) => have q107 := (Transfer.Prog.models_push _
                                       (fun ρ => Type) q4 _ I _ (fun i => q85 (q93.run (q102.run i))) (@Transfer.Prog.models_empty q102.stage) (Rep.reidx (Rep.reidx q86 q93) q102) :); have q112 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q102.stage) (@Transfer.tr_std q102.stage Type ℕ) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => q85
                                       (q93.run (q102.run i)) × ℕ) (@Transfer.Prog.models_empty q102.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q107 (@Transfer.tr_std q102.stage Type ℕ))) :);
                                       have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q102.stage) (@Transfer.tr_std q102.stage Type Bool) :);
                                       have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => q85 (q93.run (q102.run i)) × ℕ) q117 (@Transfer.Prog.rep_readType _ _ _ _ _
                                       (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q107 (@Transfer.tr_std q102.stage Type ℕ))) :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q118 :); have q127 := (fun
                                       (q105 : ShelfModel.Sample → ℕ) (q106 : Rep q102.stage M q105) => have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ q105 q107 q106 :); have q109 := (Transfer.Prog.models_push _
                                       (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q83 (q93.run (q102.run i))) q108 (Rep.reidx (Rep.reidx q84 q93) q102) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.2 → ρ.1.1.2) q18 _ b _
                                       (fun i => q94 (q102.run i)) q109 (@Rep.reidx _ q18 _ b q94 q95 q102) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.1.2 → ρ.1.1.1.2) q18 _ a _ q103 q110 q104 :);
                                       have q114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q45 _ (fun i => q105 i + 1) (@Transfer.Prog.models_empty q102.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
                                       (@instAddHy._proof_1 ℕ instAddNat M 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ M _ q105 (@Transfer.Prog.models_empty q102.stage) q106)
                                       (@Transfer.tr_std _ ℕ _))) :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Rung M) _ (fun i => Fin
                                       (q105 i + 1)) (@Transfer.Prog.models_empty q102.stage) q115 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q52 _ (fun i => Bool → q85 (q93.run (q102.run i)) × ℕ) q116 q119 :);
                                       have q121 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => Fin (q105 i + 1) → Bool → q85 (q93.run
                                       (q102.run i)) × ℕ) q113 q121 :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q54 _ (fun i => q85
                                       (q93.run (q102.run i)) × ℕ → Fin (q105 i + 1) → Bool → q85 (q93.run (q102.run i)) × ℕ) q112 q123 :); have q125 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q124 :);
                                       have q126 := (@Transfer.Prog.fits q102.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → ρ.1.1.2 → ρ.1.1.2)) × (ℕ → ρ.1.1.1.2 → ρ.1.1.1.2)) (fun ρ => ℕ → ρ.1.1.1.1.2 × ℕ → Fin
                                       (ρ.1.1.1.2 + 1) → Bool → ρ.1.1.1.1.2 × ℕ) (fun ρ t ik j d => let m := ρ.1.1.2 * 2 ^ t; let k := ik.2; let l := max (k - m) (min k (min m j.val)); if d = true then (ρ.1.2 t ik.1, k - l) else
                                       (ρ.2 t ik.1, l)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → ρ.1.1.2 → ρ.1.1.2)) (fun ρ => ℕ → ρ.1.1.1.2 → ρ.1.1.1.2) q18 (Transfer.Prog.push
                                       ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => ℕ → ρ.1.1.2 → ρ.1.1.2) q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                       ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) M) s) b) a) (Rule q51 (Rung M)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q85 (q93.run
                                       (q102.run i))⟩, q105 i⟩, q83 (q93.run (q102.run i))⟩, q94 (q102.run i)⟩, q103 i⟩) q111 q125 :); (Transfer.doneBase q102.stage _ q126 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q102.stage Type ℕ) q127 :) :); (Transfer.discharge _ _ q18 _ _ q101 q129 :) :); (Transfer.discharge _ _ q18 _ _ q92 q130 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q82 (Type 1) Type) q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q82 Type ℕ) q133 :)
                                     let q155 := s * 2 ^ t
                                     let q156 := left q155 k (hval qi1)
                                     have q157 := @ipair._proof_1 I (fixed ℕ) (ieval (ieval a t) i) q156
                                     let q167 := min q155 (hval qi1)
                                     let q168 := min k q167
                                     have q169 := @instMaxHy._proof_1 ℕ Nat.instMax (k - q155) q168
                                     have q208 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
                                       have q206 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                       have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 q10 q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _
                                       (fun ρ => Type) q4 _ (Arr I I) _ (fun i => q2 i → q2 i) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q204 := (fun (q5 : ShelfModel.Sample → ℕ)
                                       (q6 : Rep q1 s q5) => have q202 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 n q7) => have q201 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → ℕ → q2 (q15.run i) → q2 (q15.run i))
                                       (q17 : Rep q15.stage b q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage Type ℕ) :);
                                       have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.models_push _
                                       (fun ρ => Type) q4 _ I _ (fun i => q2 (q15.run i)) q20 (Rep.reidx q3 q15) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _
                                       (fun ρ => Type) q4 _ (Arr I I) _ (fun i => q2 (q15.run i) → q2 (q15.run i)) q19 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q200 := (fun
                                       (q25 : Reidx q15.stage) (q26 : (i : ShelfModel.Sample) → ℕ → q2 (q15.run (q25.run i)) → q2 (q15.run (q25.run i))) (q27 : Rep q25.stage a q26) => have q198 := (fun (q28 : ShelfModel.Sample → ℕ)
                                       (q29 : Rep q25.stage t q28) => have q196 := (fun (q30 : Reidx q25.stage) (q31 : (i : ShelfModel.Sample) → q2 (q15.run (q25.run (q30.run i)))) (q32 : Rep q30.stage i q31) =>
                                       have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q5 (q15.run (q25.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx
                                       (Rep.reidx q6 q15) q25) q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q30.stage) (@Transfer.tr_std q30.stage ℕ
                                       (Nat.cast 2)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q15.run (q25.run (q30.run i)))) q37 (Rep.reidx (Rep.reidx (Rep.reidx q8 q15) q25) q30) :);
                                       have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ n) _ (fun i => Nat.cast 2 ^ q7
                                       (q15.run (q25.run (q30.run i)))) q36 q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat s (2 ^ n)) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                       (fixed ℕ) _ M _ (fun i => q5 (q15.run (q25.run (q30.run i))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) q41 :); have q43 := (Transfer.Prog.models_push _
                                       (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q42 (@Transfer.tr_std q30.stage ℕ 1) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat M 1) _ q43 :);
                                       have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q45 _ (fun i => q5 (q15.run (q25.run (q30.run i))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q30.run i))) + 1)
                                       (@Transfer.Prog.models_empty q30.stage) q44 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q46 :); have q194 := (fun (q33 : ShelfModel.Sample → ℕ) (q34 : Rep q30.stage k q33) =>
                                       have q193 := (fun (q48 : Reidx q30.stage) (q49 : (i : ShelfModel.Sample) → Fin (q5 (q15.run (q25.run (q30.run (q48.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q30.run (q48.run i)))) + 1))
                                       (q50 : Rep q48.stage qi1 q49) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q48.stage)
                                       (@Transfer.tr_std q48.stage Type Bool) :); have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q25) q30) q48 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i =>
                                       q2 (q15.run (q25.run (q30.run (q48.run i))))) (@Transfer.Prog.models_empty q48.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q60
                                       (@Transfer.tr_std q48.stage Type ℕ) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => q2
                                       (q15.run (q25.run (q30.run (q48.run i)))) × ℕ) q58 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _
                                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q48.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx
                                       (Rep.reidx q8 q15) q25) q30) q48)) :); have q65 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q25) q30) q48 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i =>
                                       q5 (q15.run (q25.run (q30.run (q48.run i))))) (@Transfer.Prog.models_empty q48.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ n) _ (fun i => Nat.cast 2 ^ q7
                                       (q15.run (q25.run (q30.run (q48.run i))))) q66 q64 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat s (2 ^ n)) _ q67 :); have q69 := (Transfer.Prog.models_push _
                                       (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q5 (q15.run (q25.run (q30.run (q48.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q30.run (q48.run i))))) (@Transfer.Prog.models_empty q48.stage) q68 :);
                                       have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q69 (@Transfer.tr_std q48.stage ℕ 1) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@instAddHy._proof_1 ℕ instAddNat M 1) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q45 _ (fun i => q5 (q15.run (q25.run (q30.run (q48.run i)))) * Nat.cast 2 ^ q7
                                       (q15.run (q25.run (q30.run (q48.run i)))) + 1) (@Transfer.Prog.models_empty q48.stage) q71 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q72 :);
                                       have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Rung M) _ (fun i => Fin (q5 (q15.run (q25.run (q30.run (q48.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q30.run (q48.run i)))) + 1))
                                       (@Transfer.Prog.models_empty q48.stage) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q52 _ (fun i => Bool → q2 (q15.run (q25.run (q30.run (q48.run i)))) × ℕ) q74
                                       (@Transfer.Prog.rep_readType _ _ _ _ _ q63) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q48.stage)
                                       (@Transfer.tr_std q48.stage Type ℕ) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => q2 (q15.run (q25.run (q30.run (q48.run i)))) × ℕ)
                                       (@Transfer.Prog.models_empty q48.stage) q62 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q75 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _
                                       (fun i => Fin (q5 (q15.run (q25.run (q30.run (q48.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q30.run (q48.run i)))) + 1) → Bool → q2 (q15.run (q25.run (q30.run (q48.run i)))) × ℕ) q77 q78 :);
                                       have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q54 _ (fun i => q2 (q15.run (q25.run (q30.run
                                       (q48.run i)))) × ℕ → Fin (q5 (q15.run (q25.run (q30.run (q48.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q30.run (q48.run i)))) + 1) → Bool → q2 (q15.run (q25.run (q30.run
                                       (q48.run i)))) × ℕ) q76 q80 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q5 (q15.run (q25.run (q30.run (q48.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run
                                       (q30.run (q48.run i))))) q60 q68 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q5 (q15.run (q25.run (q30.run (q48.run i))))) q136 q65 :); have q138 := (Rep.reidx
                                       (@Rep.reidx _ q18 _ b _ (@Rep.reidx _ q18 _ b q16 q17 q25) q30) q48 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.2 → ρ.1.1.2) q18 _ b _ (fun i => q16 (q25.run (q30.run
                                       (q48.run i)))) q137 q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.1.2 → ρ.1.1.1.2) q18 _ a _ (fun i => q26 (q30.run (q48.run i))) q139 (@Rep.reidx _ q18 _ a _
                                       (@Rep.reidx _ q18 _ a q26 q27 q30) q48) :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q135) _ q140 :); have q142 := (@Transfer.Prog.models_push q48.stage
                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) q54) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                       Type) q4 Transfer.Prog.empty (fixed ℕ)) q54) (rule a b s M) (fun i => ⟨⟨PUnit.unit, ℕ⟩, q2 (q15.run (q25.run (q30.run (q48.run i)))) × ℕ → Fin (q5 (q15.run (q25.run (q30.run
                                       (q48.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q30.run (q48.run i)))) + 1) → Bool → q2 (q15.run (q25.run (q30.run (q48.run i)))) × ℕ⟩) (fun i t ik j d =>
                                       have m := q5 (q15.run (q25.run (q30.run (q48.run i)))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q30.run (q48.run i))) t ik.1, k - l) else
                                       (q26 (q30.run (q48.run i)) t ik.1, l)) q81 q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ t _ (fun i => q28 (q30.run (q48.run i))) q142 (Rep.reidx
                                       (Rep.reidx q29 q30) q48) :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q54 (rule a b s M) t) _ q143 :); have q145 := (@Transfer.Prog.models_push q48.stage
                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q54 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                       Type) q4 Transfer.Prog.empty q51) q53) q55 (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q25.run (q30.run (q48.run i)))) × ℕ⟩, Fin (q5 (q15.run (q25.run (q30.run (q48.run i)))) * Nat.cast 2 ^ q7 (q15.run
                                       (q25.run (q30.run (q48.run i)))) + 1) → Bool → q2 (q15.run (q25.run (q30.run (q48.run i)))) × ℕ⟩) (fun i ik j d => have m := q5 (q15.run (q25.run (q30.run (q48.run i)))) * 2 ^ q28 (q30.run
                                       (q48.run i)); have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q16 (q25.run (q30.run (q48.run i))) (q28 (q30.run (q48.run i))) ik.1, k - l) else (q26 (q30.run (q48.run i))
                                       (q28 (q30.run (q48.run i))) ik.1, l)) q79 q144 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I (fixed ℕ) i k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _
                                       (@Transfer.Prog.models_push _ _ _ I _ i _ _ q61 (@Rep.reidx _ I _ i q31 q32 q48)) (@Rep.reidx _ _ _ k q33 q34 q48)) :); have q147 := (@Transfer.Prog.models_push q48.stage
                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q51 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q54 (Transfer.Prog.push
                                       ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q51) q53) q55) (ipair i k) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q25.run (q30.run
                                       (q48.run i)))) × ℕ⟩, Fin (q5 (q15.run (q25.run (q30.run (q48.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q30.run (q48.run i)))) + 1) → Bool → q2 (q15.run (q25.run (q30.run
                                       (q48.run i)))) × ℕ⟩, fun ik j d => have m := q5 (q15.run (q25.run (q30.run (q48.run i)))) * 2 ^ q28 (q30.run (q48.run i)); have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then
                                       (q16 (q25.run (q30.run (q48.run i))) (q28 (q30.run (q48.run i))) ik.1, k - l) else (q26 (q30.run (q48.run i)) (q28 (q30.run (q48.run i))) ik.1, l)⟩) (fun i => (q31 (q48.run i), q33
                                       (q48.run i))) q145 q146 :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q51 q53 q55 (ipair i k)) _ q147 :); have q149 := (@Transfer.Prog.models_push q48.stage
                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q53 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty
                                       (Rung M)) q52) q56 (fun i => ⟨⟨PUnit.unit, Fin (q5 (q15.run (q25.run (q30.run (q48.run i)))) * Nat.cast 2 ^ q7 (q15.run (q25.run (q30.run (q48.run i)))) + 1)⟩, Bool → q2 (q15.run (q25.run (q30.run
                                       (q48.run i)))) × ℕ⟩) (fun i j d => have m := q5 (q15.run (q25.run (q30.run (q48.run i)))) * 2 ^ q28 (q30.run (q48.run i)); have k := (q31 (q48.run i), q33 (q48.run i)).2; have l := max (k - m) (min k
                                       (min m j.val)); if d = true then (q16 (q25.run (q30.run (q48.run i))) (q28 (q30.run (q48.run i))) (q31 (q48.run i), q33 (q48.run i)).1, k - l) else (q26 (q30.run (q48.run i)) (q28 (q30.run
                                       (q48.run i))) (q31 (q48.run i), q33 (q48.run i)).1, l)) q75 q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Rung M) _ qi1 _ q49 q149 q50 :);
                                       have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Rung M) q52 q56 qi1) _ q150 :); have q152 := (@Transfer.Prog.models_push q48.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                       ρ.1.2 → ρ.2) q52 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed Bool)) q51) q57 (fun i =>
                                       ⟨⟨PUnit.unit, Bool⟩, q2 (q15.run (q25.run (q30.run (q48.run i)))) × ℕ⟩) (fun i d => have m := q5 (q15.run (q25.run (q30.run (q48.run i)))) * 2 ^ q28 (q30.run (q48.run i));
                                       have k := (q31 (q48.run i), q33 (q48.run i)).2; have l := max (k - m) (min k (min m (q49 i).val)); if d = true then (q16 (q25.run (q30.run (q48.run i))) (q28 (q30.run (q48.run i))) (q31
                                       (q48.run i), q33 (q48.run i)).1, k - l) else (q26 (q30.run (q48.run i)) (q28 (q30.run (q48.run i))) (q31 (q48.run i), q33 (q48.run i)).1, l)) q63 q151 :);
                                       have q153 := (@Transfer.Prog.models_push q48.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed Bool) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                       (fun ρ => ρ.1.2 → ρ.2) q52 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed Bool)) q51) q57) lft (fun i =>
                                       ⟨⟨⟨PUnit.unit, Bool⟩, q2 (q15.run (q25.run (q30.run (q48.run i)))) × ℕ⟩, fun d => have m := q5 (q15.run (q25.run (q30.run (q48.run i)))) * 2 ^ q28 (q30.run (q48.run i));
                                       have k := (q31 (q48.run i), q33 (q48.run i)).2; have l := max (k - m) (min k (min m (q49 i).val)); if d = true then (q16 (q25.run (q30.run (q48.run i))) (q28 (q30.run (q48.run i))) (q31
                                       (q48.run i), q33 (q48.run i)).1, k - l) else (q26 (q30.run (q48.run i)) (q28 (q30.run (q48.run i))) (q31 (q48.run i), q33 (q48.run i)).1, l)⟩) (fun i => false) q152
                                       (@Transfer.tr_std q48.stage Bool false) :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed Bool) q51 q57 lft) _ q153 :); have q158 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type) q4 _ (Arr I I) _ (fun i => q2 (q15.run (q25.run (q30.run (q48.run i)))) → q2 (q15.run (q25.run (q30.run (q48.run i))))) q76 (@Transfer.Prog.rep_readType _ _ _ _ _
                                       (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ q60 q59)) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (Arr I I)) _ a _ (fun i => q26 (q30.run (q48.run i))) q158
                                       (Rep.reidx (@Rep.reidx _ q18 _ a q26 q27 q30) q48) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ t _ (fun i => q28 (q30.run (q48.run i))) q159 (Rep.reidx
                                       (Rep.reidx q29 q30) q48) :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (Arr I I) a t) _ q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
                                       (fun i => q2 (q15.run (q25.run (q30.run (q48.run i))))) q60 q59 :); have q163 := (@Transfer.Prog.models_push q48.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I I)
                                       (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) I) (ieval a t) (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q25.run
                                       (q30.run (q48.run i))))⟩, q2 (q15.run (q25.run (q30.run (q48.run i))))⟩) (fun i => q26 (q30.run (q48.run i)) (q28 (q30.run (q48.run i)))) q162 q161 :); have q164 := (Transfer.Prog.models_push _
                                       (fun ρ => ρ.1.1.2) I _ i _ (fun i => q31 (q48.run i)) q163 (Rep.reidx q32 q48) :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I I (ieval a t) i) _ q164 :);
                                       have q166 := (@Transfer.Prog.models_push q48.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (fixed ℕ)) (ieval (ieval a t) i) (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q25.run (q30.run (q48.run i))))⟩, ℕ⟩) (fun i => q26
                                       (q30.run (q48.run i)) (q28 (q30.run (q48.run i))) (q31 (q48.run i))) q61 q165 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q33 (q48.run i))
                                       (@Transfer.Prog.models_empty q48.stage) (Rep.reidx q34 q48) :); have q171 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _
                                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q48.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx (Rep.reidx q29 q30) q48)) :);
                                       have q172 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ t) _ (fun i => Nat.cast 2 ^ q28 (q30.run (q48.run i))) q66 q171 :); have q173 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@instMulHy._proof_1 ℕ instMulNat s (2 ^ t)) _ q172 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q155 _ (fun i => q5 (q15.run (q25.run (q30.run
                                       (q48.run i)))) * Nat.cast 2 ^ q28 (q30.run (q48.run i))) q170 q173 :); have q175 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat k q155) _ q174 :);
                                       have q176 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k - q155) _ (fun i => q33 (q48.run i) - q5 (q15.run (q25.run (q30.run (q48.run i)))) * Nat.cast 2 ^ q28 (q30.run (q48.run i)))
                                       (@Transfer.Prog.models_empty q48.stage) q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q45) _ qi1 _ q49 q72 q50 :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@hval._proof_1 q45 qi1) _ q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q155 _ (fun i => q5 (q15.run (q25.run (q30.run (q48.run i)))) * Nat.cast 2 ^ q28 (q30.run
                                       (q48.run i))) (@Transfer.Prog.models_empty q48.stage) q173 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval qi1) _ (fun i => (q49 i).val) q179 q178 :);
                                       have q181 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat q155 (hval qi1)) _ q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q167 _ (fun i => min (q5
                                       (q15.run (q25.run (q30.run (q48.run i)))) * Nat.cast 2 ^ q28 (q30.run (q48.run i))) (q49 i).val) q170 q181 :); have q183 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@instMinHy._proof_1 ℕ instMinNat k q167) _ q182 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q168 _ (fun i => min (q33 (q48.run i)) (min (q5 (q15.run (q25.run (q30.run
                                       (q48.run i)))) * Nat.cast 2 ^ q28 (q30.run (q48.run i))) (q49 i).val)) q176 q183 :); have q185 := (@Transfer.Prog.models_push q48.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ =>
                                       ρ.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                       Type) q4 Transfer.Prog.empty I) (fixed ℕ)) (ieval (ieval a t) i)) q156 (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q25.run (q30.run (q48.run i))))⟩, ℕ⟩, q26 (q30.run (q48.run i)) (q28 (q30.run (q48.run i)))
                                       (q31 (q48.run i))⟩) (fun i => max (q33 (q48.run i) - q5 (q15.run (q25.run (q30.run (q48.run i)))) * Nat.cast 2 ^ q28 (q30.run (q48.run i))) (min (q33 (q48.run i)) (min (q5 (q15.run (q25.run (q30.run
                                       (q48.run i)))) * Nat.cast 2 ^ q28 (q30.run (q48.run i))) (q49 i).val))) q166 (Transfer.Prog.rep_read _ _ _ _ _ q169 _ q184) :); have q186 := (Transfer.tr_eq _ _ (ieval q57 lft) (ipair (ieval
                                       (ieval a t) i) q156) _ _ q154 (Transfer.Prog.rep_read _ _ _ _ _ q157 _ q185) :); have q191 := (fun (q187 : ShelfModel.Sample) => let q188 := (q30.run (q48.run q187) :); let q189 := (q15.run
                                       (q25.run q188) :); (@q0 (q2 q189) (q5 q189) (q7 q189) (q16 (q25.run q188)) (q26 q188) (q28 q188) (q31 (q48.run q187)) (q33 (q48.run q187)) (q49 q187) :) :); (Transfer.doneBase q48.stage _
                                       (Transfer.finish _ _ q186 q191) :) :); (Transfer.discharge _ _ (Rung M) _ _ q47 q193 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30.stage Type ℕ) q194 :) :);
                                       (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q15) q25) q196 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℕ) q198 :) :);
                                       (Transfer.discharge _ _ q18 _ _ q24 q200 :) :); (Transfer.discharge _ _ q18 _ _ q14 q201 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q202 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q204 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q206 :)
                                     exact Transfer.doneClose _ _ q208); rename_i qc1 qc0; clear I run n w a b X lX bX s light kind m M sp m0 bound qc1 this U lU r A prop mk Y y t tn i mt tn' j z k qc0; intro I s n b a t i k _)
                               | (suffices q0 : ∀ {I : Type} (s n : ℕ) (b a : ℕ → I → I) (t : ℕ) (i : I) (k : ℕ) (x : Fin (s * Nat.cast 2 ^ n + 1)), (fun t ik j d => have m := s * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (b t ik.1, k - l) else (a t ik.1, l)) t (i, k) x true = (b t i, k - max (k - s * Nat.cast 2 ^ t) (min k (min (s * Nat.cast 2 ^ t) x.val))) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     let q4 := GermKit.U.standard Type
                                     let q10 := Arr I I
                                     let q19 := Link I
                                     have q36 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q46 := M + 1
                                     let q52 := ProdObj I (fixed ℕ)
                                     let q53 := Arr (fixed Bool) q52
                                     let q54 := Arr (Rung M) q53
                                     let q55 := Arr q52 q54
                                     let q56 := ieval (rule a b s M) t
                                     let q57 := ieval q56 (ipair i k)
                                     let q58 := ieval q57 qi1
                                     have q136 := fun (q83 : ShelfModel.Stage) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q83) (@Transfer.tr_std q83 Type ℕ) :);
                                       have q134 := (fun (q84 : ShelfModel.Sample → ℕ) (q85 : Rep q83 s q84) => have q132 := (fun (q86 : ShelfModel.Sample → Type) (q87 : Rep q83 I q86) => have q89 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type) q4 _ I _ q86 (@Transfer.Prog.models_empty q83) q87 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q86 q89 q87 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                       ρ.1.2 → ρ.2) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q86 i → q86 i) q88 q91 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                       ρ.1.2 → ρ.2) _ _ q92 :); have q131 := (fun (q94 : Reidx q83) (q95 : (i : ShelfModel.Sample) → ℕ → q86 (q94.run i) → q86 (q94.run i)) (q96 : Rep q94.stage b q95) =>
                                       have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q94.stage) (@Transfer.tr_std q94.stage Type ℕ) :);
                                       have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q86 (q94.run i)) (@Transfer.Prog.models_empty q94.stage) (Rep.reidx q87 q94) :); have q99 := (Transfer.Prog.models_push _
                                       (fun ρ => Type) q4 _ I _ (fun i => q86 (q94.run i)) q98 (Rep.reidx q87 q94) :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _
                                       (fun ρ => Type) q4 _ q10 _ (fun i => q86 (q94.run i) → q86 (q94.run i)) q97 q100 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q101 :); have q130 := (fun
                                       (q103 : Reidx q94.stage) (q104 : (i : ShelfModel.Sample) → ℕ → q86 (q94.run (q103.run i)) → q86 (q94.run (q103.run i))) (q105 : Rep q103.stage a q104) => have q108 := (Transfer.Prog.models_push _
                                       (fun ρ => Type) q4 _ I _ (fun i => q86 (q94.run (q103.run i))) (@Transfer.Prog.models_empty q103.stage) (Rep.reidx (Rep.reidx q87 q94) q103) :); have q113 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q103.stage) (@Transfer.tr_std q103.stage Type ℕ) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q52 _ (fun i => q86
                                       (q94.run (q103.run i)) × ℕ) (@Transfer.Prog.models_empty q103.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q108 (@Transfer.tr_std q103.stage Type ℕ))) :);
                                       have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q103.stage) (@Transfer.tr_std q103.stage Type Bool) :);
                                       have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q52 _ (fun i => q86 (q94.run (q103.run i)) × ℕ) q118 (@Transfer.Prog.rep_readType _ _ _ _ _
                                       (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q108 (@Transfer.tr_std q103.stage Type ℕ))) :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q119 :); have q128 := (fun
                                       (q106 : ShelfModel.Sample → ℕ) (q107 : Rep q103.stage M q106) => have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ q106 q108 q107 :); have q110 := (Transfer.Prog.models_push _
                                       (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q84 (q94.run (q103.run i))) q109 (Rep.reidx (Rep.reidx q85 q94) q103) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.2 → ρ.1.1.2) q19 _ b _
                                       (fun i => q95 (q103.run i)) q110 (@Rep.reidx _ q19 _ b q95 q96 q103) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.1.2 → ρ.1.1.1.2) q19 _ a _ q104 q111 q105 :);
                                       have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q46 _ (fun i => q106 i + 1) (@Transfer.Prog.models_empty q103.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
                                       (@instAddHy._proof_1 ℕ instAddNat M 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ M _ q106 (@Transfer.Prog.models_empty q103.stage) q107)
                                       (@Transfer.tr_std _ ℕ _))) :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Rung M) _ (fun i => Fin
                                       (q106 i + 1)) (@Transfer.Prog.models_empty q103.stage) q116 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => Bool → q86 (q94.run (q103.run i)) × ℕ) q117 q120 :);
                                       have q122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q54 _ (fun i => Fin (q106 i + 1) → Bool → q86 (q94.run
                                       (q103.run i)) × ℕ) q114 q122 :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q55 _ (fun i => q86
                                       (q94.run (q103.run i)) × ℕ → Fin (q106 i + 1) → Bool → q86 (q94.run (q103.run i)) × ℕ) q113 q124 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q125 :);
                                       have q127 := (@Transfer.Prog.fits q103.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → ρ.1.1.2 → ρ.1.1.2)) × (ℕ → ρ.1.1.1.2 → ρ.1.1.1.2)) (fun ρ => ℕ → ρ.1.1.1.1.2 × ℕ → Fin
                                       (ρ.1.1.1.2 + 1) → Bool → ρ.1.1.1.1.2 × ℕ) (fun ρ t ik j d => let m := ρ.1.1.2 * 2 ^ t; let k := ik.2; let l := max (k - m) (min k (min m j.val)); if d = true then (ρ.1.2 t ik.1, k - l) else
                                       (ρ.2 t ik.1, l)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (ℕ → ρ.1.1.2 → ρ.1.1.2)) (fun ρ => ℕ → ρ.1.1.1.2 → ρ.1.1.1.2) q19 (Transfer.Prog.push
                                       ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => ℕ → ρ.1.1.2 → ρ.1.1.2) q19 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                       ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) M) s) b) a) (Rule q52 (Rung M)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q86 (q94.run
                                       (q103.run i))⟩, q106 i⟩, q84 (q94.run (q103.run i))⟩, q95 (q103.run i)⟩, q104 i⟩) q112 q126 :); (Transfer.doneBase q103.stage _ q127 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q103.stage Type ℕ) q128 :) :); (Transfer.discharge _ _ q19 _ _ q102 q130 :) :); (Transfer.discharge _ _ q19 _ _ q93 q131 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q83 (Type 1) Type) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83 Type ℕ) q134 :)
                                     let q156 := s * 2 ^ t
                                     let q157 := right q156 k (hval qi1)
                                     have q158 := @ipair._proof_1 I (fixed ℕ) (ieval (ieval b t) i) q157
                                     let q168 := left q156 k (hval qi1)
                                     let q170 := min q156 (hval qi1)
                                     let q171 := min k q170
                                     have q172 := @instMaxHy._proof_1 ℕ Nat.instMax (k - q156) q171
                                     have q212 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
                                       have q210 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                       have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 q11 q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _
                                       (fun ρ => Type) q4 _ q10 _ (fun i => q2 i → q2 i) q9 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q208 := (fun (q5 : ShelfModel.Sample → ℕ)
                                       (q6 : Rep q1 s q5) => have q206 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 n q7) => have q205 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → ℕ → q2 (q16.run i) → q2 (q16.run i))
                                       (q18 : Rep q16.stage b q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage Type ℕ) :);
                                       have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q22 := (Transfer.Prog.models_push _
                                       (fun ρ => Type) q4 _ I _ (fun i => q2 (q16.run i)) q21 (Rep.reidx q3 q16) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _
                                       (fun ρ => Type) q4 _ q10 _ (fun i => q2 (q16.run i) → q2 (q16.run i)) q20 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q204 := (fun (q26 : Reidx q16.stage)
                                       (q27 : (i : ShelfModel.Sample) → ℕ → q2 (q16.run (q26.run i)) → q2 (q16.run (q26.run i))) (q28 : Rep q26.stage a q27) => have q202 := (fun (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q26.stage t q29) =>
                                       have q200 := (fun (q31 : Reidx q26.stage) (q32 : (i : ShelfModel.Sample) → q2 (q16.run (q26.run (q31.run i)))) (q33 : Rep q31.stage i q32) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                       (fixed ℕ) _ s _ (fun i => q5 (q16.run (q26.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q26) q31) :); have q38 := (Transfer.Prog.models_push _
                                       (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q31.stage) (@Transfer.tr_std q31.stage ℕ (Nat.cast 2)) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                       (fixed ℕ) _ n _ (fun i => q7 (q16.run (q26.run (q31.run i)))) q38 (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q26) q31) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ n) _ (fun i => Nat.cast 2 ^ q7 (q16.run (q26.run (q31.run i)))) q37 q40 :);
                                       have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat s (2 ^ n)) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q5 (q16.run (q26.run
                                       (q31.run i))) * Nat.cast 2 ^ q7 (q16.run (q26.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q43
                                       (@Transfer.tr_std q31.stage ℕ 1) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat M 1) _ q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                       (fixed ℕ) _ q46 _ (fun i => q5 (q16.run (q26.run (q31.run i))) * Nat.cast 2 ^ q7 (q16.run (q26.run (q31.run i))) + 1) (@Transfer.Prog.models_empty q31.stage) q45 :);
                                       have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q47 :); have q198 := (fun (q34 : ShelfModel.Sample → ℕ) (q35 : Rep q31.stage k q34) => have q197 := (fun (q49 : Reidx q31.stage)
                                       (q50 : (i : ShelfModel.Sample) → Fin (q5 (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q7 (q16.run (q26.run (q31.run (q49.run i)))) + 1)) (q51 : Rep q49.stage qi1 q50) =>
                                       have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q49.stage) (@Transfer.tr_std q49.stage Type Bool) :); have q60 := (Rep.reidx
                                       (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q26) q31) q49 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q16.run (q26.run (q31.run (q49.run i)))))
                                       (@Transfer.Prog.models_empty q49.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q61 (@Transfer.tr_std q49.stage Type ℕ) :);
                                       have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q52 _ (fun i => q2 (q16.run (q26.run (q31.run
                                       (q49.run i)))) × ℕ) q59 q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
                                       (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q49.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q26) q31) q49)) :); have q66 := (Rep.reidx
                                       (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q26) q31) q49 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q5 (q16.run (q26.run (q31.run (q49.run i)))))
                                       (@Transfer.Prog.models_empty q49.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ n) _ (fun i => Nat.cast 2 ^ q7 (q16.run (q26.run (q31.run
                                       (q49.run i))))) q67 q65 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat s (2 ^ n)) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _
                                       (fun i => q5 (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q7 (q16.run (q26.run (q31.run (q49.run i))))) (@Transfer.Prog.models_empty q49.stage) q69 :);
                                       have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q70 (@Transfer.tr_std q49.stage ℕ 1) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@instAddHy._proof_1 ℕ instAddNat M 1) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q46 _ (fun i => q5 (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q7
                                       (q16.run (q26.run (q31.run (q49.run i)))) + 1) (@Transfer.Prog.models_empty q49.stage) q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q73 :);
                                       have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Rung M) _ (fun i => Fin (q5 (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q7 (q16.run (q26.run (q31.run (q49.run i)))) + 1))
                                       (@Transfer.Prog.models_empty q49.stage) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => Bool → q2 (q16.run (q26.run (q31.run (q49.run i)))) × ℕ) q75
                                       (@Transfer.Prog.rep_readType _ _ _ _ _ q64) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q49.stage)
                                       (@Transfer.tr_std q49.stage Type ℕ) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q52 _ (fun i => q2 (q16.run (q26.run (q31.run (q49.run i)))) × ℕ)
                                       (@Transfer.Prog.models_empty q49.stage) q63 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q54 _
                                       (fun i => Fin (q5 (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q7 (q16.run (q26.run (q31.run (q49.run i)))) + 1) → Bool → q2 (q16.run (q26.run (q31.run (q49.run i)))) × ℕ) q78 q79 :);
                                       have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q55 _ (fun i => q2 (q16.run (q26.run (q31.run
                                       (q49.run i)))) × ℕ → Fin (q5 (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q7 (q16.run (q26.run (q31.run (q49.run i)))) + 1) → Bool → q2 (q16.run (q26.run (q31.run
                                       (q49.run i)))) × ℕ) q77 q81 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q5 (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q7 (q16.run (q26.run
                                       (q31.run (q49.run i))))) q61 q69 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q5 (q16.run (q26.run (q31.run (q49.run i))))) q137 q66 :); have q139 := (Rep.reidx
                                       (@Rep.reidx _ q19 _ b _ (@Rep.reidx _ q19 _ b q17 q18 q26) q31) q49 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.2 → ρ.1.1.2) q19 _ b _ (fun i => q17 (q26.run (q31.run
                                       (q49.run i)))) q138 q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.1.1.2 → ρ.1.1.1.2) q19 _ a _ (fun i => q27 (q31.run (q49.run i))) q140 (@Rep.reidx _ q19 _ a _
                                       (@Rep.reidx _ q19 _ a q27 q28 q31) q49) :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q136) _ q141 :); have q143 := (@Transfer.Prog.models_push q49.stage
                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) q55) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                       Type) q4 Transfer.Prog.empty (fixed ℕ)) q55) (rule a b s M) (fun i => ⟨⟨PUnit.unit, ℕ⟩, q2 (q16.run (q26.run (q31.run (q49.run i)))) × ℕ → Fin (q5 (q16.run (q26.run (q31.run
                                       (q49.run i)))) * Nat.cast 2 ^ q7 (q16.run (q26.run (q31.run (q49.run i)))) + 1) → Bool → q2 (q16.run (q26.run (q31.run (q49.run i)))) × ℕ⟩) (fun i t ik j d =>
                                       have m := q5 (q16.run (q26.run (q31.run (q49.run i)))) * 2 ^ t; have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q17 (q26.run (q31.run (q49.run i))) t ik.1, k - l) else
                                       (q27 (q31.run (q49.run i)) t ik.1, l)) q82 q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ t _ (fun i => q29 (q31.run (q49.run i))) q143 (Rep.reidx
                                       (Rep.reidx q30 q31) q49) :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q55 (rule a b s M) t) _ q144 :); have q146 := (@Transfer.Prog.models_push q49.stage
                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q55 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                       Type) q4 Transfer.Prog.empty q52) q54) q56 (fun i => ⟨⟨PUnit.unit, q2 (q16.run (q26.run (q31.run (q49.run i)))) × ℕ⟩, Fin (q5 (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q7 (q16.run
                                       (q26.run (q31.run (q49.run i)))) + 1) → Bool → q2 (q16.run (q26.run (q31.run (q49.run i)))) × ℕ⟩) (fun i ik j d => have m := q5 (q16.run (q26.run (q31.run (q49.run i)))) * 2 ^ q29 (q31.run
                                       (q49.run i)); have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then (q17 (q26.run (q31.run (q49.run i))) (q29 (q31.run (q49.run i))) ik.1, k - l) else (q27 (q31.run (q49.run i))
                                       (q29 (q31.run (q49.run i))) ik.1, l)) q80 q145 :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I (fixed ℕ) i k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _
                                       (@Transfer.Prog.models_push _ _ _ I _ i _ _ q62 (@Rep.reidx _ I _ i q32 q33 q49)) (@Rep.reidx _ _ _ k q34 q35 q49)) :); have q148 := (@Transfer.Prog.models_push q49.stage
                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q52 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q55 (Transfer.Prog.push
                                       ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q52) q54) q56) (ipair i k) (fun i => ⟨⟨⟨PUnit.unit, q2 (q16.run (q26.run (q31.run
                                       (q49.run i)))) × ℕ⟩, Fin (q5 (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q7 (q16.run (q26.run (q31.run (q49.run i)))) + 1) → Bool → q2 (q16.run (q26.run (q31.run
                                       (q49.run i)))) × ℕ⟩, fun ik j d => have m := q5 (q16.run (q26.run (q31.run (q49.run i)))) * 2 ^ q29 (q31.run (q49.run i)); have k := ik.2; have l := max (k - m) (min k (min m j.val)); if d = true then
                                       (q17 (q26.run (q31.run (q49.run i))) (q29 (q31.run (q49.run i))) ik.1, k - l) else (q27 (q31.run (q49.run i)) (q29 (q31.run (q49.run i))) ik.1, l)⟩) (fun i => (q32 (q49.run i), q34
                                       (q49.run i))) q146 q147 :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q52 q54 q56 (ipair i k)) _ q148 :); have q150 := (@Transfer.Prog.models_push q49.stage
                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q54 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty
                                       (Rung M)) q53) q57 (fun i => ⟨⟨PUnit.unit, Fin (q5 (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q7 (q16.run (q26.run (q31.run (q49.run i)))) + 1)⟩, Bool → q2 (q16.run (q26.run (q31.run
                                       (q49.run i)))) × ℕ⟩) (fun i j d => have m := q5 (q16.run (q26.run (q31.run (q49.run i)))) * 2 ^ q29 (q31.run (q49.run i)); have k := (q32 (q49.run i), q34 (q49.run i)).2; have l := max (k - m) (min k
                                       (min m j.val)); if d = true then (q17 (q26.run (q31.run (q49.run i))) (q29 (q31.run (q49.run i))) (q32 (q49.run i), q34 (q49.run i)).1, k - l) else (q27 (q31.run (q49.run i)) (q29 (q31.run
                                       (q49.run i))) (q32 (q49.run i), q34 (q49.run i)).1, l)) q76 q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Rung M) _ qi1 _ q50 q150 q51 :);
                                       have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Rung M) q53 q57 qi1) _ q151 :); have q153 := (@Transfer.Prog.models_push q49.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                       ρ.1.2 → ρ.2) q53 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed Bool)) q52) q58 (fun i =>
                                       ⟨⟨PUnit.unit, Bool⟩, q2 (q16.run (q26.run (q31.run (q49.run i)))) × ℕ⟩) (fun i d => have m := q5 (q16.run (q26.run (q31.run (q49.run i)))) * 2 ^ q29 (q31.run (q49.run i));
                                       have k := (q32 (q49.run i), q34 (q49.run i)).2; have l := max (k - m) (min k (min m (q50 i).val)); if d = true then (q17 (q26.run (q31.run (q49.run i))) (q29 (q31.run (q49.run i))) (q32
                                       (q49.run i), q34 (q49.run i)).1, k - l) else (q27 (q31.run (q49.run i)) (q29 (q31.run (q49.run i))) (q32 (q49.run i), q34 (q49.run i)).1, l)) q64 q152 :);
                                       have q154 := (@Transfer.Prog.models_push q49.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed Bool) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                       (fun ρ => ρ.1.2 → ρ.2) q53 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed Bool)) q52) q58) rgt (fun i =>
                                       ⟨⟨⟨PUnit.unit, Bool⟩, q2 (q16.run (q26.run (q31.run (q49.run i)))) × ℕ⟩, fun d => have m := q5 (q16.run (q26.run (q31.run (q49.run i)))) * 2 ^ q29 (q31.run (q49.run i));
                                       have k := (q32 (q49.run i), q34 (q49.run i)).2; have l := max (k - m) (min k (min m (q50 i).val)); if d = true then (q17 (q26.run (q31.run (q49.run i))) (q29 (q31.run (q49.run i))) (q32
                                       (q49.run i), q34 (q49.run i)).1, k - l) else (q27 (q31.run (q49.run i)) (q29 (q31.run (q49.run i))) (q32 (q49.run i), q34 (q49.run i)).1, l)⟩) (fun i => true) q153
                                       (@Transfer.tr_std q49.stage Bool true) :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed Bool) q52 q58 rgt) _ q154 :); have q159 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type) q4 _ q10 _ (fun i => q2 (q16.run (q26.run (q31.run (q49.run i)))) → q2 (q16.run (q26.run (q31.run (q49.run i))))) q77 (@Transfer.Prog.rep_readType _ _ _ _ _
                                       (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ q61 q60)) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) q10) _ b _ (fun i => q17 (q26.run (q31.run
                                       (q49.run i)))) q159 q139 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ t _ (fun i => q29 (q31.run (q49.run i))) q160 (Rep.reidx (Rep.reidx q30 q31) q49) :);
                                       have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q10 b t) _ q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q16.run (q26.run (q31.run
                                       (q49.run i))))) q61 q60 :); have q164 := (@Transfer.Prog.models_push q49.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                       Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) I) (ieval b t) (fun i => ⟨⟨PUnit.unit, q2 (q16.run (q26.run (q31.run (q49.run i))))⟩, q2 (q16.run (q26.run (q31.run
                                       (q49.run i))))⟩) (fun i => q17 (q26.run (q31.run (q49.run i))) (q29 (q31.run (q49.run i)))) q163 q162 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q32
                                       (q49.run i)) q164 (Rep.reidx q33 q49) :); have q166 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I I (ieval b t) i) _ q165 :); have q167 := (@Transfer.Prog.models_push q49.stage
                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I)
                                       (fixed ℕ)) (ieval (ieval b t) i) (fun i => ⟨⟨PUnit.unit, q2 (q16.run (q26.run (q31.run (q49.run i))))⟩, ℕ⟩) (fun i => q17 (q26.run (q31.run (q49.run i))) (q29 (q31.run (q49.run i))) (q32
                                       (q49.run i))) q62 q166 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q34 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q35 q49) :);
                                       have q173 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                       (@Transfer.Prog.models_empty q49.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx (Rep.reidx q30 q31) q49)) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ t) _ (fun i =>
                                       Nat.cast 2 ^ q29 (q31.run (q49.run i))) q67 q173 :); have q175 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat s (2 ^ t)) _ q174 :); have q176 := (Transfer.Prog.models_push _
                                       (fun ρ => ℕ) (fixed ℕ) _ q156 _ (fun i => q5 (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q29 (q31.run (q49.run i))) q169 q175 :); have q177 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@instSubHy._proof_1 ℕ instSubNat k q156) _ q176 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k - q156) _ (fun i => q34 (q49.run i) - q5 (q16.run (q26.run (q31.run
                                       (q49.run i)))) * Nat.cast 2 ^ q29 (q31.run (q49.run i))) (@Transfer.Prog.models_empty q49.stage) q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q46) _ qi1 _ q50 q73 q51 :);
                                       have q180 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q46 qi1) _ q179 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q156 _ (fun i => q5 (q16.run (q26.run (q31.run
                                       (q49.run i)))) * Nat.cast 2 ^ q29 (q31.run (q49.run i))) (@Transfer.Prog.models_empty q49.stage) q175 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval qi1) _ (fun i =>
                                       (q50 i).val) q181 q180 :); have q183 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat q156 (hval qi1)) _ q182 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                       (fixed ℕ) _ q170 _ (fun i => min (q5 (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q29 (q31.run (q49.run i))) (q50 i).val) q169 q183 :); have q185 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@instMinHy._proof_1 ℕ instMinNat k q170) _ q184 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q171 _ (fun i => min (q34 (q49.run i)) (min (q5 (q16.run (q26.run (q31.run
                                       (q49.run i)))) * Nat.cast 2 ^ q29 (q31.run (q49.run i))) (q50 i).val)) q178 q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q168 _ (fun i => max (q34 (q49.run i) - q5
                                       (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q29 (q31.run (q49.run i))) (min (q34 (q49.run i)) (min (q5 (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q29 (q31.run (q49.run i)))
                                       (q50 i).val))) q169 (Transfer.Prog.rep_read _ _ _ _ _ q172 _ q186) :); have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat k q168) _ q187 :);
                                       have q189 := (@Transfer.Prog.models_push q49.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                       ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (fixed ℕ)) (ieval (ieval b t) i)) q157 (fun i =>
                                       ⟨⟨⟨PUnit.unit, q2 (q16.run (q26.run (q31.run (q49.run i))))⟩, ℕ⟩, q17 (q26.run (q31.run (q49.run i))) (q29 (q31.run (q49.run i))) (q32 (q49.run i))⟩) (fun i => q34 (q49.run i) - max (q34
                                       (q49.run i) - q5 (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q29 (q31.run (q49.run i))) (min (q34 (q49.run i)) (min (q5 (q16.run (q26.run (q31.run (q49.run i)))) * Nat.cast 2 ^ q29
                                       (q31.run (q49.run i))) (q50 i).val))) q167 q188 :); have q190 := (Transfer.tr_eq _ _ (ieval q58 rgt) (ipair (ieval (ieval b t) i) q157) _ _ q155 (Transfer.Prog.rep_read _ _ _ _ _ q158 _ q189) :);
                                       have q195 := (fun (q191 : ShelfModel.Sample) => let q192 := (q31.run (q49.run q191) :); let q193 := (q16.run (q26.run q192) :); (@q0 (q2 q193) (q5 q193) (q7 q193) (q17 (q26.run q192)) (q27 q192)
                                       (q29 q192) (q32 (q49.run q191)) (q34 (q49.run q191)) (q50 q191) :) :); (Transfer.doneBase q49.stage _ (Transfer.finish _ _ q190 q195) :) :); (Transfer.discharge _ _ (Rung M) _ _ q48 q197 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31.stage Type ℕ) q198 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q16) q26) q200 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q26.stage Type ℕ) q202 :) :); (Transfer.discharge _ _ q19 _ _ q25 q204 :) :); (Transfer.discharge _ _ q19 _ _ q15 q205 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q1 Type ℕ) q206 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q208 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q210 :)
                                     exact Transfer.doneClose _ _ q212); rename_i qc1 qc0; clear I run n w a b X lX bX s light kind m M sp m0 bound qc1 this U lU r A prop mk Y y t tn i mt tn' j z k qc0; intro I s n b a t i k _)) <;> rfl

end Trace
end OAI.NumberTheory.EllipticRank.SAM
