-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Cast
public import OAI.NumberTheory.EllipticRank.SAM.Walk
public import OAI.NumberTheory.EllipticRank.SAM.Price

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open Deck

variable {I J : NSA.Obj.{0}} {n : ℕˢ}

abbrev Driver (n : ℕˢ) (I J : NSA.Obj.{0}) :=
  fixed ℕ ⟶ᵢ Deck n J ⟶ᵢ Net I J

/-- Gossip run. Negligible perturbation at start. -/
abbrev Mix (c : Clock G) (j₀ : J) (p : Driver n I J)
    (F : I → V.Flag) (Y : ℕˢ → Deck n J → I → V.Flag) :=
  Cast c j₀ (fun _ _ _ i => i) (fun t x j i => p t x j i) F Y

namespace Mix

set_option maxHeartbeats 4000000 in
theorem run (c : Clock G) [c.Fast] (w : (n : ℝˢ) ≼ c.t)
    (j₀ : J) (p : Driver n I J) (F : I → V.Flag)
    (lF : Legal F) (bF : ∀ i, (F i).Within 0 1) (vol : V.dim ≼ₐ[c.d] 1) :
    ∃ Y, Mix c j₀ p F Y := by
  obtain ⟨a,b,e⟩ : ∃ a b : Policy n I J,
      ∀ t x j i, a t x j i = i ∧ b t x j i = p t x j i := by
    (suffices q0 : ∀ {n : ℕ} {J I : Type} (p : ℕ → (Fin n → J) → J → I ≃ I), ∃ (a : ℕ → (Fin n → J) → J → I → I) (b : ℕ → (Fin n → J) → J → I → I), ∀ (t : ℕ) (x : Fin n → J) (j : J) (i : I), a t x j i = i ∧ b t x j i = DFunLike.coe
       (p t x j) i from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := GermKit.U.standard Type
        let q15 := Deck n J
        let q25 := Arr q15 (Net I J)
        let q42 := Arr I I
        let q45 := Arr J q42
        let q48 := Arr q15 q45
        let q113 := Arr (fixed ℕ) q48
        have q185 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :); have q183 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q11 :); have q181 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) =>
          have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q4 q12 q5 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _
          (fun i => Fin (q2 i) → q4 i) (@Transfer.Prog.models_empty q1) q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q179 := (fun (q7 : ShelfModel.Sample → Type)
          (q8 : Rep q1 I q7) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q7 q18 q8 :);
          have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm I) _ (fun i => q7 i ≃ q7 i) q17 q20 :); have q22 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Net I J) _ (fun i => q4 i → q7 i ≃ q7 i) q16 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => (Fin (q2 i) → q4 i) → q4 i → q7 i ≃ q7 i) q9 q24 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q177 := (fun
          (q28 : Reidx q1) (q29 : (i : ShelfModel.Sample) → ℕ → (Fin (q2 (q28.run i)) → q4 (q28.run i)) → q4 (q28.run i) → q7 (q28.run i) ≃ q7 (q28.run i)) (q30 : Rep q28.stage p q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std q28.stage Type ℕ) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q28.run i))
          (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q3 q28) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2
          (q28.run i))) (@Transfer.Prog.models_empty q28.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q28.run i)) q34 (Rep.reidx q5 q28) :); have q36 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i => Fin (q2 (q28.run i)) → q4 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) q36 :);
          have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q5 q28) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i =>
          q7 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q8 q28) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q7 (q28.run i)) q39 (Rep.reidx q8 q28) :);
          have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q42 _ (fun i => q7 (q28.run i) → q7 (q28.run i)) q38 q41 :);
          have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q45 _ (fun i => q4 (q28.run i) → q7 (q28.run i) → q7 (q28.run i)) q37 q44 :);
          have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q48 _ (fun i => (Fin (q2 (q28.run i)) → q4 (q28.run i)) → q4 (q28.run i) → q7
          (q28.run i) → q7 (q28.run i)) q31 q47 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q49 :); have q171 := (fun (q51 : NSA.Obj.El (Policy n I J)) (q52 : Reidx q28.stage)
          (q53 : (i : ShelfModel.Sample) → ℕ → (Fin (q2 (q28.run (q52.run i))) → q4 (q28.run (q52.run i))) → q4 (q28.run (q52.run i)) → q7 (q28.run (q52.run i)) → q7 (q28.run (q52.run i))) (q54 : Rep q52.stage q51 q53) =>
          have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q52.stage) (@Transfer.tr_std q52.stage Type ℕ) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
          (HFin n) _ (fun i => Fin (q2 (q28.run (q52.run i)))) (@Transfer.Prog.models_empty q52.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q52.stage)
          (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q28) q52))) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q28.run (q52.run i))) q56 (Rep.reidx (Rep.reidx q5 q28) q52) :);
          have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i => Fin (q2 (q28.run (q52.run i))) → q4 (q28.run (q52.run i)))
          (@Transfer.Prog.models_empty q52.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q28.run (q52.run i))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q5 q28) q52) :);
          have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q7 (q28.run (q52.run i))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q8 q28) q52) :); have q62 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ I _ (fun i => q7 (q28.run (q52.run i))) q61 (Rep.reidx (Rep.reidx q8 q28) q52) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ q42 _ (fun i => q7 (q28.run (q52.run i)) → q7 (q28.run (q52.run i))) q60 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ q45 _ (fun i => q4 (q28.run (q52.run i)) → q7 (q28.run (q52.run i)) → q7 (q28.run (q52.run i))) q59 q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q48 _ (fun i => (Fin (q2 (q28.run (q52.run i))) → q4 (q28.run (q52.run i))) → q4 (q28.run (q52.run i)) → q7 (q28.run (q52.run i)) → q7 (q28.run
          (q52.run i))) q55 q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q68 :); have q169 := (fun (q70 : NSA.Obj.El (Policy n I J)) (q71 : Reidx q52.stage) (q72 : (i : ShelfModel.Sample) → ℕ → (Fin (q2
          (q28.run (q52.run (q71.run i)))) → q4 (q28.run (q52.run (q71.run i)))) → q4 (q28.run (q52.run (q71.run i))) → q7 (q28.run (q52.run (q71.run i))) → q7 (q28.run (q52.run (q71.run i)))) (q73 : Rep q71.stage q70 q72) =>
          have q167 := (fun (q74 : NSA.Obj.El (fixed ℕ)) (q75 : Reidx q71.stage) (q76 : ShelfModel.Sample → ℕ) (q77 : Rep q75.stage q74 q76) => have q78 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q28) q52) q71) q75 :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q28.run (q52.run (q71.run (q75.run i))))) (@Transfer.Prog.models_empty q75.stage) q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 (q28.run (q52.run (q71.run (q75.run i)))))) (@Transfer.Prog.models_empty q75.stage) q80 :); have q82 := (Rep.reidx
          (Rep.reidx (Rep.reidx (Rep.reidx q5 q28) q52) q71) q75 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q28.run (q52.run (q71.run (q75.run i))))) q81 q82 :);
          have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q83 :); have q165 := (fun (q85 : NSA.Obj.El q15) (q86 : Reidx q75.stage) (q87 : (i : ShelfModel.Sample) → Fin (q2 (q28.run (q52.run (q71.run (q75.run
          (q86.run i)))))) → q4 (q28.run (q52.run (q71.run (q75.run (q86.run i)))))) (q88 : Rep q86.stage q85 q87) => have q146 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q29 q30 q52) q71) q75) q86 :);
          have q163 := (fun (q89 : NSA.Obj.El J) (q90 : Reidx q86.stage) (q91 : (i : ShelfModel.Sample) → q4 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run i))))))) (q92 : Rep q90.stage q89 q91) => have q93 := (Rep.reidx
          (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ (Rep.reidx (Rep.reidx q8 q28) q52) q71) q75) q86) q90 :); let q98 := (ieval (ieval (ieval q51 q74) q85) q89 :); have q99 := (@ieval._proof_1 J q42 (ieval
          (ieval q51 q74) q85) q89 :); have q112 := (Rep.reidx (@Rep.reidx _ _ _ q51 _ (@Rep.reidx _ _ _ q51 _ (@Rep.reidx _ _ _ q51 q53 q54 q71) q75) q86) q90 :); let q129 := (ieval (ieval (ieval q70 q74) q85) q89 :);
          have q130 := (@ieval._proof_1 J q42 (ieval (ieval q70 q74) q85) q89 :); let q143 := (ieval (ieval (ieval p q74) q85) q89 :); have q144 := (@ieval._proof_1 J (HPerm I) (ieval (ieval p q74) q85) q89 :); have q161 := (fun
          (q94 : NSA.Obj.El I) (q95 : Reidx q90.stage) (q96 : (i : ShelfModel.Sample) → q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) (q97 : Rep q95.stage q94 q96) => have q100 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ J _ (fun i => q4 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ q6 _ J _ (@Rep.reidx _ q6 _ J _
          (@Rep.reidx _ q6 _ J _ q82 q86) q90) q95) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))))
          (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ q6 _ I _ q93 q95) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run
          (q95.run i)))))))) q101 (Rep.reidx q93 q95) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q42 _ (fun i => q7 (q28.run (q52.run
          (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) → q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) q100 q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
          (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ q78 q86) q90) q95) :);
          have q106 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run
          (q95.run i))))))))) (@Transfer.Prog.models_empty q95.stage) q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) q107
          (@Rep.reidx _ q6 _ J _ (@Rep.reidx _ q6 _ J _ (@Rep.reidx _ q6 _ J _ q82 q86) q90) q95) :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ q15 _ (fun i => Fin (q2 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) → q4 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))))
          (@Transfer.Prog.models_empty q95.stage) q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q45 _ (fun i => q4 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) → q7 (q28.run (q52.run
          (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) → q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) q110 (@Transfer.Prog.rep_readType _ _ _ _ _ q104) :); have q114 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q95.stage) (@Transfer.tr_std q95.stage Type ℕ) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q48 _ (fun i => (Fin (q2 (q28.run
          (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) → q4 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) → q4 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) → q7
          (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) → q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) q114 (@Transfer.Prog.rep_readType _ _ _ _ _ q111) :);
          have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q113 _ q51 _ (fun i => q53 (q71.run (q75.run (q86.run (q90.run (q95.run i)))))) q115 (Rep.reidx q112 q95) :); have q117 := (Rep.reidx (Rep.reidx
          (Rep.reidx q77 q86) q90) q95 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q74 _ (fun i => q76 (q86.run (q90.run (q95.run i)))) q116 q117 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 (fixed ℕ) q48 q51 q74) _ q118 :); have q120 := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q48 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q15) q45) (ieval q51 q74) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) → q4 (q28.run (q52.run
          (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))⟩, q4 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) → q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) → q7 (q28.run (q52.run
          (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))⟩) (fun i => q53 (q71.run (q75.run (q86.run (q90.run (q95.run i))))) (q76 (q86.run (q90.run (q95.run i))))) q111 q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) q15 _ q85 _ (fun i => q87 (q90.run (q95.run i))) q120 (@Rep.reidx _ q15 _ q85 _ (@Rep.reidx _ q15 _ q85 q87 q88 q90) q95) :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q15 q45
          (ieval q51 q74) q85) _ q121 :); have q123 := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q45 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty J) q42) (ieval (ieval q51 q74) q85) (fun i => ⟨⟨PUnit.unit, q4 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))⟩, q7 (q28.run (q52.run
          (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) → q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))⟩) (fun i => q53 (q71.run (q75.run (q86.run (q90.run (q95.run i))))) (q76 (q86.run (q90.run
          (q95.run i)))) (q87 (q90.run (q95.run i)))) q104 q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q89 _ (fun i => q91 (q95.run i)) q123 (@Rep.reidx _ J _ q89 q91 q92 q95) :);
          have q125 := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q42 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q6 Transfer.Prog.empty I) I) q98 (fun i => ⟨⟨PUnit.unit, q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))⟩, q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))⟩) (fun i => q53
          (q71.run (q75.run (q86.run (q90.run (q95.run i))))) (q76 (q86.run (q90.run (q95.run i)))) (q87 (q90.run (q95.run i))) (q91 (q95.run i))) q102 (Transfer.Prog.rep_read _ _ _ _ _ q99 _ q124) :);
          have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q94 _ q96 q125 q97 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I I q98 q94) _ q126 :); have q128 := (Transfer.tr_eq _ _
          (ieval q98 q94) _ _ _ q127 q97 :); have q131 := (Rep.reidx (@Rep.reidx _ _ _ q70 _ (@Rep.reidx _ _ _ q70 _ (@Rep.reidx _ _ _ q70 q72 q73 q75) q86) q90) q95 :); have q132 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q113 _ q70 _ (fun i => q72 (q75.run (q86.run (q90.run (q95.run i))))) q115 q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q74 _ (fun i => q76 (q86.run (q90.run
          (q95.run i)))) q132 q117 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q48 q70 q74) _ q133 :); have q135 := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) q48 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q15) q45) (ieval q70 q74) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q28.run (q52.run
          (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) → q4 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))⟩, q4 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) → q7 (q28.run
          (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) → q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))⟩) (fun i => q72 (q75.run (q86.run (q90.run (q95.run i)))) (q76 (q86.run (q90.run
          (q95.run i))))) q111 q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q15 _ q85 _ (fun i => q87 (q90.run (q95.run i))) q135 (@Rep.reidx _ q15 _ q85 _ (@Rep.reidx _ q15 _ q85 q87 q88 q90) q95) :);
          have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q15 q45 (ieval q70 q74) q85) _ q136 :); have q138 := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q45
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty J) q42) (ieval (ieval q70 q74) q85) (fun i => ⟨⟨PUnit.unit, q4 (q28.run (q52.run (q71.run
          (q75.run (q86.run (q90.run (q95.run i)))))))⟩, q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) → q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))⟩) (fun i => q72 (q75.run
          (q86.run (q90.run (q95.run i)))) (q76 (q86.run (q90.run (q95.run i)))) (q87 (q90.run (q95.run i)))) q104 q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q89 _ (fun i => q91 (q95.run i)) q138
          (@Rep.reidx _ J _ q89 q91 q92 q95) :); have q140 := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q42 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty I) I) q129 (fun i => ⟨⟨PUnit.unit, q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))⟩, q7 (q28.run (q52.run (q71.run (q75.run (q86.run
          (q90.run (q95.run i)))))))⟩) (fun i => q72 (q75.run (q86.run (q90.run (q95.run i)))) (q76 (q86.run (q90.run (q95.run i)))) (q87 (q90.run (q95.run i))) (q91 (q95.run i))) q102 (Transfer.Prog.rep_read _ _ _ _ _ q130 _ q139) :);
          have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q94 _ q96 q140 q97 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I I q129 q94) _ q141 :); have q145 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ (Net I J) _ (fun i => q4 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) → q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) ≃ q7 (q28.run (q52.run (q71.run (q75.run
          (q86.run (q90.run (q95.run i)))))))) q110 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q100 (@Transfer.Prog.rep_readType _ _ _ _ _ q102))) :); have q147 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ q25 _ (fun i => (Fin (q2 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) → q4 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) → q4 (q28.run (q52.run (q71.run
          (q75.run (q86.run (q90.run (q95.run i))))))) → q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) ≃ q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) q114
          (@Transfer.Prog.rep_readType _ _ _ _ _ q145) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) q25) _ p _ (fun i => q29 (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) q147
          (Rep.reidx (Rep.reidx q146 q90) q95) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q74 _ (fun i => q76 (q86.run (q90.run (q95.run i)))) q148 q117 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 (fixed ℕ) q25 p q74) _ q149 :); have q151 := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q15) (Net I J)) (ieval p q74) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))) → q4 (q28.run (q52.run
          (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))⟩, q4 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) → q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) ≃ q7 (q28.run (q52.run
          (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))⟩) (fun i => q29 (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))) (q76 (q86.run (q90.run (q95.run i))))) q145 q150 :); have q152 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) q15 _ q85 _ (fun i => q87 (q90.run (q95.run i))) q151 (@Rep.reidx _ q15 _ q85 _ (@Rep.reidx _ q15 _ q85 q87 q88 q90) q95) :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q15 (Net I J)
          (ieval p q74) q85) _ q152 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm I) _ (fun i => q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) ≃ q7 (q28.run (q52.run (q71.run (q75.run
          (q86.run (q90.run (q95.run i)))))))) q100 (@Transfer.Prog.rep_readType _ _ _ _ _ q102) :); have q155 := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr J (HPerm I))
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty J) (HPerm I)) (ieval (ieval p q74) q85) (fun i => ⟨⟨PUnit.unit, q4 (q28.run (q52.run (q71.run
          (q75.run (q86.run (q90.run (q95.run i)))))))⟩, q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i))))))) ≃ q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))⟩) (fun i => q29 (q52.run
          (q71.run (q75.run (q86.run (q90.run (q95.run i)))))) (q76 (q86.run (q90.run (q95.run i)))) (q87 (q90.run (q95.run i)))) q154 q153 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q89 _ (fun i => q91
          (q95.run i)) q155 (@Rep.reidx _ J _ q89 q91 q92 q95) :); have q157 := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty I) I) q143 (fun i => ⟨⟨PUnit.unit, q7 (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))))⟩, q7 (q28.run (q52.run (q71.run
          (q75.run (q86.run (q90.run (q95.run i)))))))⟩) (fun i => q29 (q52.run (q71.run (q75.run (q86.run (q90.run (q95.run i)))))) (q76 (q86.run (q90.run (q95.run i)))) (q87 (q90.run (q95.run i))) (q91 (q95.run i))) q102
          (Transfer.Prog.rep_read _ _ _ _ _ q144 _ q156) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q94 _ q96 q157 q97 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HEquiv.eval._proof_1 I I q143 q94) _ q158 :); have q160 := (Transfer.tr_eq _ _ (ieval q129 q94) (HEquiv.eval q143 q94) _ _ q142 q159 :); (Transfer.tr_and _ _ _ _ q128 q160 :) :); (@Transfer.tr_all q90.stage I (fun i => q7
          (q28.run (q52.run (q71.run (q75.run (q86.run (q90.run i))))))) (fun i => ieval q98 i = i ∧ ieval q129 i = HEquiv.eval q143 i) (fun i i_1 => q53 (q71.run (q75.run (q86.run (q90.run i)))) (q76 (q86.run (q90.run i))) (q87
          (q90.run i)) (q91 i) i_1 = i_1 ∧ q72 (q75.run (q86.run (q90.run i))) (q76 (q86.run (q90.run i))) (q87 (q90.run i)) (q91 i) i_1 = DFunLike.coe (q29 (q52.run (q71.run (q75.run (q86.run (q90.run i))))) (q76 (q86.run (q90.run i)))
          (q87 (q90.run i)) (q91 i)) i_1) q93 q161 :) :); (Transfer.tr_all _ _ (fun j => ∀ (i : NSA.Obj.El I), ieval (ieval (ieval (ieval q51 q74) q85) j) i = i ∧ ieval (ieval (ieval (ieval q70 q74) q85) j) i = HEquiv.eval (ieval (ieval
          (ieval p q74) q85) j) i) (fun i j => ∀ (i_1 : q7 (q28.run (q52.run (q71.run (q75.run (q86.run i)))))), q53 (q71.run (q75.run (q86.run i))) (q76 (q86.run i)) (q87 i) j i_1 = i_1 ∧ q72 (q75.run (q86.run i)) (q76 (q86.run i))
          (q87 i) j i_1 = DFunLike.coe (q29 (q52.run (q71.run (q75.run (q86.run i)))) (q76 (q86.run i)) (q87 i) j) i_1) (@Rep.reidx _ q6 _ J _ q82 q86) q163 :) :); (Transfer.tr_all q15 _ (fun x => ∀ (j : NSA.Obj.El J)
          (i : NSA.Obj.El I), ieval (ieval (ieval (ieval q51 q74) x) j) i = i ∧ ieval (ieval (ieval (ieval q70 q74) x) j) i = HEquiv.eval (ieval (ieval (ieval p q74) x) j) i) (fun i x => ∀ (j : q4 (q28.run (q52.run (q71.run (q75.run i)))))
          (i_1 : q7 (q28.run (q52.run (q71.run (q75.run i))))), q53 (q71.run (q75.run i)) (q76 i) x j i_1 = i_1 ∧ q72 (q75.run i) (q76 i) x j i_1 = DFunLike.coe (q29 (q52.run (q71.run (q75.run i))) (q76 i) x j) i_1) q84 q165 :) :);
          (Transfer.tr_all _ _ (fun t => ∀ (x : NSA.Obj.El q15) (j : NSA.Obj.El J) (i : NSA.Obj.El I), ieval (ieval (ieval (ieval q51 t) x) j) i = i ∧ ieval (ieval (ieval (ieval q70 t) x) j) i = HEquiv.eval (ieval (ieval
          (ieval p t) x) j) i) (fun i t => ∀ (x : Fin (q2 (q28.run (q52.run (q71.run i)))) → q4 (q28.run (q52.run (q71.run i)))) (j : q4 (q28.run (q52.run (q71.run i)))) (i_1 : q7 (q28.run (q52.run (q71.run i)))), q53
          (q71.run i) t x j i_1 = i_1 ∧ q72 i t x j i_1 = DFunLike.coe (q29 (q52.run (q71.run i)) t x j) i_1) (@Transfer.tr_std q71.stage Type ℕ) q167 :) :); (@Transfer.tr_ex q52.stage (Policy n I J) (fun i => ℕ → (Fin (q2 (q28.run
          (q52.run i))) → q4 (q28.run (q52.run i))) → q4 (q28.run (q52.run i)) → q7 (q28.run (q52.run i)) → q7 (q28.run (q52.run i))) (fun b => ∀ (t : NSA.Obj.El (fixed ℕ)) (x : NSA.Obj.El q15) (j : NSA.Obj.El J) (i : NSA.Obj.El I), ieval
          (ieval (ieval (ieval q51 t) x) j) i = i ∧ ieval (ieval (ieval (ieval b t) x) j) i = HEquiv.eval (ieval (ieval (ieval p t) x) j) i) (fun i b => ∀ (t : ℕ) (x : Fin (q2 (q28.run (q52.run i))) → q4 (q28.run (q52.run i))) (j : q4
          (q28.run (q52.run i))) (i_1 : q7 (q28.run (q52.run i))), q53 i t x j i_1 = i_1 ∧ b t x j i_1 = DFunLike.coe (q29 (q52.run i) t x j) i_1) q69 q169 :) :); have q172 := (@Transfer.tr_ex q28.stage (Policy n I J) (fun i => ℕ → (Fin (q2
          (q28.run i)) → q4 (q28.run i)) → q4 (q28.run i) → q7 (q28.run i) → q7 (q28.run i)) (fun a => ∃ b, ∀ (t : NSA.Obj.El (fixed ℕ)) (x : NSA.Obj.El q15) (j : NSA.Obj.El J) (i : NSA.Obj.El I), ieval (ieval (ieval
          (ieval a t) x) j) i = i ∧ ieval (ieval (ieval (ieval b t) x) j) i = HEquiv.eval (ieval (ieval (ieval p t) x) j) i) (fun (i : ShelfModel.Sample) (a : ℕ → (Fin (q2 (q28.run i)) → q4 (q28.run i)) → q4 (q28.run i) → q7
          (q28.run i) → q7 (q28.run i)) => ∃ (b : ℕ → (Fin (q2 (q28.run i)) → q4 (q28.run i)) → q4 (q28.run i) → q7 (q28.run i) → q7 (q28.run i)), ∀ (t : ℕ) (x : Fin (q2 (q28.run i)) → q4 (q28.run i)) (j : q4 (q28.run i)) (i_1 : q7
          (q28.run i)), a t x j i_1 = i_1 ∧ b t x j i_1 = DFunLike.coe (q29 i t x j) i_1) q50 q171 :); have q175 := (fun (q173 : ShelfModel.Sample) => @q0 (q2 (q28.run q173)) (q4 (q28.run q173)) (q7 (q28.run q173)) (q29 q173) :);
          (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q172 q175) :) :); (Transfer.discharge _ _ (Driver n I J) _ _ q27 q177 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q179 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q181 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q183 :)
        exact Transfer.doneClose _ _ q185); clear I J n run w j₀ p F lF bF; intro n J I p); exact ⟨fun _ _ _ i => i, fun t x j i => p t x j i, fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  simpa only [(e _ _ _ _).1,(e _ _ _ _).2] using Cast.run c w j₀ a b F lF bF vol

variable {c : Clock G} {j₀ : J} {p : Driver n I J}
variable {F : I → V.Flag} {Y : ℕˢ → Deck n J → I → V.Flag}
variable [Testable I] [Nonempty I] [Testable J] [Nonempty J] [Testable (Deck n J)]
variable (m : Mix c j₀ p F Y)
include m

omit [Testable I] [Nonempty I] in
theorem law (t : ℕˢ) (tn : t < n) (q : (I → V.Flag) → (I → V.Flag) → G.R)
    (lq : Legal q) :
    ravg (fun x => q (Y 0 x) (Y (t+1) x)) =
      ravg fun x => ravg fun j =>
        q (Y 0 x) (gossip (p t (cap j₀ x t) j) (Y t x)) := by
  have ly : Legal Y := m.lic
  rw [refresh (lf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (lq J_1) (Plot.app (Plot.app (ly J_1) (legal_auto 0 J_1)) ‹Plot x›)) (Plot.app (Plot.app (ly J_1) (legal_auto (t + 1) J_1)) ‹Plot x›)) t _]; congr;
    funext x; congr; funext j
  rw [m.base _ x, show Y (t+1) (write x t j) = _ from funext (m.step t tn x j)]
  rfl

omit m in
/-- Looser expansion constant. -/
def Mild (c : Clock G) (V : C.Obj) (p : Net I J) : Prop :=
  ∀ (F : I → V.Flag), Legal F → (∀ i, (F i).Within 0 1) →
    variance F ≤ₐ[c.d] 1000000 * edge p F

omit m in
def rate : ℝˢ := 1 - 1 / 2000000

omit m in
set_option maxHeartbeats 4000000 in
theorem mild_decay {g : Net I J} (m : Mild c V g) (F : I → V.Flag)
    (l : Legal F) (b : ∀ i, (F i).Within 0 1) :
    ravg (fun j => variance (gossip (g j) F)) ≤ₐ[c.d] G.res rate * variance F := by
  have h : ravg (fun j => variance (gossip (g j) F)) ≤ variance F - edge g F / 2 := by
    unfold edge; (suffices q0 : ∀ (i : NSA.Obj.El J), variance (gossip (ieval g i) F) ≤ variance F - (ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval g i) i_1)) ^ 2) / 2 from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2 qi3 qi4
                     have q14 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El J) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                       (GermKit.U.standard Type)) I q1 :); have q6 := (Plot.app (Plot.app (@legal_variance G kx C q1) q4) q5 :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ q6 (fun (q7 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun
                       (q7 : NSA.Obj.El q1.obj) => qi1)) :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ q8 (fun (q9 : NSA.Obj.El q1.obj) => qi2) (plot_proof (fun (q9 : NSA.Obj.El q1.obj) => qi2)) :); have q11 := (Plot.app (Plot.app
                       (@legal_gossip G kx C q1) q4) q5 :); have q12 := (Plot.app (@legal_ieval_const J (HPerm I) g q1) q3 :); (Plot.app q10 (Plot.app (Plot.app q11 q12) (l q1)) :)
                     let q15 : (Space.{1}) := Space.witness (internalSpace Dyn)
                     have q16 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) q15 (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance (gossip (ieval g i) F)) q14
                     have q17 := @instHFiniteOfTestable _ qi3
                     let q18 := HDist.measure (HDist.unif J)
                     have q19 := @HMeasure.slim_of_testable _ q18 qi3
                     have q20 := @instModMassMeasure J G (HDist.unif J)
                     have q21 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q18) (fun i => variance (gossip (ieval g i) F)) q16
                     have q22 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q19) (variance F) rfl
                     have q45 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                     have q55 := fun (q23 : Probe) (q24 : NSA.Obj.El q23.obj → NSA.Obj.El J) (q25 : Plot q24) => have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q23 :); have q28 := (plot_proof (fun
                       (q27 : NSA.Obj.El q23.obj) => qi1) :); have q29 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q23) q26) (fun (q27 : NSA.Obj.El q23.obj) => qi1) q28 :); have q31 := (fun (q30 : NSA.Obj.El q23.obj) =>
                       @instHFiniteOfTestable _ qi1 :); have q32 := (@Plot.app _ _ _ _ _ _ _ _ q29 q31 (plot_proof q31) :); have q34 := (plot_proof (fun (q33 : NSA.Obj.El q23.obj) => qi2) :); have q35 := (@Plot.app _ _ _ _ _ _ _ _ q32 (fun
                       (q33 : NSA.Obj.El q23.obj) => qi2) q34 :); have q53 := (fun (q36 : Probe) (q37 : NSA.Obj.El (Arr q36.obj q23.obj)) (q38 : NSA.Obj.El q36.obj → NSA.Obj.El I) (q39 : Plot q38) => have q40 := (@legal_auto _ _ _
                       (@Obj.instAllLegal G kx C) V q36 :); have q41 := (Plot.app (Plot.app (@Flag.legal_d G kx C q36) q40) (Plot.app (l q36) q39) :); have q44 := (fun (q42 : NSA.Obj.El q36.obj) => @HEquiv.eval._proof_1 I I (ieval g (q24
                       (ieval q37 q42))) (q38 q42) :); have q46 := (@legal_auto _ _ _ q45 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                       (GermKit.U.standard Type) Transfer.Prog.empty I) I) q36 :); have q47 := (Plot.app (@legal_ieval_const q36.obj q23.obj q37 q36) (plot_id q36) :); have q48 := (Plot.app (@legal_ieval_const J (HPerm I) g q36) (Plot.app
                       (Plot.asLegal q25 q36) q47) :); have q49 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q46 q48 :); have q50 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q49 q39 :); have q51 := (@Plot.app _ _ _ _ _ _ _ _
                       (l q36) (fun i => HEquiv.eval (ieval g (q24 (ieval q37 i))) (q38 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q50) :); (Plot.app (@Scale.legal_pow G 2 q36) (Plot.app q41 q51) :) :); have q54 := (@plot_fun q23
                       (fun i => NSA.Obj.El I) (fun i x => Scale.R G) (internalSpace Dyn) q15 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval g
                       (q24 i)) i_1)) ^ 2) q53 :); (Plot.app q35 q54 :)
                     have q56 := @instHFiniteOfTestable _ qi1
                     have q57 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) q15 (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (F i_1) (F
                       (HEquiv.eval (ieval g i) i_1)) ^ 2) q55
                     have q58 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q18) (fun i => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval g i) i_1)) ^ 2) q57
                     have q59 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q60 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q19 q20 _ (@instSupportSupp J q18)
                     have q61 := @Scale.instIsStrictOrderedRingR G
                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q21 (Sums.sub _ q22 (Sums.div _ 2 q58)) True.intro q0)); intro; exact variance_gossip (lF := by exact fun I => l I) _ F
  rw [rate,show G.res (1-1/2000000) = 1-1/2000000 by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1999998)
                                                      let q3 : (NSA.Obj.El (fixed ℝ)) := 1 - 1 / 2000000
                                                      let q4 := Scale.res G q3
                                                      let q5 : (Scale.R G) := 1 / 2000000
                                                      let q6 := 1 - q5
                                                      have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                      let q9 := Scale.R.val q4
                                                      let q10 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val q5)
                                                      let q11 := Tropic.Op.sub q8 q9 q10
                                                      let q12 := q3 - q9
                                                      let q13 := Tropic.Step.one q8
                                                      let q14 : (Tropic.Basis q8) := { base := nat_lit 9, env := Tropic.fork q8 (nat_lit 1) (Tropic.fork q8 (nat_lit 0) (fun (h : ℕ) => q11) fun (h : ℕ) => q10) (Tropic.fork q8 (nat_lit 2)
                                                        (fun (h : ℕ) => q9) (Tropic.fork q8 (nat_lit 3) (fun (h : ℕ) => q12) fun (h : ℕ) => q13)) }
                                                      have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 0 q11 9 rfl rfl) _ _ (Tropic.spot_intro q8 q14 1 q10 9 rfl rfl) _ _ (Tropic.spot_intro q8 q14 2 q9 9 rfl rfl)
                                                        (Tropic.Op.subRow q8 q9 q10)
                                                      have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 3 q12 9 rfl rfl) _ _ (Tropic.spot_intro q8 q14 2 q9 9 rfl rfl) _ _ (Tropic.spot_intro q8 q14 1 q10 9 rfl rfl)
                                                        (Tropic.Op.subRow q8 q10 q9)
                                                      have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                      let q24 := Scale.R.val q6
                                                      have q29 := Tropic.Op.impApp (Scale.Mod G q3) (AlmostEq (Scale.v G) q3 q9) (@Scale.res_approx G q3) (@Scale.R.mod G q6)
                                                      have q30 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q13 q12) (Iff.refl (¬Grow (Scale.v G) 1 q12)) q29
                                                      have q33 := Tropic.checked q8 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 9 0)))))) 9 rfl rfl
                                                      have q39 := fun (q1 : ¬q4 = q6) => have q21 := (fun (q19 : Tropic.Good q8 false false q11) => q1 (@Iff.mpr _ _ (@RTrop.eq G q4 q6) (@Iff.mpr _ _ (@Tropic.Op.eqSub q8 q9 q10) q19)) :);
                                                        have q25 := (fun (q23 : q9 = q24) => q1 (@Iff.mpr _ _ (@RTrop.eq G q4 q6) q23) :); have q26 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q4 q6) (Iff.mpr (@Iff.refl _) q25) :);
                                                        have q28 := (fun (q22 : ¬Tropic.Cmp q8 (Scale.v G) q13 q11) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q9 - q24)) (@Iff.refl _) q26 (@Iff.mpr _ _ (@Iff.refl _) q22) :);
                                                        have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q14 4 q13 9 rfl rfl) _ _ (Tropic.spot_intro q8 q14 0 q11 9 rfl rfl) (Classical.byContradiction q28)
                                                        (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q35 := (fun (q18 : Tropic.Cmp q8 (Tropic.Step.two q8) q11 q12) => have q32 := (Tropic.Mag.weak _ _ _ _ _ _
                                                        (Tropic.spot_intro q8 q14 0 q11 9 rfl rfl) _ _ (Tropic.spot_intro q8 q14 3 q12 9 rfl rfl) q18 q21 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                        (Tropic.spot_intro q8 q14 3 q12 9 rfl rfl) _ _ (Tropic.spot_intro q8 q14 4 q13 9 rfl rfl) q30 (Tropic.Step.cmp_link _ _ _ _ q18 q21) _ (Tropic.Mag.plus _ _ _ _ q31 _ q32) q33 :);
                                                        (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofSmall q8 q14 false q11 false q12 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q8 q14 3 q12 9 rfl rfl) q35 :);
                                                        have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q17) (Tropic.Pack.spot (Nat.pow 9 3)) q36 :);
                                                        (Tropic.Lin.finish q8 q14 false q11 true (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 3))) q37 0
                                                           (@Tropic.checked q8 q14 _ 9 rfl rfl) q21 :)
                                                      exact Classical.byContradiction q39)]
  rw [sub_mul,one_mul,one_div,mul_comm _ (variance F),←div_eq_mul_inv]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instHFiniteOfTestable _ qi3
   let q3 := ravg fun j => variance (gossip (ieval g j) F)
   let q4 := variance F
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1999998)
   let q6 := q4 / 2000000
   let q7 := q4 - q6
   have q8 := @Scale.instIsStrictOrderedRingR G
   let q9 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q8 }
   let q10 := Scale.res G (hnatCast (Clock.q c))
   let q11 := Tropic.Step.one q9
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
   let q13 := 1000000 * edge g F
   let q14 := max (q4 - q13) 0
   have q15 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q11 q14) (@Iff.refl _) (m _ l b)
   let q17 := q3 - q7
   let q18 := max q17 0
   let q19 := Tropic.Step.zero q9
   let q20 := Tropic.Op.sub q9 q18 q19
   have q21 := Tropic.Op.flipMul q9 q4 (Tropic.Op.inv q9 2000000) q6 (Tropic.Op.divRow q9 q4 2000000)
   have q22 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2000000)
   have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q24 := edge g F / 2
   let q25 := Tropic.Op.sub q9 q3 (q4 - q24)
   let q26 : (Tropic.Basis q9) := { base := 50000011, env := Tropic.fork q9 8 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q14) fun h => q11) (Tropic.fork q9 2 (fun h => q18) fun h => q20)) (Tropic.fork q9 5
                                      (Tropic.fork q9 4 (fun h => q6) fun h => q4) (Tropic.fork q9 6 (fun h => q7) (Tropic.fork q9 7 (fun h => q17) fun h => q3)))) (Tropic.fork q9 12 (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h =>
     Tropic.Op.sub q9 q18 q17) fun h => q19) (Tropic.fork q9 11 (fun h => q24) fun h => edge g F)) (Tropic.fork q9 14 (Tropic.fork q9 13 (fun h => q4 - q24) fun h => q25) (Tropic.fork q9 15 (fun h => q13) (Tropic.fork q9 16 (fun h =>
     q4 - q13) fun h => Tropic.Op.sub q9 q14 (q4 - q13))))) }
   have q27 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q26 4 q6 50000011 rfl rfl) _ _ (Tropic.spot_intro q9 q26 5 q4 50000011 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q21 q22)
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ (@Tropic.Lin.rzTimes q9 q26 _ (@Tropic.Lin.radd q9 q26 q7 _ (@Tropic.spot_intro q9 q26 6 q7 50000011 rfl rfl) q6 _ (Tropic.spot_intro q9 q26 4 q6 50000011 rfl rfl) q4 _
     (Tropic.spot_intro q9 q26 5 q4 50000011 rfl rfl) (@Tropic.Op.subRow q9 q4 q6)) 2000000)
   have q29 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q26 _ (@Tropic.Lin.radd q9 q26 q17 _ (@Tropic.spot_intro q9 q26 7 q17 50000011 rfl rfl) q7 _ (@Tropic.spot_intro q9 q26 6 q7 50000011 rfl rfl) q3 _
     (@Tropic.spot_intro q9 q26 8 q3 50000011 rfl rfl) (@Tropic.Op.subRow q9 q3 q7))) 2000000
   have q30 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q26 _ (@Tropic.Lin.radd q9 q26 q20 _ (@Tropic.spot_intro q9 q26 3 q20 50000011 rfl rfl) q19 _ (@Tropic.spot_intro q9 q26 10 q19 50000011 rfl rfl) q18 _
     (@Tropic.spot_intro q9 q26 2 q18 50000011 rfl rfl) (@Tropic.Op.subRow q9 q18 q19))) 2000000
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q26 _ (@Tropic.Lin.radd q9 q26 _ _ (@Tropic.spot_intro q9 q26 9 _ 50000011 rfl rfl) q17 _ (@Tropic.spot_intro q9 q26 7 q17 50000011 rfl rfl) q18 _
     (@Tropic.spot_intro q9 q26 2 q18 50000011 rfl rfl) (@Tropic.Op.subRow q9 q18 q17)) 2000000) _ q30
   have q32 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
   have q33 := Tropic.spot_intro q9 q26 12 (edge g F) 50000011 rfl rfl
   have q34 := Tropic.Op.flipMul q9 (edge g F) (Tropic.Op.inv q9 2) q24 (Tropic.Op.divRow q9 (edge g F) 2)
   have q35 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
   have q36 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q26 11 q24 50000011 rfl rfl) _ _ q33 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q34 q35)
   have q37 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q26 _ (@Tropic.Lin.radd q9 q26 _ _ (@Tropic.spot_intro q9 q26 13 _ 50000011 rfl rfl) q24 _ (Tropic.spot_intro q9 q26 11 q24 50000011 rfl rfl) q4 _
     (Tropic.spot_intro q9 q26 5 q4 50000011 rfl rfl) (@Tropic.Op.subRow q9 q4 q24))) 2000000
   have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzTimes q9 q26 _ (@Tropic.Lin.radd q9 q26 q25 _ (@Tropic.spot_intro q9 q26 14 q25 50000011 rfl rfl) _ _ (@Tropic.spot_intro q9 q26 13 _ 50000011 rfl rfl) q3 _
     (@Tropic.spot_intro q9 q26 8 q3 50000011 rfl rfl) (@Tropic.Op.subRow q9 q3 _)) 2000000)
   have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q36 1000000) _ q38
   have q40 := Tropic.Op.scaleMul q9 1000000 (edge g F) q13 1 1000000 rfl (Tropic.Op.castRow q9 1000000)
   have q41 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q26 15 q13 50000011 rfl rfl) _ _ q33 _ _ q40
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q26 _ _ (@Tropic.spot_intro q9 q26 16 _ 50000011 rfl rfl) q13 _ (Tropic.spot_intro q9 q26 15 q13 50000011 rfl rfl) q4 _ (Tropic.spot_intro q9 q26 5 q4 50000011 rfl rfl)
     (@Tropic.Op.subRow q9 q4 q13)) _ (@Tropic.Lin.rzNeg q9 q26 _ (@Tropic.Lin.radd q9 q26 _ _ (@Tropic.spot_intro q9 q26 17 _ 50000011 rfl rfl) _ _ (@Tropic.spot_intro q9 q26 16 _ 50000011 rfl rfl) q14 _
     (@Tropic.spot_intro q9 q26 0 q14 50000011 rfl rfl) (@Tropic.Op.subRow q9 q14 _)))
   have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q41) _ q42
   have q44 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q43)
   have q45 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q19)
   have q46 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q9 q26 10 q19 50000011 rfl rfl) q45
   have q47 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 50000011 10)) q46 2000000
   let q50 := Tropic.Step.two q9
   have q51 := Tropic.Lin.ofZero _ _ false q18 _ (@Tropic.Lin.rzNeg q9 q26 _ (@Tropic.Lin.radd q9 q26 q20 _ (@Tropic.spot_intro q9 q26 3 q20 50000011 rfl rfl) q19 _ (Tropic.spot_intro q9 q26 10 q19 50000011 rfl rfl) q18 _
     (Tropic.spot_intro q9 q26 2 q18 50000011 rfl rfl) (@Tropic.Op.subRow q9 q18 q19)))
   have q52 := Tropic.Lin.ofGood _ _ false q18 false _ _ (Tropic.spot_intro q9 q26 10 q19 50000011 rfl rfl) rfl
   have q66 := @Iff.mp _ (Tropic.Good q9 true true q25) (@Tropic.Op.leSub q9 q3 _) h
   have q67 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q9 q26 14 q25 50000011 rfl rfl) q66
   have q68 := Tropic.Lin.times q9 q26 true q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 14))) q67 2000000
   have q70 := Tropic.Lin.ofGood _ _ true q20 false _ _ (@Tropic.spot_intro q9 q26 17 _ 50000011 rfl rfl) (@Tropic.Op.maxX q9 _ q19)
   have q83 := Tropic.checked q9 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 50000011 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 50000011 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 50000011 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 50000011 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 3))))))) 50000011 rfl rfl
   have q85 := fun (q1 : ¬AlmostLE (Clock.d c) q3 q7) => have q56 := (fun (q55 : ¬Tropic.Cmp q9 q10 q11 q18) => q1 (@Iff.mpr _ _ (@Iff.refl _) q55) :); have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56)
     (Tropic.Step.cmp_z _ _ _ _ q15) :); have q59 := (fun (q49 : ¬Tropic.Cmp q9 q50 q18 q20) => have q53 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q26 3 q20 50000011 rfl rfl) q49 :);
     have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 50000011 10)) q52 (Tropic.Pack.spot (Nat.pow 50000011 3)) q53 :); (Tropic.Lin.finish q9 q26 false q18 false (Tropic.Pack.spot (Nat.pow 50000011 2))
     (Tropic.spot_intro q9 q26 2 q18 50000011 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 50000011 3)) (Tropic.Pack.spot (Nat.pow 50000011 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 50000011 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 50000011 10)) (Tropic.Pack.spot (Nat.pow 50000011 3)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q54) 0
     (@Tropic.checked q9 q26 _ 50000011 rfl rfl) q57 :) :); have q61 := (fun (q48 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q18 q17)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q57
     (Tropic.Op.maxComp q9 q17 q19 q48) :); have q62 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q61) :); have q63 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q9 q26 9 _ 50000011 rfl rfl) q62 :);
     have q64 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 9))) q63 2000000 :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q44) _ (Tropic.Lin.plus _ _ _ _ _ q47 _ q64) :);
     have q76 := (fun (q73 : Tropic.Good q9 true true q20) => have q74 := (Tropic.Step.sign_zero _ q20 (Tropic.Op.maxY q9 q17 q19) q73 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q57 q74 :) :); have q78 := (fun
     (q16 : ¬Tropic.Promo q9 true q20 q14) => have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q26 0 q14 50000011 rfl rfl) q16 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 50000011 0))) q69 (Tropic.Pack.spot (Nat.pow 50000011 17)) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ q65 _ (Tropic.Lin.plus _ _ _ _ _ q68 _ q71) :); (Tropic.Lin.finish q9 q26 true q20 true (Tropic.Pack.spot
     (Nat.pow 50000011 3)) (@Tropic.spot_intro q9 _ 3 q20 50000011 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 50000011 4)) 2000000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 50000011 5)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 50000011 6)) (Tropic.Pack.spot
     (Nat.pow 50000011 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 5)))) 2000000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 50000011 7))
     (Tropic.Pack.spot (Nat.pow 50000011 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 8))))) 2000000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 50000011 9))
     (Tropic.Pack.spot (Nat.pow 50000011 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 2)))) 2000000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 50000011 3))
     (Tropic.Pack.spot (Nat.pow 50000011 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 2))))) 2000000)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 50000011 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 50000011 12)) 1))) 1000000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 50000011 13)) (Tropic.Pack.spot (Nat.pow 50000011 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 5))))) 2000000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 50000011 14))
     (Tropic.Pack.spot (Nat.pow 50000011 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 8)))) 2000000))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 50000011 15)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 50000011 12)) 1000000)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 50000011 16)) (Tropic.Pack.spot (Nat.pow 50000011 15)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 50000011 17)) (Tropic.Pack.spot (Nat.pow 50000011 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 50000011 0))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 50000011 10)) 2000000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 9))) 2000000))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 14))) 2000000) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 50000011 0))) (Tropic.Pack.spot (Nat.pow 50000011 17))))) q72 1999999
     (@Tropic.checked q9 q26 _ 50000011 rfl rfl) q76 :) :); have q79 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q78) :); have q80 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q57 :);
     have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q26 1 q11 50000011 rfl rfl) _ _ (Tropic.spot_intro q9 q26 2 q18 50000011 rfl rfl) (Classical.byContradiction q56) (Tropic.Step.cmp_z _ _ _ _ q15)
     (Tropic.Mag.rootMark q9 q10) :); have q82 := (Tropic.Mag.plus _ _ _ _ q81 _ (@Tropic.Mag.plus q9 q26 q10 _ (@Tropic.Mag.weak q9 q26 q10 q50 q18 _ (Tropic.spot_intro q9 q26 2 q18 50000011 rfl rfl) q20 _
     (Tropic.spot_intro q9 q26 3 q20 50000011 rfl rfl) (Classical.byContradiction q59) q57 (@Tropic.Mag.twoMark q9 q10)) _ (@Tropic.Mag.weak q9 q26 q10 q50 q20 _ (Tropic.spot_intro q9 q26 3 q20 50000011 rfl rfl) q14 _
     (Tropic.spot_intro q9 q26 0 q14 50000011 rfl rfl) q79 q80 (@Tropic.Mag.twoMark q9 q10))) :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q26 0 q14 50000011 rfl rfl) _ _
     (Tropic.spot_intro q9 q26 1 q11 50000011 rfl rfl) q15 (Tropic.Step.cmp_link _ q50 _ _ q79 q80) _ q82 q83 :); (Tropic.Mag.finish _ _ q84 :)
   exact Classical.byContradiction q85)

set_option maxHeartbeats 4000000 in
/-- If every net used is mild, exponential decay of expected variance
up to negligible. -/
theorem shrink (h : ∀ t, t < n → ∀ x, Mild c V (p t (cap j₀ x t)))
    (w : (n : ℝˢ) ≼ c.t)
    (lF : Legal F) (vol : V.dim ≼ₐ[c.d] 1) :
    ravg (fun x => variance (Y n x)) ≤ₐ[c.d] G.res (rate^n) * variance F := by
  have ly : Legal Y := m.lic
  have step t (tn : t < n) :
      ravg (fun x => variance (Y (t+1) x)) ≤ₐ[c.d]
      G.res rate * ravg (fun x => variance (Y t x)) := by
    rw [law m t tn (fun _ => variance) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_variance J) (legal_auto V J)) (legal_auto I J)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i =>
      ‹Nonempty (NSA.Obj.El I)›))]
    (suffices q0 : ∀ (i : NSA.Obj.El (Deck n J)), AlmostLE (Clock.d c) (ravg fun j => variance (gossip (ieval (ieval (ieval p t) (cap j₀ i t)) j) (Y t i))) (Scale.res G rate * variance (Y t i)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4 qi5
        let q3 := Deck n J
        have q32 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)))
        let q42 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q44 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
          (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi3)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi3 :); have q11 := (plot_proof (fun
          (q10 : NSA.Obj.El q1.obj) => qi4) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi4) q11 :); have q41 := (fun (q13 : Probe) (q14 : NSA.Obj.El
          (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El J) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :); have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) I q13 :); have q19 := (Plot.app (Plot.app (@legal_variance G kx C q13) q17) q18 :); have q21 := (plot_proof (fun (q20 : NSA.Obj.El q13.obj) => qi1) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ q19 (fun
          (q20 : NSA.Obj.El q13.obj) => qi1) q21 :); have q24 := (plot_proof (fun (q23 : NSA.Obj.El q13.obj) => qi2) :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ q22 (fun (q23 : NSA.Obj.El q13.obj) => qi2) q24 :); have q26 := (Plot.app
          (Plot.app (@legal_gossip G kx C q13) q17) q18 :); have q27 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q13 :); have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type))
          (HPerm I) q13 :); have q29 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q13) q27) q28 :); have q31 := (fun (q30 : NSA.Obj.El q13.obj) => @cap._proof_1 J n j₀ (q2 (ieval q14 q30)) t :); have q33 := (@legal_auto _ _ _ q32
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
          (fixed ℕ) Transfer.Prog.empty n) J) t) q13 :); have q34 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q35 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q33 (Plot.app
          (Plot.asLegal q4 q13) q34) :); have q36 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q35 (@legal_auto _ _ _ (NSA.instAllLegalEl J) j₀ q13) :); have q37 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const q3 (Net I J)
          (ieval p t) q13) (fun i => cap j₀ (q2 (ieval q14 i)) t) (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q36) :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q13 :); have q39 := (Plot.app (Plot.app (ly q13) q38)
          (Plot.app (Plot.asLegal q4 q13) q34) :); have q40 := (Plot.app (Plot.app q26 (Plot.app (Plot.app q29 q37) q16)) q39 :); (Plot.app q25 q40 :) :); have q43 := (@plot_fun q1 (fun i => NSA.Obj.El J) (fun i x => Scale.R G)
          (internalSpace Dyn) q42 (fun i => instLawElInternalSpaceDyn J) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => variance (gossip (ieval (ieval (ieval p t) (cap j₀ (q2 i) t)) j) (Y t (q2 i)))) q41 :);
          (Plot.app q12 q43 :)
        have q45 := @instHFiniteOfTestable _ qi3
        have q46 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q42 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => variance (gossip (ieval (ieval (ieval p t)
          (cap j₀ i t)) j) (Y t i))) q44
        have q47 := @instHFiniteArr _ _ (instHFiniteHFin n) q45
        have q48 := @instNonemptyElArr (HFin n) _ qi4
        let q49 := HDist.measure (HDist.unif q3)
        have q50 := @HMeasure.slim_of_testable _ q49 qi5
        have q51 := @instModMassMeasure q3 G (HDist.unif q3)
        have q52 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q49) (fun i => ravg fun j => variance (gossip (ieval (ieval (ieval p t) (cap j₀ i t)) j) (Y t i))) q46
        have q67 := fun (q53 : Probe) (q54 : NSA.Obj.El q53.obj → NSA.Obj.El q3) (q55 : Plot q54) => have q56 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q53 :); have q57 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) I q53 :); have q58 := (Plot.app (Plot.app (@legal_variance G kx C q53) q56) q57 :); have q60 := (plot_proof (fun (q59 : NSA.Obj.El q53.obj) => qi1) :); have q61 := (@Plot.app _ _ _ _ _ _ _ _ q58 (fun
          (q59 : NSA.Obj.El q53.obj) => qi1) q60 :); have q63 := (plot_proof (fun (q62 : NSA.Obj.El q53.obj) => qi2) :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ q61 (fun (q62 : NSA.Obj.El q53.obj) => qi2) q63 :);
          have q65 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q53 :); (Plot.app q64 (Plot.app (Plot.app (ly q53) q65) q55) :)
        have q68 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q42 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance (Y t i)) q67
        have q69 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q49) (fun i => variance (Y t i)) q68
        have q70 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
        have q71 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q50 q51 _ (@instSupportSupp q3 q49)
        have q72 := @Scale.instIsStrictOrderedRingR G
        have q73 := @instDisplayRElRexpectOfNat _ G _ q50
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ q52 (Sums.mul_left _ (Scale.res G rate) q69) q70 q0)); intro x
    exact mild_decay (h t tn x) _ (by exact fun I_1 => Plot.app (Plot.app (ly I_1) (legal_auto t I_1)) (legal_auto x I_1)) (m.within t x)
  have k := decay (lf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (Deck n J) J_1)) (plot_proof fun i => ‹Testable (Deck n J)›)) (plot_proof fun i =>
                              instHFiniteArr)) (plot_proof fun i => instNonemptyElArr)) (plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_variance J_2) (legal_auto V J_2)) (legal_auto I J_2)) (plot_proof
    fun i => ‹Testable I›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (Plot.app (Plot.app (ly J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›))) c (fun t => ravg (fun x =>
    variance (Y t x))) rate
    (by unfold rate; norm_num) (by unfold rate; norm_num) (by (set_option backward.isDefEq.respectTransparency false in
                                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                               let q5 := Tropic.Step.one q4
                                                               have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                               let q8 := Tropic.Step.two q4
                                                               let q9 : (Hy ℝ) := hnatCast c.L
                                                               have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q9 q5) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                                               let q11 : (Hy ℝ) := hnatCast c.g
                                                               have q12 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q11 q5) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
                                                               have q13 := Tropic.Step.prod_nz q4 q9 q11 (q9 * q11) rfl (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                               let q14 : (Hy ℝ) := hnatCast (Clock.t c)
                                                               let q15 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => hnatCast n) (Tropic.fork q4 2 (fun h => q14)
                                                                                                  (Tropic.fork q4 3 (fun h => q9) fun h => q11))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => q9 * q11) (Tropic.fork q4 6 (fun h =>
                                                                 Tropic.Step.cost q4 q9) fun h => hnatCast (Clock.q c))) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (hnatCast (Clock.q c))) (Tropic.fork q4 9 (fun h =>
                                                                 Tropic.Op.sub q4 q14 (q9 * q11)) fun h => Tropic.Op.sub q4 q11 q9))) }
                                                               have q16 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q15 3 q9 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5
                                                                 (q9 * q11) 19 rfl rfl) (@Eq.refl (Hy ℝ) (q9 * q11)) q13
                                                               have q17 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (hnatCast (Clock.q c)) q9) _ q16
                                                               have q18 := Tropic.spot_intro q4 q15 1 (hnatCast n) 19 rfl rfl
                                                               have q20 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (hnatCast (Clock.q c)) q9)
                                                               have q23 := Tropic.spot_intro q4 q15 6 (Tropic.Step.cost q4 q9) 19 rfl rfl
                                                               have q24 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (hnatCast (Clock.q c)) q9)
                                                               have q25 := Tropic.Mag.marked _ _ _ _ _ q23 (Tropic.Mag.rightMark _ _ _ _ q24)
                                                               have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q25 2) _ (@Tropic.Mag.times q4 q15 _ _ (@Tropic.Mag.weak q4 q15 _ q8 q9 _
                                                                 (Tropic.spot_intro q4 q15 3 q9 19 rfl rfl) _ _ q23 (@Tropic.Step.cost_lb q4 q9) (Tropic.Step.cmp_z _ _ _ _ q10) q20) 2)
                                                               have q29 := Tropic.spot_intro q4 q15 9 (Tropic.Op.sub q4 q14 (q9 * q11)) 19 rfl rfl
                                                               have q30 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q14 _) (@Clock.t_trigger G c))
                                                               have q43 := Tropic.spot_intro q4 q15 10 (Tropic.Op.sub q4 q11 q9) 19 rfl rfl
                                                               have q44 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q11 q9)) (Tropic.Op.leSub q4 q11 q9) (@And.right _ _ (@Clock.g_trigger G c))
                                                               have q49 := fun (q47 : Tropic.Good q4 true true q11) => have q48 := (Tropic.Step.sign_zero q4 q11 (trop_hnatCast c.g) q47 :); (Tropic.Step.cmp_z _ _ _ _ q12 q48 :)
                                                               have q51 := fun (q41 : ¬Tropic.Cmp q4 q8 q11 q9) => have q42 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q15 3 q9 19 rfl rfl) q41 :);
                                                                 have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))
                                                                 (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q43 q44) :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q11 _ (@Tropic.Lin.radd q4 q15 _ _
                                                                 (@Tropic.spot_intro q4 q15 10 _ 19 rfl rfl) q9 _ (Tropic.spot_intro q4 q15 3 q9 19 rfl rfl) q11 _ (Tropic.spot_intro q4 q15 4 q11 19 rfl rfl)
                                                                 (@Tropic.Op.subRow q4 q11 q9))) _ q45 :); (Tropic.Lin.finish q4 q15 true q11 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q4 q15 4 q11 19 rfl rfl)
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 3)))
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) q46 0 (@Tropic.checked q4 q15 _ 19 rfl rfl) q49 :)
                                                               have q52 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 4 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 q9 19 rfl rfl) (Classical.byContradiction q51)
                                                                 (Tropic.Step.cmp_z _ _ _ _ q12) q20
                                                               have q54 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) 19 rfl rfl
                                                               have q56 := Tropic.spot_intro q4 q15 7 (hnatCast (Clock.q c)) 19 rfl rfl
                                                               have q57 := Tropic.spot_intro q4 q15 8 (Tropic.Step.cost q4 (hnatCast (Clock.q c))) 19 rfl rfl
                                                               have q58 := @Iff.mp _ (¬Tropic.Cmp q4 q9 (hnatCast (Clock.q c)) q5) (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))
                                                               have q59 := Tropic.Mag.weak _ _ _ q8 _ _ q56 _ _ q57 (Tropic.Step.cost_lb q4 (hnatCast (Clock.q c))) (Tropic.Step.cmp_z _ _ _ _ q58) q20
                                                               have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q15 _ _ _ (@Tropic.spot_intro q4 q15 8 _ 19 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ q9 q24)) _ q59
                                                               have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q15 _ _ (@Tropic.Mag.ofOne q4 q15 _ (Tropic.spot_intro q4 q15 0 q5 19 rfl rfl))) _ q60
                                                               have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q5 19 rfl rfl) _ _ q56 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))) q7 _ q61
                                                                 (@Tropic.checked q4 q15 _ 19 rfl rfl)
                                                               have q64 := fun (q1 : @Not (@Grow (Hy ℝ) _ _ (hnatCast (Clock.q c)) (hnatCast n) 1)) => have q19 := (Tropic.Step.cmp_z q4 (hnatCast (Clock.q c)) (hnatCast n) q5 q1 :);
                                                                 have q21 := (Tropic.Mag.weak _ _ _ q8 _ _ q18 _ _ (Tropic.spot_intro q4 q15 2 q14 19 rfl rfl) w q19 q20 :); have q22 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _
                                                                 (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q5 19 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q21 _ q17) :); have q36 := (fun (q33 : Tropic.Good q4 true true q14) =>
                                                                 have q34 := (Tropic.Step.sign_zero q4 q14 (trop_hnatCast (Clock.t c)) q33 :); (Tropic.Step.cmp_link q4 q8 (hnatCast n) q14 w q19 q34 :) :); have q38 := (fun
                                                                 (q27 : ¬Tropic.Cmp q4 q8 q14 (q9 * q11)) => have q28 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q15 5 (q9 * q11) 19 rfl rfl) q27 :);
                                                                 have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))
                                                                 (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q29 q30) :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q14 _ (@Tropic.Lin.radd q4 q15 _ _
                                                                 (@Tropic.spot_intro q4 q15 9 _ 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 (q9 * q11) 19 rfl rfl) q14 _ (Tropic.spot_intro q4 q15 2 q14 19 rfl rfl)
                                                                 (@Tropic.Op.subRow q4 q14 _))) _ q31 :); (Tropic.Lin.finish q4 q15 true q14 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q4 q15 2 q14 19 rfl rfl)
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) q32 0
                                                                 (@Tropic.checked q4 q15 _ 19 rfl rfl) q36 :) :); have q39 := (Tropic.Step.cmp_link q4 q8 (hnatCast n) q14 w q19 :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                 (Tropic.spot_intro q4 q15 2 q14 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 (q9 * q11) 19 rfl rfl) (Classical.byContradiction q38) q39 q20 :);
                                                                 have q53 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q40 _ q52) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                 (Tropic.spot_intro q4 q15 0 q5 19 rfl rfl) _ _ q18 q1 q7 _ (Tropic.Mag.plus _ _ _ _ q22 _ q53) q54 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q62) :)
                                                               exact Classical.byContradiction q64)) step
  have e : ravg (fun x => variance (Y 0 x)) =ₐ[c.d] variance F := by
    (suffices q0 : ∀ (i : NSA.Obj.El (Deck n J)), AlmostEq (Clock.d c) (variance (Y 0 i)) (variance F) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4 qi5
        let q3 := Deck n J
        have q15 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) I q1 :); have q7 := (Plot.app (Plot.app (@legal_variance G kx C q1) q5) q6 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ q7 (fun (q8 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q8 : NSA.Obj.El q1.obj) =>
          qi1)) :); have q11 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q13 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (fixed ℕ)) 0 q1 :); (Plot.app q12 (Plot.app (Plot.app (ly q1) q13) q4) :)
        have q16 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance (Y 0 i)) q15
        have q17 := @instHFiniteArr _ _ (instHFiniteHFin n) (@instHFiniteOfTestable _ qi3)
        have q18 := @instNonemptyElArr (HFin n) _ qi4
        let q19 := HDist.measure (HDist.unif q3)
        have q20 := @HMeasure.slim_of_testable _ q19 qi5
        have q21 := @instModMassMeasure q3 G (HDist.unif q3)
        have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q19) (fun i => variance (Y 0 i)) q16
        have q23 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q20) (variance F) rfl
        have q24 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
        have q25 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q20 q21 _ (@instSupportSupp q3 q19)
        have q26 := @Scale.instIsStrictOrderedRingR G
        have q27 := @instDisplayRElRexpectOfNat _ G _ q20
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay ravg false (Clock.d c)) _ _ _ _ q22 q23 q24 q0)); intro x
    unfold variance; (suffices q0 : ∀ (i : NSA.Obj.El I), AlmostEq (Clock.d c) (ravg fun i' => Flag.d (Y 0 x i) (Y 0 x i') ^ 2) (ravg fun i' => Flag.d (F i) (F i') ^ 2) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 qi2 _ _ _
                         let q4 : (Space.{1}) := internalSpace Dyn
                         let q26 := Space.witness q4
                         have q28 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _
                           (Plot.app (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :);
                           have q11 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :);
                           have q25 := (fun (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :);
                           have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q13 :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Deck n J)) x q13 :); have q20 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13)
                           (plot_id q13) :); have q21 := (Plot.app (Plot.app (Plot.app (ly q13) q18) q19) (Plot.app (Plot.asLegal q3 q13) q20) :); have q22 := (Plot.app (Plot.app (@Flag.legal_d G kx C q13) q17) q21 :); have q23 := (Plot.app
                           (Plot.app (Plot.app (ly q13) q18) q19) q16 :); (Plot.app (@Scale.legal_pow G 2 q13) (Plot.app q22 q23) :) :); have q27 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q26 (fun i =>
                           instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (Y 0 x (q2 i)) (Y 0 x i') ^ 2) q25 :); (Plot.app q12 q27 :)
                         have q29 := @instHFiniteOfTestable _ qi1
                         have q30 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i' => Flag.d (Y 0 x i) (Y 0 x i') ^ 2) q28
                         let q31 := HDist.measure (HDist.unif I)
                         have q32 := @HMeasure.slim_of_testable _ q31 qi1
                         have q33 := @instModMassMeasure I G (HDist.unif I)
                         have q34 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q31) (fun i => ravg fun i' => Flag.d (Y 0 x i) (Y 0 x i') ^ 2) q30
                         have q59 := fun (q35 : Probe) (q36 : NSA.Obj.El q35.obj → NSA.Obj.El I) (q37 : Plot q36) => have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q35 :); have q40 := (plot_proof (fun
                           (q39 : NSA.Obj.El q35.obj) => qi1) :); have q41 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q35) q38) (fun (q39 : NSA.Obj.El q35.obj) => qi1) q40 :); have q43 := (plot_proof (fun
                           (q42 : NSA.Obj.El q35.obj) => q29) :); have q44 := (@Plot.app _ _ _ _ _ _ _ _ q41 (fun (q42 : NSA.Obj.El q35.obj) => q29) q43 :); have q46 := (plot_proof (fun (q45 : NSA.Obj.El q35.obj) => qi2) :);
                           have q47 := (@Plot.app _ _ _ _ _ _ _ _ q44 (fun (q45 : NSA.Obj.El q35.obj) => qi2) q46 :); have q57 := (fun (q48 : Probe) (q49 : NSA.Obj.El (Arr q48.obj q35.obj)) (q50 : NSA.Obj.El q48.obj → NSA.Obj.El I)
                           (q51 : Plot q50) => have q52 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q48 :); have q53 := (Plot.app (@legal_ieval_const q48.obj q35.obj q49 q48) (plot_id q48) :); have q54 := (Plot.app (lF q48) (Plot.app
                           (Plot.asLegal q37 q48) q53) :); have q55 := (Plot.app (Plot.app (@Flag.legal_d G kx C q48) q52) q54 :); (Plot.app (@Scale.legal_pow G 2 q48) (Plot.app q55 (Plot.app (lF q48) q51)) :) :); have q58 := (@plot_fun q35
                           (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q26 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (F (q36 i)) (F i') ^ 2) q57 :);
                           (Plot.app q47 q58 :)
                         have q60 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i' => Flag.d (F i) (F i') ^ 2) q59
                         have q61 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q31) (fun i => ravg fun i' => Flag.d (F i) (F i') ^ 2) q60
                         have q62 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
                         have q63 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q32 q33 _ (@instSupportSupp I q31)
                         have q64 := @Scale.instIsStrictOrderedRingR G
                         have q65 := @instDisplayRElRexpectOfNat _ G _ q32
                         exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay ravg false (Clock.d c)) _ _ _ _ q34 q61 q62 q0)); intro i; 
                                         (suffices q0 : ∀ (i_1 : NSA.Obj.El I), AlmostEq (Clock.d c) (Flag.d (Y 0 x i) (Y 0 x i_1) ^ 2) (Flag.d (F i) (F i_1) ^ 2) from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 qi2 _ _ _
                                             have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q5 := (@legal_auto _ _ _
                                               (@Flag.instAllLegal G kx C V) (Y 0 x i) q1 :); have q6 := (Plot.app (Plot.app (@Flag.legal_d G kx C q1) q4) q5 :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q1 :);
                                               have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Deck n J)) x q1 :); have q9 := (Plot.app q6 (Plot.app (Plot.app (Plot.app (ly q1) q7) q8) q3) :); (Plot.app (@Scale.legal_pow G 2 q1) q9 :)
                                             have q11 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                               (fun i_1 => Flag.d (Y 0 x i) (Y 0 x i_1) ^ 2) q10
                                             have q12 := @instHFiniteOfTestable _ qi1
                                             let q13 := HDist.measure (HDist.unif I)
                                             have q14 := @HMeasure.slim_of_testable _ q13 qi1
                                             have q15 := @instModMassMeasure I G (HDist.unif I)
                                             have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q13) (fun i_1 => Flag.d (Y 0 x i) (Y 0 x i_1) ^ 2) q11
                                             have q24 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El I) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q17 :); have q21 := (@legal_auto _ _ _
                                               (@Flag.instAllLegal G kx C V) (F i) q17 :); have q22 := (Plot.app (Plot.app (@Flag.legal_d G kx C q17) q20) q21 :); (Plot.app (@Scale.legal_pow G 2 q17) (Plot.app q22 (Plot.app
                                               (lF q17) q19)) :)
                                             have q25 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                               (fun i_1 => Flag.d (F i) (F i_1) ^ 2) q24
                                             have q26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q13) (fun i_1 => Flag.d (F i) (F i_1) ^ 2) q25
                                             have q27 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
                                             have q28 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ (@instSupportSupp I q13)
                                             have q29 := @Scale.instIsStrictOrderedRingR G
                                             have q30 := @instDisplayRElRexpectOfNat _ G _ q14
                                             exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay ravg false (Clock.d c)) _ _ _ _ q16 q26 q27 q0)); intro j
    exact d_sq_near (m.zero _ _) (m.zero _ _)
      (by (set_option backward.isDefEq.respectTransparency false in
           let q2 := Flag.d (Y 0 x i) (Y 0 x j) ^ 2
           have q4 := @Scale.instIsStrictOrderedRingR G
           let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
           let q6 := Tropic.Step.one q5
           have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
           let q10 := Tropic.Op.sub q5 q2 (dim V)
           let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => dim V) fun h => q10) }
           have q12 := d_sq_unit (Cast.within m 0 x i) (Cast.within m 0 x j)
           have q13 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 (dim V)) q12
           have q14 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) q13
           let q20 := Scale.res G (hnatCast (Clock.q c))
           have q28 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
           have q30 := fun (q1 : ¬Grow (Clock.d c) q2 1) => have q21 := (fun (q18 : Tropic.Good q5 true true q2) => have q19 := (Tropic.Step.sign_zero _ _ (@Tropic.Step.pow_even q5 _ q2 1 rfl) q18 :);
             (Tropic.Step.cmp_z q5 q20 q2 q6 q1 q19 :) :); have q23 := (fun (q9 : ¬Tropic.Promo q5 true q2 (dim V)) => have q15 := (Tropic.Lin.ofNotPromo q5 q11 q2 true (dim V) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q5 q11 2
             (dim V) 7 rfl rfl) q9 :); have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q14 :); have q17 := (Tropic.Lin.plus _ _ _ _ _
             (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
             (@Tropic.Op.subRow q5 q2 _))) _ q16 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
             (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 7 3))))) q17 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q21 :) :); have q24 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23) :); have q25 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q24
             (Tropic.Step.cmp_z q5 q20 q2 q6 q1) :); have q26 := (Tropic.Mag.weak q5 q11 q20 q20 (dim V) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q5 q11 2 (dim V) 7 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 7 0))
             (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) vol q25 (Tropic.Mag.rootMark q5 q20) :); have q27 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2
             (dim V) 7 rfl rfl) q24 (Tropic.Step.cmp_z q5 q20 q2 q6 q1) (Tropic.Mag.twoMark q5 q20) :); have q29 := (Tropic.Mag.forceOut q5 q11 q20 q20 q6 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) q2
             (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q1 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
             (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) (Tropic.Mag.plus _ _ _ _ q26 _ q27) q28 :); (Tropic.Mag.finish _ _ q29 :)
           exact Classical.byContradiction q30))
  have b : 0 ≤ rate^n ∧ rate^n ≤ 1 := by
    unfold rate; (suffices q0 : ∀ {x27 : ℕ}, @And (@LE.le ℝ _ 0 ((OfNat.ofNat (nat_lit 1) - OfNat.ofNat (nat_lit 1) / Nat.cast (nat_lit 2000000)) ^ x27)) (@LE.le ℝ _ ((OfNat.ofNat (nat_lit 1) - OfNat.ofNat (nat_lit 1) / Nat.cast
                    (nat_lit 2000000)) ^ x27) 1) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1999998)
                     let q6 : (NSA.Obj.El (fixed ℝ)) := 1 / 2000000
                     let q7 := 1 - q6
                     have q9 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 2000000
                     have q25 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                       have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ q9 _
                       (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q8 (@Transfer.tr_std q1 ℝ _)) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q6 _ (fun i => 1 / Nat.cast 2000000) q8 q10 :);
                       have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub 1 q6) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => 1 - 1 / Nat.cast 2000000)
                       (@Transfer.Prog.models_empty q1) q12 :); have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q13 q3 :);
                       have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℕ NPow.toPow q7 n) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q7 ^ n) _ (fun i =>
                       (1 - 1 / Nat.cast 2000000) ^ q2 i) q4 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q7 ^ n) _ (fun i =>
                       (1 - 1 / Nat.cast 2000000) ^ q2 i) (@Transfer.Prog.models_empty q1) q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q18 (@Transfer.tr_std q1 ℝ 1) :);
                       have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q17 q20) (fun (q21 : ShelfModel.Sample) => @q0 (q2 q21)) :);
                       (Transfer.doneBase q1 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                     exact Transfer.doneClose _ _ q25); rename_i qc0; clear n p Y qc0 m shrink h w ly step k e; intro n); norm_num
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have d := e.le.mul_left_nonneg (z := G.res (rate^n)) (by (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 := rate ^ n
                                                            let q3 := Scale.res G q2
                                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                            let q7 := Tropic.Step.one q6
                                                            let q9 := Scale.R.val q3
                                                            let q14 := Tropic.Step.two q6
                                                            let q15 := q2 - q9
                                                            let q16 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q9
                                                            let q17 := Tropic.Op.sub q6 q2 q7
                                                            let q18 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q7) fun h => q16)) (Tropic.fork q6 4
                                                              (Tropic.fork q6 3 (fun h => q9) fun h => q17) (Tropic.fork q6 5 (fun h => q2) fun h => Tropic.Step.zero q6)) }
                                                            have q20 := @Iff.mp (q2 ≤ 1) (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 q2 q7) (And.right b)
                                                            have q21 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q6 q18 4 q17 9 rfl rfl) q20
                                                            have q35 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q6 q18 5 q2 9 rfl rfl) (And.left b)
                                                            have q55 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q16 _ (Tropic.spot_intro q6 q18 2 q16 9 rfl rfl) q9 _
                                                              (Tropic.spot_intro q6 q18 3 q9 9 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 6 _ 9 rfl rfl) (@Tropic.Op.subRow q6 _ q9)))
                                                            have q56 := Tropic.spot_intro q6 q18 6 (Tropic.Step.zero q6) 9 rfl rfl
                                                            have q64 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                                            have q66 := fun (q1 : ¬0 ≤ q3) => have q11 := (fun (q8 : Tropic.Good q6 false false q9) => have q10 := (@Iff.mpr _ (Tropic.Good q6 true false q9) (@RTrop.le G 0 q3)
                                                              (Tropic.Step.of_zero q6 q9 false q8) :); (q1 q10 :) :); have q12 := (Tropic.Step.cmp_link q6 (Scale.v G) q9 q7 (@Scale.R.mod G q3) q11 :); have q31 := (fun (q4 : ¬Tropic.Cmp q6
                                                              (Scale.v G) q2 q7) => have q26 := (fun (q24 : Tropic.Good q6 true true q2) => Tropic.Step.cmp_z _ _ _ _ q4 (Tropic.Step.sign_zero q6 q2 (And.left b) q24) :); have q28 := (fun
                                                              (q13 : ¬Tropic.Cmp q6 q14 q2 q7) => have q19 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) q13 :); have q22 := (Tropic.Lin.plus _ _ _ _
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) q21 :); have q23 := (Tropic.Lin.plus _ _ _ _ _
                                                              (@Tropic.Lin.ofZero q6 _ _ q2 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 9 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 1 q7 9 rfl rfl) q2 _
                                                              (@Tropic.spot_intro q6 _ 5 q2 9 rfl rfl) (@Tropic.Op.subRow q6 q2 q7))) _ q22 :); (Tropic.Lin.finish q6 q18 true q2 true (Tropic.Pack.spot (Nat.pow 9 5))
                                                              (@Tropic.spot_intro q6 _ 5 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 1)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 9 4))))) q23 0 (@Tropic.checked q6 q18 _ 9 rfl rfl) q26 :) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q2 9 rfl rfl) _ _
                                                              (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q4) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                                              have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 9 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 q2 9 rfl rfl) q4 q12 _ q29
                                                              (@Tropic.checked q6 q18 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q31) :);
                                                              have q33 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q32 :); have q40 := (fun (q39 : Tropic.Good q6 true false q9) => q1 (@Iff.mpr _ _
                                                              (@RTrop.le G 0 q3) q39) :); have q42 := (fun (q34 : ¬Tropic.Promo q6 true q9 q15) => have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                              (Tropic.spot_intro q6 q18 0 q15 9 rfl rfl) q34 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 5)) q35 (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 9 0))) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q9 _ (@Tropic.Lin.radd q6 q18 q15 _ (@Tropic.spot_intro q6 q18 0 q15 9 rfl rfl) q9 _
                                                              (Tropic.spot_intro q6 q18 3 q9 9 rfl rfl) q2 _ (Tropic.spot_intro q6 q18 5 q2 9 rfl rfl) (@Tropic.Op.subRow q6 q2 q9))) _ q37 :); (Tropic.Lin.finish q6 q18 true q9 false
                                                              (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q6 q18 3 q9 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                                              (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 9 0))))) q38 0 (@Tropic.checked q6 q18 _ 9 rfl rfl) q40 :) :); have q43 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42) :); have q48 := (fun (q45 : @Eq
                                                              (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q9) => have q46 := (Tropic.Step.of_zero q6 q9 false (@Iff.mp _ _ (@Tropic.Op.eqZero q6 q9) q45) :); have q47 := (@Iff.mpr _
                                                              (Tropic.Good q6 true false q9) (@RTrop.le G 0 q3) q46 :); (q1 q47 :) :); have q49 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q3) (Iff.mpr (@Iff.refl _) q48) :); have q51 := (fun
                                                              (q44 : ¬Tropic.Cmp q6 (Scale.v G) q7 q16) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q16) (@Iff.refl _) q49 (@Iff.mpr _ _ (@Iff.refl _) q44) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _
                                                              (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q18 2 q16 9 rfl rfl) (Classical.byContradiction q51) q12 (Tropic.Mag.rootMark q6 (Scale.v G)) :);
                                                              have q53 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q6 q18 3 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q18 0 q15 9 rfl rfl) q43 q11 (Tropic.Mag.twoMark q6
                                                              (Scale.v G)) :); have q59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q12 :); have q61 := (fun (q54 : ¬Tropic.Cmp q6 q14 q16 q9) =>
                                                              have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q18 3 q9 9 rfl rfl) q54 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 9 6))) (Tropic.Lin.ofGood _ _ false q16 true _ _ q56 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q57 :); (Tropic.Lin.finish q6 q18 false q16 true (Tropic.Pack.spot
                                                              (Nat.pow 9 2)) (Tropic.spot_intro q6 q18 2 q16 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                              (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.spot
                                                              (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q58) 0 (@Tropic.checked q6 q18 _ 9 rfl rfl) q59 :) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _
                                                              (Tropic.spot_intro q6 q18 2 q16 9 rfl rfl) _ _ (Tropic.spot_intro q6 q18 3 q9 9 rfl rfl) (Classical.byContradiction q61) q59 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                                              have q63 := (Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.plus _ _ _ _ q53 _ q62) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q15 9 rfl rfl) _ _
                                                              (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) q33 (Tropic.Step.cmp_link _ q14 _ _ q43 q11) _ q63 q64 :); (Tropic.Mag.finish _ _ q65 :)
                                                            exact Classical.byContradiction q66)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                       let q2 := rate ^ n
                                                                                                       let q3 := Scale.res G q2
                                                                                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                       let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                                       let q7 := Tropic.Step.one q6
                                                                                                       let q9 := Scale.R.val q3
                                                                                                       let q10 := q2 - q9
                                                                                                       let q12 := Tropic.Step.two q6
                                                                                                       let q13 := Tropic.Op.sub q6 q2 q7
                                                                                                       let q14 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2) (Tropic.fork q6 2
                                                                                                         (fun h => q10) (Tropic.fork q6 3 (fun h => q9) fun h => q13)) }
                                                                                                       have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 2 q10 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q9 7 rfl rfl) _ _
                                                                                                         (Tropic.spot_intro q6 q14 1 q2 7 rfl rfl) (Tropic.Op.subRow q6 q2 q9)
                                                                                                       have q16 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                                                                                       have q21 := Tropic.Mag.twoMark q6 (Scale.R.val (Scale.res G (hnatCast (Clock.q c))))
                                                                                                       have q25 := @Iff.mp (q2 ≤ 1) (Tropic.Good q6 true true q13) (Tropic.Op.leSub q6 q2 q7) (And.right b)
                                                                                                       have q26 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q6 q14 4 q13 7 rfl rfl) q25
                                                                                                       have q46 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 7 3)))))) 7 rfl rfl
                                                                                                       have q62 := fun (q1 : ¬Grow (Clock.d c) q3 1) => have q19 := (fun (q18 : Tropic.Cmp q6 (Scale.R.val (Scale.res G (hnatCast
                                                                                                         (Clock.q c)))) q9 q7) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ q3 _) q18) :); have q20 := (Tropic.Step.cmp_link q6 (Scale.v G) q9 q7
                                                                                                         (@Scale.R.mod G q3) (Tropic.Step.cmp_z _ _ _ _ q19) :); have q37 := (fun (q17 : Tropic.Cmp q6 q12 q9 q2) =>
                                                                                                         have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 3 q9 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q2 7 rfl rfl) q17
                                                                                                         (Tropic.Step.cmp_z _ _ _ _ q19) q21 :); have q31 := (fun (q29 : Tropic.Good q6 true true q2) => Tropic.Step.cmp_link _ _ _ _ q17
                                                                                                         (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Step.sign_zero q6 q2 (And.left b) q29) :); have q33 := (fun (q23 : ¬Tropic.Cmp q6 q12 q2 q7) =>
                                                                                                         have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 0 q7 7 rfl rfl) q23 :);
                                                                                                         have q27 := (Tropic.Lin.plus q6 q14 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q24 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 7 4))) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ q2 _ (@Tropic.Lin.radd q6 q14 q13 _
                                                                                                         (@Tropic.spot_intro q6 q14 4 q13 7 rfl rfl) q7 _ (Tropic.spot_intro q6 q14 0 q7 7 rfl rfl) q2 _
                                                                                                         (Tropic.spot_intro q6 q14 1 q2 7 rfl rfl) (@Tropic.Op.subRow q6 q2 q7))) _ q27 :); (Tropic.Lin.finish q6 q14 true q2 true
                                                                                                         (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q6 q14 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))))) q28 0
                                                                                                         (@Tropic.checked q6 q14 _ 7 rfl rfl) q31 :) :); have q34 := (Tropic.Step.cmp_link _ _ _ _ q17 (Tropic.Step.cmp_z _ _ _ _ q19) :);
                                                                                                         have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q7 7 rfl rfl)
                                                                                                         (Classical.byContradiction q33) q34 q21 :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q7 7 rfl rfl) _ _
                                                                                                         (Tropic.spot_intro q6 q14 3 q9 7 rfl rfl) q19 q20 _ (Tropic.Mag.plus _ _ _ _ q22 _ q35) (@Tropic.checked q6 q14 _ 7 rfl rfl) :);
                                                                                                         (Tropic.Mag.finish _ _ q36 :) :); have q38 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                         (Tropic.spot_intro q6 q14 1 q2 7 rfl rfl) q37 :); have q42 := (fun (q11 : ¬Tropic.Cmp q6 q12 q9 q10) =>
                                                                                                         have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q14 2 q10 7 rfl rfl) q11 :);
                                                                                                         have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q38 (Tropic.Pack.spot (Nat.pow 7 2)) q39 :);
                                                                                                         (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 3 q9 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q40) 0
                                                                                                         (@Tropic.checked q6 q14 _ 7 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q19) :) :); have q43 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                         (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q19) :); have q44 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
                                                                                                         (Tropic.spot_intro q6 q14 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q9 7 rfl rfl) q19 q20 :);
                                                                                                         have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 3 q9 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q10 7 rfl rfl)
                                                                                                         (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q48 := (fun
                                                                                                         (q8 : ¬Tropic.Cmp q6 (Scale.v G) q7 q10) => have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 2 q10 7 rfl rfl) _ _
                                                                                                         (Tropic.spot_intro q6 q14 0 q7 7 rfl rfl) q8 q43 _ (Tropic.Mag.plus _ _ _ _ q44 _ q45) q46 :); (Tropic.Mag.finish _ _ q47 :) :);
                                                                                                         have q50 := (fun (q4 : Tropic.Cmp q6 (Scale.v G) q2 q7) => @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q10) (@Iff.refl _)
                                                                                                         (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q4) (Classical.byContradiction q48) :); have q57 := (fun
                                                                                                         (q55 : Tropic.Good q6 true true q2) => Tropic.Step.cmp_z _ _ _ _ q50 (Tropic.Step.sign_zero q6 q2 (And.left b) q55) :);
                                                                                                         have q59 := (fun (q51 : ¬Tropic.Cmp q6 q12 q2 q7) => have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                         (Tropic.spot_intro q6 q14 0 q7 7 rfl rfl) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 7 0))) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) q26 :); have q54 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                         (@Tropic.Lin.ofZero q6 q14 _ q2 _ (@Tropic.Lin.radd q6 q14 q13 _ (Tropic.spot_intro q6 q14 4 q13 7 rfl rfl) q7 _
                                                                                                         (Tropic.spot_intro q6 q14 0 q7 7 rfl rfl) q2 _ (Tropic.spot_intro q6 q14 1 q2 7 rfl rfl) (@Tropic.Op.subRow q6 q2 q7))) _ q53 :);
                                                                                                         (Tropic.Lin.finish q6 q14 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q6 q14 1 q2 7 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 7 4))))) q54 0 (@Tropic.checked q6 q14 _ 7 rfl rfl) q57 :) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                         (Tropic.spot_intro q6 q14 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q7 7 rfl rfl) (Classical.byContradiction q59)
                                                                                                         (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                         (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 7 rfl rfl) q50 q20 _ q60
                                                                                                         (@Tropic.checked q6 q14 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :)
                                                                                                       exact Classical.byContradiction q62))
  exact k.trans d

/- Along a sample trajectory, the mean convex cost descends if the
permutations respect its indexing. -/
omit [Testable J] [Nonempty J] [Testable (Deck n J)] in
set_option maxHeartbeats 4000000 in
theorem cost (w : (n : ℝˢ) ≼ c.t)
    (f : I → V.Flag → G.R) (lf : Legal f)
    (cv : ∀ i X Z, f i (X.mid Z) ≤ (f i X + f i Z)/2)
    (x : Deck n J)
    (inv : ∀ t, t < n → ∀ i, f (p t (cap j₀ x t) (get j₀ x t) i) = f i) :
    ravg (fun i => f i (Y n x i)) ≤ ravg (fun i => f i (Y 0 x i)) := by
  have ly : Legal Y := m.lic
  refine Legal.descend (f := fun t => ravg (fun i => f i (Y t x i))) (by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto I J_1)) (plot_proof fun i => ‹Testable I›))
                                                                           (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_2 r x_2 a => Plot.app (Plot.app (lf J_2) ‹Plot x_2›)
    (Plot.app (Plot.app (Plot.app (ly J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) (legal_auto x J_2)) ‹Plot x_2›))) (by 
                                                                                    (set_option backward.isDefEq.respectTransparency false in
                                                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                     let q5 := Tropic.Step.one q4
                                                                                     have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                     let q8 := Tropic.Step.two q4
                                                                                     let q9 : (Hy ℝ) := hnatCast c.L
                                                                                     have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q9 q5) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                                                                     let q11 : (Hy ℝ) := hnatCast c.g
                                                                                     have q12 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q11 q5) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
                                                                                     let q13 := q9 * q11
                                                                                     have q14 := Tropic.Step.prod_nz q4 q9 q11 q13 rfl (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                                                     let q15 : (Hy ℝ) := hnatCast (Clock.t c)
                                                                                     let q16 : (Hy ℝ) := hnatCast (Clock.q c)
                                                                                     let q17 := Tropic.Op.sub q4 q11 q9
                                                                                     let q18 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h =>
                                                                                                                        hnatCast n) fun h => q15)) (Tropic.fork q4 3 (fun h => q9) (Tropic.fork q4 4 (fun h => q11) fun h => q13)))
                                                                                                                        (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 7 (fun h => q16) fun h =>
                                                                                       Tropic.Step.cost q4 q16)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Scale.v G) fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 11
                                                                                       (fun h => Tropic.Op.sub q4 q15 q13) fun h => q17))) }
                                                                                     have q19 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q18 3 q9 19 rfl rfl) _ _ (Tropic.spot_intro q4 q18 4 q11 19 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q4 q18 5 q13 19 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13) q14
                                                                                     let q20 := Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v G) q9) q16
                                                                                     have q21 := Tropic.spot_intro q4 q18 1 (hnatCast n) 19 rfl rfl
                                                                                     have q26 := Tropic.Mag.leftMark q4 q20 (Tropic.Mag.join q4 (Scale.v G) q9) q16 (Tropic.Mag.rootMark q4 q20)
                                                                                     have q27 := Tropic.spot_intro q4 q18 6 (Tropic.Step.cost q4 q9) 19 rfl rfl
                                                                                     have q28 := Tropic.Mag.marked _ _ _ _ _ q27 (Tropic.Mag.rightMark _ _ _ _ q26)
                                                                                     have q29 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q28 2) _ (@Tropic.Mag.times q4 q18 q20 _ (@Tropic.Mag.weak q4 q18 q20 q8 q9 _
                                                                                       (Tropic.spot_intro q4 q18 3 q9 19 rfl rfl) _ _ q27 (@Tropic.Step.cost_lb q4 q9) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q4 q20)) 2)
                                                                                     have q32 := Tropic.spot_intro q4 q18 11 (Tropic.Op.sub q4 q15 q13) 19 rfl rfl
                                                                                     have q33 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q15 q13) (@Clock.t_trigger G c))
                                                                                     have q46 := @Iff.mp _ (Tropic.Good q4 true true q17) (Tropic.Op.leSub q4 q11 q9) (@And.right _ _ (@Clock.g_trigger G c))
                                                                                     have q47 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q4 q18 12 q17 19 rfl rfl) q46
                                                                                     have q52 := fun (q50 : Tropic.Good q4 true true q11) => have q51 := (Tropic.Step.sign_zero q4 q11 (trop_hnatCast c.g) q50 :);
                                                                                       (Tropic.Step.cmp_z _ _ _ _ q12 q51 :)
                                                                                     have q54 := fun (q44 : ¬Tropic.Cmp q4 q8 q11 q9) => have q45 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 3 q9 19 rfl rfl) q44 :);
                                                                                       have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q45 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 19 12))) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q18 _ q11 _ (@Tropic.Lin.radd q4 q18 q17 _
                                                                                       (@Tropic.spot_intro q4 q18 12 q17 19 rfl rfl) q9 _ (Tropic.spot_intro q4 q18 3 q9 19 rfl rfl) q11 _ (Tropic.spot_intro q4 q18 4 q11 19 rfl rfl)
                                                                                       (@Tropic.Op.subRow q4 q11 q9))) _ q48 :); (Tropic.Lin.finish q4 q18 true q11 true (Tropic.Pack.spot (Nat.pow 19 4))
                                                                                                                                    (Tropic.spot_intro q4 q18 4 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                    (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
                                                                                                                                    (Tropic.Pack.spot (Nat.pow 19 12))))) q49 0 (@Tropic.checked q4 q18 _ 19 rfl rfl) q52 :)
                                                                                     have q55 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 4 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q9 19 rfl rfl)
                                                                                       (Classical.byContradiction q54) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q4 q20)
                                                                                     have q57 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                                                                                       (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 19 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) 19 rfl rfl
                                                                                     have q59 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q18 0 q5 19 rfl rfl)
                                                                                     have q60 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q18 8 _ 19 rfl rfl) (@Tropic.Mag.rightMark q4 q20 _ q16 (Tropic.Mag.rootMark q4 q20))
                                                                                     have q61 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q16 q5) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                                                                     have q62 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q4 q18 7 q16 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 8 _ 19 rfl rfl)
                                                                                       (Tropic.Step.cost_lb q4 q16) (Tropic.Step.cmp_z _ _ _ _ q61) (Tropic.Mag.twoMark q4 q20)
                                                                                     have q63 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q59) _ (Tropic.Mag.plus _ _ _ _ q60 _ q62)
                                                                                     have q64 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q18 7 q16 19 rfl rfl) (@Iff.mp _ _
                                                                                       (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))) q7 _ q63 (@Tropic.checked q4 q18 _ 19 rfl rfl)
                                                                                     have q65 := Tropic.spot_intro q4 q18 9 (Scale.v G) 19 rfl rfl
                                                                                     have q66 := Tropic.spot_intro q4 q18 10 (Tropic.Step.cost q4 (Scale.v G)) 19 rfl rfl
                                                                                     have q67 := Tropic.Mag.marked _ _ _ _ _ q66 (Tropic.Mag.leftMark _ _ _ _ q26)
                                                                                     have q68 := @Iff.mp _ (¬Tropic.Cmp q4 q16 (Scale.v G) q5) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                                                     have q69 := Tropic.Mag.weak _ _ _ q8 _ _ q65 _ _ q66 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q4 q20)
                                                                                     have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q59) _ (Tropic.Mag.plus _ _ _ _ q67 _ q69)
                                                                                     have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q5 19 rfl rfl) _ _ q65 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                                       (@Clock.q_trigger G c))) q7 _ q70 (@Tropic.checked q4 q18 _ 19 rfl rfl)
                                                                                     have q73 := fun (q1 : ¬Scale.Mod G (hnatCast n)) => have q22 := (Tropic.Step.cmp_z q4 (Scale.v G) (hnatCast n) q5 q1 :);
                                                                                       have q23 := (Tropic.Mag.weak q4 q18 q20 q8 (hnatCast n) (Tropic.Pack.spot (Nat.pow 19 1)) q21 q15 (Tropic.Pack.spot (Nat.pow 19 2))
                                                                                       (Tropic.spot_intro q4 q18 2 q15 19 rfl rfl) w q22 (Tropic.Mag.twoMark q4 q20) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _
                                                                                       (Tropic.Mag.ofUnit _ _ q20 _ q19) :); have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _
                                                                                       (@Tropic.spot_intro q4 _ 0 q5 19 rfl rfl))) _ q24 :); have q39 := (fun (q36 : Tropic.Good q4 true true q15) => have q37 := (Tropic.Step.sign_zero q4 q15
                                                                                       (trop_hnatCast (Clock.t c)) q36 :); (Tropic.Step.cmp_link q4 q8 (hnatCast n) q15 w q22 q37 :) :); have q41 := (fun (q30 : ¬Tropic.Cmp q4 q8 q15 q13) =>
                                                                                       have q31 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 5 q13 19 rfl rfl) q30 :); have q34 := (Tropic.Lin.plus _ _ _ _
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))
                                                                                       (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q32 q33) :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q18 _ q15 _ (@Tropic.Lin.radd q4 q18 _ _
                                                                                       (@Tropic.spot_intro q4 q18 11 _ 19 rfl rfl) q13 _ (Tropic.spot_intro q4 q18 5 q13 19 rfl rfl) q15 _ (Tropic.spot_intro q4 q18 2 q15 19 rfl rfl)
                                                                                       (@Tropic.Op.subRow q4 q15 q13))) _ q34 :); (Tropic.Lin.finish q4 q18 true q15 true (Tropic.Pack.spot (Nat.pow 19 2))
                                                                                       (Tropic.spot_intro q4 q18 2 q15 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot
                                                                                       (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) q35 0 (@Tropic.checked q4 q18 _ 19 rfl rfl) q39 :) :); have q42 := (Tropic.Step.cmp_link q4 q8
                                                                                       (hnatCast n) q15 w q22 :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q15 19 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q4 q18 5 q13 19 rfl rfl) (Classical.byContradiction q41) q42 (Tropic.Mag.twoMark q4 q20) :);
                                                                                       have q56 := (Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.plus _ _ _ _ q43 _ q55) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                       (Tropic.spot_intro q4 q18 0 q5 19 rfl rfl) _ _ q21 q1 q7 _ (Tropic.Mag.plus _ _ _ _ q25 _ q56) q57 :); have q72 := (Tropic.Mag.joinOut _ _ _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q58 q64) q71 :); (Tropic.Mag.finish _ _ q72 :)
                                                                                     exact Classical.byContradiction q73)) ?_
  intro t tn
  let g := p t (cap j₀ x t) (get j₀ x t)
  have k := m.step t tn x (get j₀ x t)
  rw [write_get] at k
  apply le_trans (b := (ravg (fun i => f i (Y t x i)) + ravg (fun i => f (g i) (Y t x (g i))))/2)
  · (suffices q0 : ∀ (i : NSA.Obj.El I), f i (Y (t + 1) x i) ≤ (f i (Y t x i) + f (HEquiv.eval g i) (Y t x (HEquiv.eval g i))) / 2 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (t + 1) q1 :); have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Deck n J)) x q1 :);
          (Plot.app (Plot.app (lf q1) q3) (Plot.app (Plot.app (Plot.app (ly q1) q4) q5) q3) :)
        let q8 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i (Y (t + 1) x i)) q7
        have q10 := @instHFiniteOfTestable _ qi1
        let q11 := HDist.measure (HDist.unif I)
        have q12 := @HMeasure.slim_of_testable _ q11 qi1
        have q13 := @instModMassMeasure I G (HDist.unif I)
        have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => f i (Y (t + 1) x i)) q9
        have q21 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q15 :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (Deck n J)) x q15 :); have q20 := (Plot.app (Plot.app (Plot.app (ly q15) q18) q19) q17 :); (Plot.app (Plot.app (lf q15) q17) q20 :)
        have q22 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i (Y t x i)) q21
        have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => f i (Y t x i)) q22
        have q29 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
        have q36 := fun (q24 : Probe) (q25 : NSA.Obj.El q24.obj → NSA.Obj.El I) (q26 : Plot q25) => have q28 := (fun (q27 : NSA.Obj.El q24.obj) => @HEquiv.eval._proof_1 I I g (q25 q27) :); have q30 := (@legal_auto _ _ _ q29
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty I) I) g) q24 :); have q31 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q30 q26 :); have q32 := (@Plot.app _ _ _ _ _ _ _ _ (lf q24) (fun i => HEquiv.eval g (q25 i))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q31) :); have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q24 :); have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Deck n J)) x q24 :);
          have q35 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (ly q24) q33) q34) (fun i => HEquiv.eval g (q25 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q31) :); (Plot.app q32 q35 :)
        have q37 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f (HEquiv.eval g i) (Y t x (HEquiv.eval g i))) q36
        have q38 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => f (HEquiv.eval g i) (Y t x (HEquiv.eval g i))) q37
        have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q40 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportSupp I q11)
        have q41 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q14 (Sums.div _ 2 (Sums.add _ q23 q38)) True.intro q0)); intro i; rw [k,inv t tn i]; exact cv ..
  rw [ravg_equiv (hf := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (lf J_1) ‹Plot x_1›) (Plot.app (Plot.app (Plot.app (ly J_1) (legal_auto t J_1)) (legal_auto x J_1)) ‹Plot x_1›)) g (fun i => f i
    (Y t x i)),add_self_div_two]

end Mix
end OAI.NumberTheory.EllipticRank.SAM
