-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Deck
public import OAI.NumberTheory.EllipticRank.SAM.Gossip
public import OAI.NumberTheory.EllipticRank.SAM.Decay

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

variable {I J : NSA.Obj.{0}} {n : ℕˢ}

abbrev Hop (J : NSA.Obj.{0}) := J ×ᵢ Bit
abbrev Trail (n : ℕˢ) (J : NSA.Obj.{0}) := Deck n (Hop J)

namespace Path
open Deck

def follow {I J : Type} {n : ℕ} (p : J → Equiv.Perm I) (x : Fin n → J) : ℕ → Equiv.Perm I
  | 0 => .refl _
  | t+1 =>
    let g := follow p x t
    if h : t < n then g.trans (p (x ⟨t,h⟩)) else g

def route (p : Net I J) (x : Deck n J) (t : ℕˢ) : HPerm I :=
  Transfer.Prog.read ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ((delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2))) × (Fin
    (delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2))) × ℕ) (fun ρ => Equiv.Perm (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (fun ρ => follow (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)
    (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ((delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2))) × (Fin
    (delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ((delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Fin (delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2))
    (Deck n J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => (delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2)) (Net I J) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) J) n) p) x) t) (HPerm I) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q43 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q4 _ I _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q5 i ≃ q5 i) q7 q10 :);
         have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q42 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q2 (q13.run i) → q5 (q13.run i) ≃ q5 (q13.run i)) (q15 : Rep q13.stage p q14) =>
         have q40 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q13.stage n q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q16 (@Transfer.Prog.models_empty q13.stage) q17 :);
         have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q16 i)) (@Transfer.Prog.models_empty q13.stage) q19 :);
         have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q13.run i)) q20 (Rep.reidx q3 q13) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q39 := (fun
         (q23 : Reidx q13.stage) (q24 : (i : ShelfModel.Sample) → Fin (q16 (q23.run i)) → q2 (q13.run (q23.run i))) (q25 : Rep q23.stage x q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run
         (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q6 q13) q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q13.run (q23.run i))) q28 (Rep.reidx
         (Rep.reidx q3 q13) q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q16 (q23.run i)) q29 (Rep.reidx q17 q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)
         (Net I J) _ p _ (fun i => q14 (q23.run i)) q30 (@Rep.reidx _ _ _ p q14 q15 q23) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (Deck n J) _ x _ q24 q31 q25 :); have q34 := (Transfer.Prog.models_push _
         (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run (q23.run i))) q28 (Rep.reidx (Rep.reidx q6 q13) q23) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q34 :); have q37 := (fun (q26 : ShelfModel.Sample → ℕ)
         (q27 : Rep q23.stage t q26) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q26 q32 q27 :); have q36 := (@Transfer.Prog.fits q23.stage
         ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
         ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
         ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (Deck n J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)
         (Net I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
         Type) q4 Transfer.Prog.empty I) J) n) p) x) t) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q5 (q13.run (q23.run i))⟩, q2 (q13.run (q23.run i))⟩, q16 (q23.run i)⟩, q14 (q23.run i)⟩, q24 i⟩, q26 i⟩) q33 q35 :);
         (Transfer.doneBase q23.stage _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℕ) q37 :) :); (Transfer.discharge _ _ (Deck n J) _ _ q22 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q13.stage Type ℕ) q40 :) :); (Transfer.discharge _ _ (Net I J) _ _ q12 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q43 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q45 :)
       exact Transfer.doneClose _ _ q47))

variable (p : Net I J)

@[simp] theorem route_zero (x : Deck n J) (i : I) : route p x 0 i = i := by (suffices q0 : ∀ {I J : Type} {n : ℕ} (p : J → I ≃ I) (x : Fin n → J) (i : I), DFunLike.coe (follow p x 0) i = i from (by
                                                                                set_option backward.isDefEq.respectTransparency false in
                                                                                let q4 := GermKit.U.standard Type
                                                                                have q74 := fun (q29 : ShelfModel.Stage) => have q72 := (fun (q30 : ShelfModel.Sample → Type) (q31 : Rep q29 J q30) => have q34 := (Transfer.Prog.models_push _
                                                                                  (fun ρ => Type) q4 _ J _ q30 (@Transfer.Prog.models_empty q29) q31 :); have q70 := (fun (q32 : ShelfModel.Sample → Type) (q33 : Rep q29 I q32) =>
                                                                                  have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q32 (@Transfer.Prog.models_empty q29) q33 :); have q36 := (Transfer.Prog.models_push _
                                                                                  (fun ρ => Type) q4 _ I _ q32 q35 q33 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _
                                                                                  (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q32 i ≃ q32 i) q34 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :);
                                                                                  have q69 := (fun (q40 : Reidx q29) (q41 : (i : ShelfModel.Sample) → q30 (q40.run i) → q32 (q40.run i) ≃ q32 (q40.run i)) (q42 : Rep q40.stage p q41) =>
                                                                                  have q67 := (fun (q43 : ShelfModel.Sample → ℕ) (q44 : Rep q40.stage n q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q43
                                                                                  (@Transfer.Prog.models_empty q40.stage) q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :);
                                                                                  have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q43 i)) (@Transfer.Prog.models_empty q40.stage) q46 :);
                                                                                  have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q30 (q40.run i)) q47 (Rep.reidx q31 q40) :);
                                                                                  have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q66 := (fun (q50 : Reidx q40.stage) (q51 : (i : ShelfModel.Sample) → Fin
                                                                                  (q43 (q50.run i)) → q30 (q40.run (q50.run i))) (q52 : Rep q50.stage x q51) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q32
                                                                                  (q40.run (q50.run i))) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx (Rep.reidx q33 q40) q50) :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  Type) q4 _ J _ (fun i => q30 (q40.run (q50.run i))) q55 (Rep.reidx (Rep.reidx q31 q40) q50) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                  (fixed ℕ) _ n _ (fun i => q43 (q50.run i)) q56 (Rep.reidx q44 q50) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)
                                                                                  (Net I J) _ p _ (fun i => q41 (q50.run i)) q57 (@Rep.reidx _ _ _ p q41 q42 q50) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2)
                                                                                  (Deck n J) _ x _ q51 q58 q52 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q32 (q40.run (q50.run i))) q55 (Rep.reidx
                                                                                  (Rep.reidx q33 q40) q50) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q61 :); have q64 := (fun (q53 : ShelfModel.Sample → ℕ)
                                                                                  (q54 : @Rep q50.stage (fixed ℕ) (fun i => ℕ) 0 q53) => have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ q53 q59 q54 :);
                                                                                  have q63 := (@Transfer.Prog.fits q50.stage
                                                                                  ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ =>
                                                                                  Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                  ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                                                                  ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (Deck n J) (Transfer.Prog.push
                                                                                  ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                                  (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                  Type) q4 Transfer.Prog.empty I) J) n) p) x) 0) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q32 (q40.run (q50.run i))⟩, q30 (q40.run (q50.run i))⟩, q43
                                                                                  (q50.run i)⟩, q41 (q50.run i)⟩, q51 i⟩, q53 i⟩) q60 q62 :); (Transfer.doneBase q50.stage _ q63 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                  (@Transfer.tr_std q50.stage Type ℕ) q64 :) :); (Transfer.discharge _ _ (Deck n J) _ _ q49 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                  (@Transfer.tr_std q40.stage Type ℕ) q67 :) :); (Transfer.discharge _ _ (Net I J) _ _ q39 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29
                                                                                  (Type 1) Type) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 1) Type) q72 :)
                                                                                have q102 := fun (q1 : ShelfModel.Stage) => have q100 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q10 := (Transfer.Prog.models_push _
                                                                                  (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 q10 q3 :);
                                                                                  have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :); have q98 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) =>
                                                                                  have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  Type) q4 _ (HPerm I) _ (fun i => q2 i ≃ q2 i) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q96 := (fun
                                                                                  (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 n q7) => have q95 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q5 (q15.run i) → q2 (q15.run i) ≃ q2
                                                                                  (q15.run i)) (q17 : Rep q15.stage p q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q15.run i))
                                                                                  (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q8 q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :);
                                                                                  have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q7 (q15.run i))) (@Transfer.Prog.models_empty q15.stage) q19 :);
                                                                                  have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q15.run i)) q20 (Rep.reidx q6 q15) :);
                                                                                  have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q94 := (fun (q23 : Reidx q15.stage) (q24 : (i : ShelfModel.Sample) → Fin (q7
                                                                                  (q15.run (q23.run i))) → q5 (q15.run (q23.run i))) (q25 : Rep q23.stage x q24) => have q92 := (fun (q26 : Reidx q23.stage) (q27 : (i : ShelfModel.Sample) → q2
                                                                                  (q15.run (q23.run (q26.run i)))) (q28 : Rep q26.stage i q27) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q15.run
                                                                                  (q23.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q23) q26) :);
                                                                                  have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q15.run (q23.run (q26.run i)))) q75 (Rep.reidx (Rep.reidx
                                                                                  (Rep.reidx q6 q15) q23) q26) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q15.run (q23.run (q26.run i)))) q76
                                                                                  (Rep.reidx (Rep.reidx (Rep.reidx q8 q15) q23) q26) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I J) _ p _ (fun i =>
                                                                                  q16 (q23.run (q26.run i))) q77 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q16 q17 q23) q26) :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  Fin ρ.1.2 → ρ.1.1.2) (Deck n J) _ x _ (fun i => q24 (q26.run i)) q78 (@Rep.reidx _ _ _ x q24 q25 q26) :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q79 (@Transfer.tr_std q26.stage ℕ 0) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _ q80 :);
                                                                                  have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q15.run (q23.run (q26.run i)))) q75 (Rep.reidx (Rep.reidx
                                                                                  (Rep.reidx q3 q15) q23) q26) :); have q83 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I)
                                                                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) I) (route p x 0)
                                                                                  (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q23.run (q26.run i)))⟩, q2 (q15.run (q23.run (q26.run i)))⟩) (fun i => follow (q16 (q23.run (q26.run i))) (q24
                                                                                  (q26.run i)) 0) q82 q81 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q27 q83 q28 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                  (@HEquiv.eval._proof_1 I I (route p x 0) i) _ q84 :); have q86 := (Transfer.tr_eq _ _ (HEquiv.eval (route p x 0) i) _ _ _ q85 q28 :); have q90 := (fun
                                                                                  (q87 : ShelfModel.Sample) => let q88 := (q15.run (q23.run (q26.run q87)) :); (@q0 (q2 q88) (q5 q88) (q7 q88) (q16 (q23.run (q26.run q87))) (q24 (q26.run q87))
                                                                                  (q27 q87) :) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q86 q90) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
                                                                                  (Rep.reidx q3 q15) q23) q92 :) :); (Transfer.discharge _ _ (Deck n J) _ _ q22 q94 :) :); (Transfer.discharge _ _ (Net I J) _ _ q14 q95 :) :);
                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q98 :) :);
                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q100 :)
                                                                                exact Transfer.doneClose _ _ q102); clear I J n p route_zero x i; intro I J n p x i); rfl

theorem route_write (x : Deck n J) (s : ℕˢ) (j : J) {t} (h : t ≤ s) :
    route p (write x s j) t = route p x t := by
  (suffices q0 : ∀ {x10 : ℕ}, ∀ (x11 : ℕ), (x10 ≤ x11) → ∀ {x13 : Type}, ∀ {x14 : Type}, ∀ {x15 : ℕ}, ∀ (x16 : x14 → x13 ≃ x13), ∀ (x17 : x14), ∀ (x18 : Fin x15 → x14), @Eq (x13 ≃ x13) (follow x16 (fun i =>
     if i.val = x11 then x17 else x18 i) x10) (follow x16 x18 x10) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q13 := GermKit.U.standard Type
      let q27 := Net I J
      let q39 := Deck n J
      let q64 := write x s j
      let q75 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q27 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty I) J) n) p
      have q87 := fun (q40 : ShelfModel.Stage) => have q85 := (fun (q41 : ShelfModel.Sample → Type) (q42 : Rep q40 J q41) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q41 (@Transfer.Prog.models_empty q40) q42 :);
        have q83 := (fun (q43 : ShelfModel.Sample → Type) (q44 : Rep q40 I q43) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ q43 (@Transfer.Prog.models_empty q40) q44 :); have q47 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ I _ q43 q46 q44 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HPerm I) _ (fun i => q43 i ≃ q43 i) q45 q48 :);
        have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q49 :); have q82 := (fun (q51 : Reidx q40) (q52 : (i : ShelfModel.Sample) → q41 (q51.run i) → q43 (q51.run i) ≃ q43 (q51.run i)) (q53 : Rep q51.stage p q52) =>
        have q80 := (fun (q54 : ShelfModel.Sample → ℕ) (q55 : Rep q51.stage n q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q54 (@Transfer.Prog.models_empty q51.stage) q55 :);
        have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q54 i)) (@Transfer.Prog.models_empty q51.stage) q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q41 (q51.run i)) q58 (Rep.reidx q42 q51) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q79 := (fun
        (q61 : Reidx q51.stage) (q62 : (i : ShelfModel.Sample) → Fin (q54 (q61.run i)) → q41 (q51.run (q61.run i))) (q63 : Rep q61.stage q64 q62) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q43 (q51.run
        (q61.run i))) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx q44 q51) q61) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q41 (q51.run (q61.run i))) q67 (Rep.reidx
        (Rep.reidx q42 q51) q61) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q54 (q61.run i)) q68 (Rep.reidx q55 q61) :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q27 _ p _ (fun i => q52 (q61.run i)) q69 (@Rep.reidx _ q27 _ p q52 q53 q61) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q39 _ q64 _ q62 q70 q63 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q43 (q51.run (q61.run i))) q67 (Rep.reidx (Rep.reidx q44 q51) q61) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q73 :);
        have q77 := (fun (q65 : ShelfModel.Sample → ℕ) (q66 : Rep q61.stage t q65) => have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q65 q71 q66 :); have q76 := (@Transfer.Prog.fits q61.stage
        ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q39 q75 q64) t) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q43 (q51.run (q61.run i))⟩, q41 (q51.run (q61.run i))⟩, q54
        (q61.run i)⟩, q52 (q61.run i)⟩, q62 i⟩, q65 i⟩) q72 q74 :); (Transfer.doneBase q61.stage _ q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61.stage Type ℕ) q77 :) :); (Transfer.discharge _ _ q39 _ _ q60 q79 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51.stage Type ℕ) q80 :) :); (Transfer.discharge _ _ q27 _ _ q50 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 (Type 1) Type) q83 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 (Type 1) Type) q85 :)
      have q151 := fun (q106 : ShelfModel.Stage) => have q149 := (fun (q107 : ShelfModel.Sample → Type) (q108 : Rep q106 J q107) => have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q107
        (@Transfer.Prog.models_empty q106) q108 :); have q147 := (fun (q109 : ShelfModel.Sample → Type) (q110 : Rep q106 I q109) => have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ q109
        (@Transfer.Prog.models_empty q106) q110 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ q109 q112 q110 :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q113 :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HPerm I) _ (fun i => q109 i ≃ q109 i) q111 q114 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q115 :); have q146 := (fun
        (q117 : Reidx q106) (q118 : (i : ShelfModel.Sample) → q107 (q117.run i) → q109 (q117.run i) ≃ q109 (q117.run i)) (q119 : Rep q117.stage p q118) => have q144 := (fun (q120 : ShelfModel.Sample → ℕ) (q121 : Rep q117.stage n q120) =>
        have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q120 (@Transfer.Prog.models_empty q117.stage) q121 :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q122 :);
        have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q120 i)) (@Transfer.Prog.models_empty q117.stage) q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q107
        (q117.run i)) q124 (Rep.reidx q108 q117) :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q125 :); have q143 := (fun (q127 : Reidx q117.stage) (q128 : (i : ShelfModel.Sample) → Fin (q120 (q127.run i)) → q107
        (q117.run (q127.run i))) (q129 : Rep q127.stage x q128) => have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q109 (q117.run (q127.run i))) (@Transfer.Prog.models_empty q127.stage) (Rep.reidx
        (Rep.reidx q110 q117) q127) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q107 (q117.run (q127.run i))) q132 (Rep.reidx (Rep.reidx q108 q117) q127) :); have q134 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q120 (q127.run i)) q133 (Rep.reidx q121 q127) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q27 _ p _ (fun i => q118 (q127.run i)) q134
        (@Rep.reidx _ q27 _ p q118 q119 q127) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q39 _ x _ q128 q135 q129 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q109
        (q117.run (q127.run i))) q132 (Rep.reidx (Rep.reidx q110 q117) q127) :); have q139 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q138 :); have q141 := (fun (q130 : ShelfModel.Sample → ℕ)
        (q131 : Rep q127.stage t q130) => have q137 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q130 q136 q131 :); have q140 := (@Transfer.Prog.fits q127.stage
        ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q39 q75 x) t) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q109 (q117.run (q127.run i))⟩, q107 (q117.run
        (q127.run i))⟩, q120 (q127.run i)⟩, q118 (q127.run i)⟩, q128 i⟩, q130 i⟩) q137 q139 :); (Transfer.doneBase q127.stage _ q140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q127.stage Type ℕ) q141 :) :);
        (Transfer.discharge _ _ q39 _ _ q126 q143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q117.stage Type ℕ) q144 :) :); (Transfer.discharge _ _ q27 _ _ q116 q146 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q106 (Type 1) Type) q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 (Type 1) Type) q149 :)
      have q174 := fun (q1 : ShelfModel.Stage) => have q172 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q170 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 s q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :);
        have q169 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q167 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage I q11) => have q19 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ I _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ q11 q19 q12 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ q20 :); have q165 := (fun (q14 : ShelfModel.Sample → Type) (q15 : Rep q9.stage J q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q14 (@Transfer.Prog.models_empty q9.stage) q15 :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HPerm I) _ (fun i => q11 i ≃ q11 i) q18 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q163 := (fun
        (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q9.stage n q16) => have q162 := (fun (q24 : Reidx q9.stage) (q25 : (i : ShelfModel.Sample) → q14 (q24.run i) → q11 (q24.run i) ≃ q11 (q24.run i)) (q26 : Rep q24.stage p q25) =>
        have q160 := (fun (q28 : Reidx q24.stage) (q29 : (i : ShelfModel.Sample) → q14 (q24.run (q28.run i))) (q30 : Rep q28.stage j q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q16 (q24.run
        (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q17 q24) q28) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _
        (HFin n) _ (fun i => Fin (q16 (q24.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q14 (q24.run (q28.run i))) q33 (Rep.reidx
        (Rep.reidx q15 q24) q28) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q159 := (fun (q36 : Reidx q28.stage) (q37 : (i : ShelfModel.Sample) → Fin (q16 (q24.run (q28.run (q36.run i)))) → q14
        (q24.run (q28.run (q36.run i)))) (q38 : Rep q36.stage x q37) => have q88 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q24) q28) q36 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q11 (q24.run (q28.run
        (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) q88 :); have q90 := (Rep.reidx (Rep.reidx (Rep.reidx q15 q24) q28) q36 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q14 (q24.run (q28.run
        (q36.run i)))) q89 q90 :); have q92 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q24) q28) q36 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q16 (q24.run (q28.run (q36.run i)))) q91 q92 :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q27 _ p _ (fun i => q25 (q28.run (q36.run i))) q93 (@Rep.reidx _ q27 _ p _ (@Rep.reidx _ q27 _ p q25 q26 q28) q36) :); have q95 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q5 q9) q24) q28) q36 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q16 (q24.run (q28.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) q92 :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q14 (q24.run (q28.run (q36.run i)))) q96 q90 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q4 (q9.run (q24.run
        (q28.run (q36.run i))))) q97 q95 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ (fun i => q29 (q36.run i)) q98 (Rep.reidx q30 q36) :); have q100 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.1.2 → ρ.1.1.2) q39 _ x _ q37 q99 q38 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@write._proof_1 J n x s j) _ q100 :); have q102 := (@Transfer.Prog.models_push q36.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q39 q75 q64 (fun i => ⟨⟨⟨⟨PUnit.unit, q11 (q24.run (q28.run (q36.run i)))⟩, q14 (q24.run (q28.run (q36.run i)))⟩, q16
        (q24.run (q28.run (q36.run i)))⟩, q25 (q28.run (q36.run i))⟩) (fun i i_1 => if i_1.val = q4 (q9.run (q24.run (q28.run (q36.run i)))) then q29 (q36.run i) else q37 i i_1) q94 q101 :); have q103 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q9) q24) q28) q36 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run (q24.run (q28.run (q36.run i))))) q102 q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q87) _ q104 :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q151) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ _ _ q39 q75 x _ q37 q94 q38) q103) :);
        have q153 := (Transfer.tr_eq _ _ (route p q64 t) (route p x t) _ _ q105 q152 :); have q157 := (fun (q154 : ShelfModel.Sample) => let q155 := (q24.run (q28.run (q36.run q154)) :); (@q0 _ _ (q10 q155) (q11 q155) (q14 q155) (q16 q155)
        (q25 (q28.run (q36.run q154))) (q29 (q36.run q154)) (q37 q154) :) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q153 q157) :) :); (Transfer.discharge _ _ q39 _ _ q35 q159 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q15 q24) q160 :) :); (Transfer.discharge _ _ q27 _ _ q23 q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage
        (Type 1) Type) q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q167 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q169 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q170 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q172 :)
      exact Transfer.doneClose _ _ q174); clear I J n p route_write x s j t h; intro t s h I J n p j x)
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [follow,follow,ih (by omega)]
    have : t ≠ s := by omega
    simp [this]

theorem route_step (x : Deck n J) (t : ℕˢ) (h : t < n) (j : J) (i : I) :
    route p (write x t j) (t+1) i = p j (route p x t i) := by
  rw [←route_write p x t j (le_refl t)]
  (suffices q0 : ∀ (t : ℕ) {n : ℕ}, t < n → ∀ {I J : Type} (p : J → I ≃ I) (j : J) (x : Fin n → J) (i : I), DFunLike.coe (follow p (fun i => if i.val = t then j else x i) (t + 1)) i = DFunLike.coe (p j) (DFunLike.coe (follow p (fun i =>
     if i.val = t then j else x i) t) i) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q13 := GermKit.U.standard Type
      let q36 := Deck n J
      let q41 := write x t j
      let q42 := t + 1
      let q43 := route p q41 q42
      have q89 := fun (q44 : ShelfModel.Stage) => have q87 := (fun (q45 : ShelfModel.Sample → Type) (q46 : Rep q44 J q45) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q45 (@Transfer.Prog.models_empty q44) q46 :);
        have q85 := (fun (q47 : ShelfModel.Sample → Type) (q48 : Rep q44 I q47) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ q47 (@Transfer.Prog.models_empty q44) q48 :); have q51 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ I _ q47 q50 q48 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HPerm I) _ (fun i => q47 i ≃ q47 i) q49 q52 :);
        have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q84 := (fun (q55 : Reidx q44) (q56 : (i : ShelfModel.Sample) → q45 (q55.run i) → q47 (q55.run i) ≃ q47 (q55.run i)) (q57 : Rep q55.stage p q56) =>
        have q82 := (fun (q58 : ShelfModel.Sample → ℕ) (q59 : Rep q55.stage n q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q58 (@Transfer.Prog.models_empty q55.stage) q59 :);
        have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q58 i)) (@Transfer.Prog.models_empty q55.stage) q61 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q45 (q55.run i)) q62 (Rep.reidx q46 q55) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :); have q81 := (fun
        (q65 : Reidx q55.stage) (q66 : (i : ShelfModel.Sample) → Fin (q58 (q65.run i)) → q45 (q55.run (q65.run i))) (q67 : Rep q65.stage q41 q66) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q47 (q55.run
        (q65.run i))) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx (Rep.reidx q48 q55) q65) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q45 (q55.run (q65.run i))) q70 (Rep.reidx
        (Rep.reidx q46 q55) q65) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q58 (q65.run i)) q71 (Rep.reidx q59 q65) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)
        (Net I J) _ p _ (fun i => q56 (q65.run i)) q72 (@Rep.reidx _ _ _ p q56 q57 q65) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q36 _ q41 _ q66 q73 q67 :); have q76 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ I _ (fun i => q47 (q55.run (q65.run i))) q70 (Rep.reidx (Rep.reidx q48 q55) q65) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q76 :); have q79 := (fun (q68 : ShelfModel.Sample → ℕ)
        (q69 : Rep q65.stage q42 q68) => have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q42 _ q68 q74 q69 :); have q78 := (@Transfer.Prog.fits q65.stage
        ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q36 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)
        (Net I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q13 Transfer.Prog.empty I) J) n) p) q41) q42) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q47 (q55.run (q65.run i))⟩, q45 (q55.run (q65.run i))⟩, q58 (q65.run i)⟩, q56 (q65.run i)⟩, q66 i⟩, q68 i⟩) q75 q77 :);
        (Transfer.doneBase q65.stage _ q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65.stage Type ℕ) q79 :) :); (Transfer.discharge _ _ q36 _ _ q64 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q55.stage Type ℕ) q82 :) :); (Transfer.discharge _ _ (Net I J) _ _ q54 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 (Type 1) Type) q85 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 (Type 1) Type) q87 :)
      let q111 := route p q41 t
      let q112 := HEquiv.eval q111 i
      have q166 := fun (q121 : ShelfModel.Stage) => have q164 := (fun (q122 : ShelfModel.Sample → Type) (q123 : Rep q121 J q122) => have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q122
        (@Transfer.Prog.models_empty q121) q123 :); have q162 := (fun (q124 : ShelfModel.Sample → Type) (q125 : Rep q121 I q124) => have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ q124
        (@Transfer.Prog.models_empty q121) q125 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ q124 q127 q125 :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q128 :);
        have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HPerm I) _ (fun i => q124 i ≃ q124 i) q126 q129 :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q130 :); have q161 := (fun
        (q132 : Reidx q121) (q133 : (i : ShelfModel.Sample) → q122 (q132.run i) → q124 (q132.run i) ≃ q124 (q132.run i)) (q134 : Rep q132.stage p q133) => have q159 := (fun (q135 : ShelfModel.Sample → ℕ) (q136 : Rep q132.stage n q135) =>
        have q137 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q135 (@Transfer.Prog.models_empty q132.stage) q136 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q137 :);
        have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q135 i)) (@Transfer.Prog.models_empty q132.stage) q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q122
        (q132.run i)) q139 (Rep.reidx q123 q132) :); have q141 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q140 :); have q158 := (fun (q142 : Reidx q132.stage) (q143 : (i : ShelfModel.Sample) → Fin (q135 (q142.run i)) → q122
        (q132.run (q142.run i))) (q144 : Rep q142.stage q41 q143) => have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q124 (q132.run (q142.run i))) (@Transfer.Prog.models_empty q142.stage) (Rep.reidx
        (Rep.reidx q125 q132) q142) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q122 (q132.run (q142.run i))) q147 (Rep.reidx (Rep.reidx q123 q132) q142) :); have q149 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q135 (q142.run i)) q148 (Rep.reidx q136 q142) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I J) _ p _ (fun i => q133 (q142.run i)) q149
        (@Rep.reidx _ _ _ p q133 q134 q142) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q36 _ q41 _ q143 q150 q144 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q124
        (q132.run (q142.run i))) q147 (Rep.reidx (Rep.reidx q125 q132) q142) :); have q154 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q153 :); have q156 := (fun (q145 : ShelfModel.Sample → ℕ)
        (q146 : Rep q142.stage t q145) => have q152 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q145 q151 q146 :); have q155 := (@Transfer.Prog.fits q142.stage
        ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q36 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)
        (Net I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q13 Transfer.Prog.empty I) J) n) p) q41) t) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q124 (q132.run (q142.run i))⟩, q122 (q132.run (q142.run i))⟩, q135 (q142.run i)⟩, q133 (q142.run i)⟩, q143 i⟩, q145 i⟩) q152 q154 :);
        (Transfer.doneBase q142.stage _ q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q142.stage Type ℕ) q156 :) :); (Transfer.discharge _ _ q36 _ _ q141 q158 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q132.stage Type ℕ) q159 :) :); (Transfer.discharge _ _ (Net I J) _ _ q131 q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q121 (Type 1) Type) q162 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q121 (Type 1) Type) q164 :)
      have q193 := fun (q1 : ShelfModel.Stage) => have q191 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q189 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
        have q188 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q186 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage I q11) => have q17 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ I _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ q11 q17 q12 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ q18 :); have q184 := (fun (q14 : ShelfModel.Sample → Type) (q15 : Rep q9.stage J q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q14 (@Transfer.Prog.models_empty q9.stage) q15 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HPerm I) _ (fun i => q11 i ≃ q11 i) q16 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q183 := (fun (q22 : Reidx q9.stage)
        (q23 : (i : ShelfModel.Sample) → q14 (q22.run i) → q11 (q22.run i) ≃ q11 (q22.run i)) (q24 : Rep q22.stage p q23) => have q181 := (fun (q25 : Reidx q22.stage) (q26 : (i : ShelfModel.Sample) → q14 (q22.run (q25.run i)))
        (q27 : Rep q25.stage j q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q22.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q5 q9) q22) q25) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q4 (q9.run (q22.run (q25.run i)))))
        (@Transfer.Prog.models_empty q25.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q14 (q22.run (q25.run i))) q30 (Rep.reidx (Rep.reidx q15 q22) q25) :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q180 := (fun (q33 : Reidx q25.stage) (q34 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q22.run (q25.run (q33.run i))))) → q14 (q22.run (q25.run
        (q33.run i)))) (q35 : Rep q33.stage x q34) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q22) q25) q33 :); have q90 := (Rep.reidx (Rep.reidx (Rep.reidx q15 q22) q25) q33 :); have q93 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q5 q9) q22) q25) q33 :); have q96 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q22) q25) q33 :); have q179 := (fun (q38 : Reidx q33.stage) (q39 : (i : ShelfModel.Sample) → q11 (q22.run (q25.run (q33.run
        (q38.run i))))) (q40 : Rep q38.stage i q39) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q11 (q22.run (q25.run (q33.run (q38.run i))))) (@Transfer.Prog.models_empty q38.stage)
        (Rep.reidx q37 q38) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q14 (q22.run (q25.run (q33.run (q38.run i))))) q91 (Rep.reidx q90 q38) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q4 (q9.run (q22.run (q25.run (q33.run (q38.run i)))))) q92 (Rep.reidx q93 q38) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I J) _ p _ (fun i => q23 (q25.run
        (q33.run (q38.run i)))) q94 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q23 q24 q25) q33) q38) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q22.run (q25.run
        (q33.run (q38.run i)))))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q93 q38) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q14 (q22.run (q25.run (q33.run (q38.run i))))) q97
        (Rep.reidx q90 q38) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run (q22.run (q25.run (q33.run (q38.run i)))))) q98 (Rep.reidx q96 q38) :); have q100 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) J _ j _ (fun i => q26 (q33.run (q38.run i))) q99 (Rep.reidx (Rep.reidx q27 q33) q38) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q36 _ x _ (fun i => q34 (q38.run i)) q100
        (@Rep.reidx _ q36 _ x q34 q35 q38) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@write._proof_1 J n x t j) _ q101 :); have q103 := (@Transfer.Prog.models_push q38.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q36 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)
        (Net I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q13 Transfer.Prog.empty I) J) n) p) q41 (fun i => ⟨⟨⟨⟨PUnit.unit, q11 (q22.run (q25.run (q33.run (q38.run i))))⟩, q14 (q22.run (q25.run (q33.run (q38.run i))))⟩, q4 (q9.run (q22.run (q25.run (q33.run (q38.run i)))))⟩, q23
        (q25.run (q33.run (q38.run i)))⟩) (fun i i_1 => if i_1.val = q2 (q9.run (q22.run (q25.run (q33.run (q38.run i))))) then q26 (q33.run (q38.run i)) else q34 (q38.run i) i_1) q95 q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat t 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ t _ _ (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q96 q38)) (@Transfer.tr_std _ ℕ _)) :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q42 _ (fun i => q2 (q9.run (q22.run (q25.run (q33.run (q38.run i))))) + 1) q103 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q89) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q11 (q22.run (q25.run (q33.run (q38.run i))))) q91 (Rep.reidx q37 q38) :);
        have q108 := (@Transfer.Prog.models_push q38.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q13 Transfer.Prog.empty I) I) q43 (fun i => ⟨⟨PUnit.unit, q11 (q22.run (q25.run (q33.run (q38.run i))))⟩, q11 (q22.run (q25.run (q33.run (q38.run i))))⟩) (fun i => follow (q23 (q25.run (q33.run (q38.run i)))) (fun i_1 =>
        if i_1.val = q2 (q9.run (q22.run (q25.run (q33.run (q38.run i))))) then q26 (q33.run (q38.run i)) else q34 (q38.run i) i_1) (q2 (q9.run (q22.run (q25.run (q33.run (q38.run i))))) + 1)) q107 q106 :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q39 q108 q40 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 I I q43 i) _ q109 :); have q113 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ J _ (fun i => q14 (q22.run (q25.run (q33.run (q38.run i))))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q90 q38) :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q107 :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HPerm I) _ (fun i => q11 (q22.run (q25.run (q33.run (q38.run i)))) ≃ q11 (q22.run (q25.run (q33.run (q38.run i))))) q113 q114 :); have q116 := (Rep.reidx
        (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q23 q24 q25) q33) q38 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J (HPerm I)) _ p _ (fun i => q23 (q25.run (q33.run (q38.run i)))) q115 q116 :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ (fun i => q26 (q33.run (q38.run i))) q117 (Rep.reidx (Rep.reidx q27 q33) q38) :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J
        (HPerm I) p j) _ q118 :); have q120 := (@Transfer.Prog.models_push q38.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty I) I) (ieval p j) (fun i => ⟨⟨PUnit.unit, q11 (q22.run (q25.run (q33.run (q38.run i))))⟩, q11 (q22.run (q25.run (q33.run (q38.run i))))⟩) (fun i => q23 (q25.run
        (q33.run (q38.run i))) (q26 (q33.run (q38.run i)))) q107 q119 :); have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q166) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q103 (Rep.reidx q96 q38)) :);
        have q168 := (@Transfer.Prog.models_push q38.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q13 Transfer.Prog.empty I) I) q111 (fun i => ⟨⟨PUnit.unit, q11 (q22.run (q25.run (q33.run (q38.run i))))⟩, q11 (q22.run (q25.run (q33.run (q38.run i))))⟩) (fun i => follow (q23 (q25.run (q33.run (q38.run i)))) (fun i_1 =>
        if i_1.val = q2 (q9.run (q22.run (q25.run (q33.run (q38.run i))))) then q26 (q33.run (q38.run i)) else q34 (q38.run i) i_1) (q2 (q9.run (q22.run (q25.run (q33.run (q38.run i))))))) q107 q167 :);
        have q169 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q39 q168 q40 :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 I I q111 i) _ q169 :); have q171 := (@Transfer.Prog.models_push q38.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty I) I) (ieval p j)) q112 (fun i => ⟨⟨⟨PUnit.unit, q11 (q22.run (q25.run (q33.run (q38.run i))))⟩, q11 (q22.run (q25.run (q33.run (q38.run i))))⟩, q23
        (q25.run (q33.run (q38.run i))) (q26 (q33.run (q38.run i)))⟩) (fun i => DFunLike.coe (follow (q23 (q25.run (q33.run (q38.run i)))) (fun i_1 => if i_1.val = q2 (q9.run (q22.run (q25.run (q33.run (q38.run i))))) then q26 (q33.run
        (q38.run i)) else q34 (q38.run i) i_1) (q2 (q9.run (q22.run (q25.run (q33.run (q38.run i))))))) (q39 i)) q120 q170 :); have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 I I (ieval p j) q112) _ q171 :);
        have q173 := (Transfer.tr_eq _ _ (HEquiv.eval q43 i) (HEquiv.eval (ieval p j) q112) _ _ q110 q172 :); have q177 := (fun (q174 : ShelfModel.Sample) => let q175 := (q22.run (q25.run (q33.run (q38.run q174))) :); (@q0 _ _ (q10 q175)
        (q11 q175) (q14 q175) (q23 (q25.run (q33.run (q38.run q174)))) (q26 (q33.run (q38.run q174))) (q34 (q38.run q174)) (q39 q174) :) :); (Transfer.doneBase q38.stage _ (Transfer.finish _ _ q173 q177) :) :);
        (Transfer.discharge _ _ _ _ _ q37 q179 :) :); (Transfer.discharge _ _ q36 _ _ q32 q180 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q15 q22) q181 :) :); (Transfer.discharge _ _ (Net I J) _ _ q21 q183 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q184 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q186 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q188 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q189 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q191 :)
      exact Transfer.doneClose _ _ q193); clear I J n p route_step x t h j i; intro t n h I J p j x i); simp [follow,h]

def stepK {I J : Type} (p : J → Equiv.Perm I) (j : J × Bool) : Equiv.Perm I :=
  if j.2 then p j.1 else .refl _

def stay : Net I (Hop J) := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → (delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2))) (fun ρ => (delta% (delta% ρ.1).2) × Bool → Equiv.Perm
  (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => stepK (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% ρ.2) → (delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2)) (Net I J) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) p) (Net I (Hop J)) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q23 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4
                                   (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                   ρ.1.2 ≃ ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HPerm I) _ (fun i => q4 i ≃ q4 i) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                   ρ.1.2 → ρ.2) _ _ q10 :); have q22 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) → q4 (q12.run i) ≃ q4 (q12.run i)) (q14 : Rep q12.stage p q13) =>
                                   have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q5 q12) :);
                                   have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q12.run i)) q15 (Rep.reidx q3 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                   ρ.2 → ρ.1.2 ≃ ρ.1.2) (Net I J) _ p _ q13 q16 q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Hop J) _ (fun i => q2 (q12.run i) × Bool)
                                   (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _
                                   (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12)) (@Transfer.tr_std _ Type Bool))) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HPerm I) _ (fun i =>
                                   q4 (q12.run i) ≃ q4 (q12.run i)) q18 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ I _ _ q15 (Rep.reidx q5 q12))) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                   ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q12.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.2 × Bool → Equiv.Perm ρ.1.1.2) (fun ρ => stepK ρ.2)
                                   (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ρ.1.2 ≃ ρ.1.2) (Net I J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) p) (Net I (Hop J)) (fun i => ⟨⟨⟨PUnit.unit, q4 (q12.run i)⟩, q2 (q12.run i)⟩, q13 i⟩) q17 q20 :);
                                   (Transfer.doneBase q12.stage _ q21 :) :); (Transfer.discharge _ _ (Net I J) _ _ q11 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q23 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q25 :)
                                 exact Transfer.doneClose _ _ q27))

@[simp] theorem stay_false (j : J) (i : I) : stay p (ipair j (std false)) i = i := by
  (suffices q0 : ∀ {x6 : Type}, ∀ {x7 : Type}, ∀ (x8 : x7 → x6 ≃ x6), ∀ (x9 : x7), ∀ (x10 : x6), @Eq x6 (@DFunLike.coe (x6 ≃ x6) x6 (fun x => x6) _ (stepK x8 (x9, false)) x10) x10 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q22 := ieval (stay p) (ipair j (std false))
      have q23 := @ieval._proof_1 (Hop J) (HPerm I) (stay p) (ipair j (std false))
      have q58 := fun (q32 : ShelfModel.Stage) => have q56 := (fun (q33 : ShelfModel.Sample → Type) (q34 : Rep q32 J q33) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q33 (@Transfer.Prog.models_empty q32) q34 :);
        have q54 := (fun (q35 : ShelfModel.Sample → Type) (q36 : Rep q32 I q35) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q35 (@Transfer.Prog.models_empty q32) q36 :); have q39 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ I _ q35 q38 q36 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q35 i ≃ q35 i) q37 q40 :);
        have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q53 := (fun (q43 : Reidx q32) (q44 : (i : ShelfModel.Sample) → q33 (q43.run i) → q35 (q43.run i) ≃ q35 (q43.run i)) (q45 : Rep q43.stage p q44) =>
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q35 (q43.run i)) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx q36 q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i =>
        q33 (q43.run i)) q46 (Rep.reidx q34 q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.1.2 ≃ ρ.1.2) (Net I J) _ p _ q44 q47 q45 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop J) _ (fun i =>
        q33 (q43.run i) × Bool) (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _
        (@Transfer.Prog.models_empty q43.stage) (Rep.reidx q34 q43)) (@Transfer.tr_std _ Type Bool))) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q35 (q43.run i) ≃ q35 (q43.run i)) q49
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ q46 (Rep.reidx q36 q43))) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :);
        have q52 := (@Transfer.Prog.fits q43.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.2 × Bool → Equiv.Perm ρ.1.1.2) (fun ρ => stepK ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ρ.1.2 ≃ ρ.1.2) (Net I J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J) p) (Net I
        (Hop J)) (fun i => ⟨⟨⟨PUnit.unit, q35 (q43.run i)⟩, q33 (q43.run i)⟩, q44 i⟩) q48 q51 :); (Transfer.doneBase q43.stage _ q52 :) :); (Transfer.discharge _ _ (Net I J) _ _ q42 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q32 (Type 1) Type) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 1) Type) q56 :)
      let q60 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Hop J)) (HPerm I)
      have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 q8 q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q77 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q2 i ≃ q2 i) q7 q10 :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q76 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q5 (q13.run i) → q2 (q13.run i) ≃ q2 (q13.run i)) (q15 : Rep q13.stage p q14) =>
        have q74 := (fun (q16 : Reidx q13.stage) (q17 : (i : ShelfModel.Sample) → q5 (q13.run (q16.run i))) (q18 : Rep q16.stage j q17) => have q72 := (fun (q19 : Reidx q16.stage) (q20 : (i : ShelfModel.Sample) → q2 (q13.run (q16.run
        (q19.run i)))) (q21 : Rep q19.stage i q20) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q13.run (q16.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q13) q16) q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q24 (@Transfer.tr_std q19.stage Type Bool) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop J) _ (fun i => q5 (q13.run (q16.run (q19.run i))) × Bool) (@Transfer.Prog.models_empty q19.stage) q26 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q13.run (q16.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q16) q19) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q13.run (q16.run (q19.run i)))) q28 (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q16) q19) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q2 (q13.run (q16.run (q19.run i))) ≃ q2 (q13.run (q16.run (q19.run i)))) q27 q30 :);
        have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ _ _ q4 _ J _ _ q28 (Rep.reidx (Rep.reidx (Rep.reidx q6 q13) q16) q19))
        (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q14 q15 q16) q19)) :); have q61 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Hop J) (HPerm I)) q60 (stay p) (fun i =>
        ⟨⟨PUnit.unit, q5 (q13.run (q16.run (q19.run i))) × Bool⟩, q2 (q13.run (q16.run (q19.run i))) ≃ q2 (q13.run (q16.run (q19.run i)))⟩) (fun i => stepK (q14 (q16.run (q19.run i)))) q31 q59 :);
        have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 J Bit j (std false)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ J _ j _ _ q25 (@Rep.reidx _ J _ j q17 q18 q19))
        (@Transfer.tr_std _ Bool _)) :); have q63 := (@Transfer.Prog.models_push q19.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (Hop J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr (Hop J) (HPerm I)) q60 (stay p)) (ipair j (std false)) (fun i => ⟨⟨⟨PUnit.unit, q5 (q13.run (q16.run (q19.run i))) × Bool⟩, q2 (q13.run (q16.run (q19.run i))) ≃ q2 (q13.run (q16.run (q19.run i)))⟩, stepK
        (q14 (q16.run (q19.run i)))⟩) (fun i => (q17 (q19.run i), false)) q61 q62 :); have q64 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) I) q22 (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q16.run (q19.run i)))⟩, q2 (q13.run (q16.run (q19.run i)))⟩) (fun i =>
        stepK (q14 (q16.run (q19.run i))) (q17 (q19.run i), false)) q29 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q63) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q20 q64 q21 :);
        have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 I I q22 i) _ q65 :); have q67 := (Transfer.tr_eq _ _ (HEquiv.eval q22 i) _ _ _ q66 q21 :); have q70 := (fun (q68 : ShelfModel.Sample) => @q0 (q2 (q13.run (q16.run
        (q19.run q68)))) (q5 (q13.run (q16.run (q19.run q68)))) (q14 (q16.run (q19.run q68))) (q17 (q19.run q68)) (q20 q68) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q67 q70) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q13) q16) q72 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q13) q74 :) :); (Transfer.discharge _ _ (Net I J) _ _ q12 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q77 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q79 :)
      exact Transfer.doneClose _ _ q81); clear I J p stay_false j i; intro I J p j i); rfl

@[simp] theorem stay_true (j : J) : stay p (ipair j (std true)) = p j := by
  (suffices q0 : ∀ {x5 : Type}, ∀ {x6 : Type}, ∀ (x7 : x6 → x5 ≃ x5), ∀ (x8 : x6), @Eq (x5 ≃ x5) (stepK x7 (x8, true)) (x7 x8) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q19 := @ieval._proof_1 (Hop J) (HPerm I) (stay p) (ipair j (std true))
      have q54 := fun (q28 : ShelfModel.Stage) => have q52 := (fun (q29 : ShelfModel.Sample → Type) (q30 : Rep q28 J q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q29 (@Transfer.Prog.models_empty q28) q30 :);
        have q50 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q28 I q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q31 (@Transfer.Prog.models_empty q28) q32 :); have q35 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ I _ q31 q34 q32 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q31 i ≃ q31 i) q33 q36 :);
        have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q49 := (fun (q39 : Reidx q28) (q40 : (i : ShelfModel.Sample) → q29 (q39.run i) → q31 (q39.run i) ≃ q31 (q39.run i)) (q41 : Rep q39.stage p q40) =>
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q31 (q39.run i)) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q32 q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i =>
        q29 (q39.run i)) q42 (Rep.reidx q30 q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.1.2 ≃ ρ.1.2) (Net I J) _ p _ q40 q43 q41 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop J) _ (fun i =>
        q29 (q39.run i) × Bool) (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _
        (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q30 q39)) (@Transfer.tr_std _ Type Bool))) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q31 (q39.run i) ≃ q31 (q39.run i)) q45
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ q42 (Rep.reidx q32 q39))) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :);
        have q48 := (@Transfer.Prog.fits q39.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.2 × Bool → Equiv.Perm ρ.1.1.2) (fun ρ => stepK ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ρ.1.2 ≃ ρ.1.2) (Net I J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J) p) (Net I
        (Hop J)) (fun i => ⟨⟨⟨PUnit.unit, q31 (q39.run i)⟩, q29 (q39.run i)⟩, q40 i⟩) q44 q47 :); (Transfer.doneBase q39.stage _ q48 :) :); (Transfer.discharge _ _ (Net I J) _ _ q38 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q28 (Type 1) Type) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 1) Type) q52 :)
      let q56 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Hop J)) (HPerm I)
      have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 q8 q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q74 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q2 i ≃ q2 i) q7 q10 :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q73 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q5 (q13.run i) → q2 (q13.run i) ≃ q2 (q13.run i)) (q15 : Rep q13.stage p q14) =>
        have q71 := (fun (q16 : Reidx q13.stage) (q17 : (i : ShelfModel.Sample) → q5 (q13.run (q16.run i))) (q18 : Rep q16.stage j q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q13.run (q16.run i)))
        (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q6 q13) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q20 (@Transfer.tr_std q16.stage Type Bool) :);
        have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop J) _ (fun i => q5 (q13.run (q16.run i)) × Bool)
        (@Transfer.Prog.models_empty q16.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q13.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q13) q16) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q13.run (q16.run i))) q24 (Rep.reidx (Rep.reidx q3 q13) q16) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q25 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q2 (q13.run (q16.run i)) ≃ q2 (q13.run (q16.run i))) q23 q26 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _
        (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ _ _ q4 _ J _ _ q24 (Rep.reidx (Rep.reidx q6 q13) q16)) (@Rep.reidx _ _ _ p q14 q15 q16)) :); have q57 := (@Transfer.Prog.models_push q16.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Hop J) (HPerm I)) q56 (stay p) (fun i => ⟨⟨PUnit.unit, q5 (q13.run (q16.run i)) × Bool⟩, q2 (q13.run (q16.run i)) ≃ q2 (q13.run (q16.run i))⟩) (fun i => stepK (q14
        (q16.run i))) q27 q55 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ q17 q21 q18 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Bit _ (std true) _ (fun i => true) q58
        (@Transfer.tr_std q16.stage Bool true) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 J Bit j (std true)) _ q59 :); have q61 := (@Transfer.Prog.models_push q16.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (Hop J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Hop J) (HPerm I)) q56 (stay p)) (ipair j (std true))
        (fun i => ⟨⟨⟨PUnit.unit, q5 (q13.run (q16.run i)) × Bool⟩, q2 (q13.run (q16.run i)) ≃ q2 (q13.run (q16.run i))⟩, stepK (q14 (q16.run i))⟩) (fun i => (q17 i, true)) q57 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (HPerm I) _ (fun i => q2 (q13.run (q16.run i)) ≃ q2 (q13.run (q16.run i))) q20 q26 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J (HPerm I)) _ p _ (fun i => q14 (q16.run i)) q62
        (Rep.reidx q15 q16) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ q17 q63 q18 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (HPerm I) p j) _ q64 :); have q66 := (Transfer.tr_eq _ _
        (ieval (stay p) (ipair j (std true))) (ieval p j) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q61) q65 :); have q69 := (fun (q67 : ShelfModel.Sample) => @q0 (q2 (q13.run (q16.run q67))) (q5 (q13.run (q16.run q67))) (q14
        (q16.run q67)) (q17 q67) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q66 q69) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q13) q71 :) :); (Transfer.discharge _ _ (Net I J) _ _ q12 q73 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q76 :)
      exact Transfer.doneClose _ _ q78); clear I J p stay_true j; intro I J p j); rfl

end Path

open _root_.OAI.NumberTheory.EllipticRank.SAM.Path

/-- Lazy walk. -/
def walk (p : Net I J) (x : Trail n J) (t : ℕˢ) : HPerm I :=
  route (stay p) x t

@[simp] theorem walk_zero (p : Net I J) (x : Trail n J) (i : I) :
    walk p x 0 i = i := route_zero _ _ _

theorem walk_step [Testable J] [Nonempty J] [Testable (Trail n J)]
    (p : Net I J) (i : I) (f : I → G.R) {t : ℕˢ} (h : t < n) (lf : Legal f) :
    ravg (fun x : Trail n J => f (walk p x (t+1) i)) =
      ravg fun x : Trail n J => ravg fun j =>
        (f (walk p x t i) + f (p j (walk p x t i))) / 2 := by
  rw [Deck.refresh (lf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (lf J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2)
    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_1) (Transfer.Prog.plot_read
    ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2))
    (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ)
    (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Hop J)) n) (stay p)) J_1) ‹Plot x›)
    (legal_auto (t + 1) J_1)))) (legal_auto i J_1)))) t _]
  unfold walk
  congr; funext x; rw [ravg_pair (hf := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (lf J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ =>
    ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_1) (Transfer.Prog.plot_read
    ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2))
    (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ)
    (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Hop J)) n) (stay p)) J_1)
    (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if ↑i = ρ.1.1.2 then ρ.1.2 else ρ.2 i) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n)
    (Hop J)) t) J_1) ‹Plot x_1›) (legal_auto x J_1)))) (legal_auto (t + 1) J_1)))) (legal_auto i J_1)))) _]
  congr; funext j; rw [ravg_bit (h := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (lf J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ =>
    ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_1) (Transfer.Prog.plot_read
    ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2))
    (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ)
    (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Hop J)) n) (stay p)) J_1)
    (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if ↑i = ρ.1.1.2 then ρ.1.2 else ρ.2 i) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (Hop J)) t) J_1)
    (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ =>
    ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty J) Bit) j) J_1) ‹Plot x_1›))) (legal_auto x J_1)))) (legal_auto (t + 1) J_1)))) (legal_auto i J_1)))) _,route_step _ _ _ h,route_step _ _ _ h]
  simp

variable [Testable J] [Nonempty J] [Testable I] [Nonempty I]
variable {D : NSA.Obj.{0}} [Testable D] [Nonempty D]

/-- Distributional gossip evolution (law of starting and one-time
current fields tested by legal costs). -/
structure Wind (p : Net I J) (Y : ℕˢ → D → I → V.Flag) (n : ℕˢ) : Prop where
  lic : Legal Y
  law (t : ℕˢ) (tn : t < n) (q : (I → V.Flag) → (I → V.Flag) → G.R)
      (lq : Legal q) :
    ravg (fun d => q (Y 0 d) (Y (t+1) d)) =
      ravg fun d => ravg fun j => q (Y 0 d) (gossip (p j) (Y t d))

namespace Wind
variable {p : Net I J} {Y : ℕˢ → D → I → V.Flag} (w : Wind p Y n)
include w

set_option maxHeartbeats 4000000 in
theorem drop {t : ℕˢ} (tn : t < n) :
    ravg (fun d => variance (Y (t+1) d)) ≤
      ravg (fun d => variance (Y t d)) - ravg (fun d => edge p (Y t d)) / 2 := by
  have ly : Legal Y := w.lic
  rw [w.law t tn (fun _ f => variance f) (by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_variance J_1) (legal_auto V J_1)) (legal_auto I J_1)) (plot_proof
                                               fun i => ‹Testable I›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) ‹Plot x›)]
  (suffices q0 : ∀ (i : NSA.Obj.El D), (ravg fun j => variance (gossip (ieval p j) (Y t i))) ≤ variance (Y t i) - edge p (Y t i) / 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5 qi6
      let q4 : (Space.{1}) := internalSpace Dyn
      let q32 := Space.witness q4
      have q34 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El D) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (plot_proof (fun
        (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q31 := (fun (q13 : Probe) (q14 : NSA.Obj.El
        (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El J) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :); have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) I q13 :); have q19 := (Plot.app (Plot.app (@legal_variance G kx C q13) q17) q18 :); have q21 := (plot_proof (fun (q20 : NSA.Obj.El q13.obj) => qi3) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ q19 (fun
        (q20 : NSA.Obj.El q13.obj) => qi3) q21 :); have q24 := (plot_proof (fun (q23 : NSA.Obj.El q13.obj) => qi4) :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ q22 (fun (q23 : NSA.Obj.El q13.obj) => qi4) q24 :); have q26 := (Plot.app
        (Plot.app (@legal_gossip G kx C q13) q17) q18 :); have q27 := (Plot.app (@legal_ieval_const J (HPerm I) p q13) q16 :); have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q13 :); have q29 := (Plot.app
        (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q30 := (Plot.app (Plot.app (ly q13) q28) (Plot.app (Plot.asLegal q3 q13) q29) :); (Plot.app q25 (Plot.app (Plot.app q26 q27) q30) :) :); have q33 := (@plot_fun q1
        (fun i => NSA.Obj.El J) (fun i x => Scale.R G) q4 q32 (fun i => instLawElInternalSpaceDyn J) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => variance (gossip (ieval p j) (Y t (q2 i)))) q31 :); (Plot.app q12 q33 :)
      have q35 := @instHFiniteOfTestable _ qi1
      have q36 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) q4 q32 (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => variance (gossip (ieval p j) (Y t i))) q34
      have q37 := @instHFiniteOfTestable _ qi5
      let q38 := HDist.measure (HDist.unif D)
      have q39 := @HMeasure.slim_of_testable _ q38 qi5
      have q40 := @instModMassMeasure D G (HDist.unif D)
      have q41 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q38) (fun i => ravg fun j => variance (gossip (ieval p j) (Y t i))) q36
      have q56 := fun (q42 : Probe) (q43 : NSA.Obj.El q42.obj → NSA.Obj.El D) (q44 : Plot q43) => have q45 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q42 :); have q46 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) I q42 :); have q47 := (Plot.app (Plot.app (@legal_variance G kx C q42) q45) q46 :); have q49 := (plot_proof (fun (q48 : NSA.Obj.El q42.obj) => qi3) :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ q47 (fun
        (q48 : NSA.Obj.El q42.obj) => qi3) q49 :); have q52 := (plot_proof (fun (q51 : NSA.Obj.El q42.obj) => qi4) :); have q53 := (@Plot.app _ _ _ _ _ _ _ _ q50 (fun (q51 : NSA.Obj.El q42.obj) => qi4) q52 :); have q54 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (fixed ℕ)) t q42 :); (Plot.app q53 (Plot.app (Plot.app (ly q42) q54) q44) :)
      have q57 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) q4 q32 (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance (Y t i)) q56
      have q58 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q38) (fun i => variance (Y t i)) q57
      have q81 := fun (q59 : Probe) (q60 : NSA.Obj.El q59.obj → NSA.Obj.El D) (q61 : Plot q60) => have q62 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q59 :); have q63 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) I q59 :); have q64 := (Plot.app (Plot.app (@legal_edge G kx C q59) q62) q63 :); have q65 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q59 :); have q67 := (plot_proof (fun
        (q66 : NSA.Obj.El q59.obj) => qi3) :); have q68 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q64 q65) (fun (q66 : NSA.Obj.El q59.obj) => qi3) q67 :); have q70 := (plot_proof (fun (q69 : NSA.Obj.El q59.obj) => qi1) :);
        have q71 := (@Plot.app _ _ _ _ _ _ _ _ q68 (fun (q69 : NSA.Obj.El q59.obj) => qi1) q70 :); have q73 := (plot_proof (fun (q72 : NSA.Obj.El q59.obj) => qi4) :); have q74 := (@Plot.app _ _ _ _ _ _ _ _ q71 (fun
        (q72 : NSA.Obj.El q59.obj) => qi4) q73 :); have q76 := (plot_proof (fun (q75 : NSA.Obj.El q59.obj) => qi2) :); have q77 := (@Plot.app _ _ _ _ _ _ _ _ q74 (fun (q75 : NSA.Obj.El q59.obj) => qi2) q76 :); have q78 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (Net I J)) p q59 :); have q79 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q59 :); (Plot.app (Plot.app q77 q78) (Plot.app (Plot.app (ly q59) q79) q61) :)
      have q82 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) q4 q32 (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => edge p (Y t i)) q81
      have q83 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q38) (fun i => edge p (Y t i)) q82
      have q84 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q85 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q39 q40 _ (@instSupportSupp D q38)
      have q86 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q41 (Sums.sub _ q58 (Sums.div _ 2 q83)) True.intro q0)); intro d; unfold edge
  (suffices q0 : ∀ (i : NSA.Obj.El J), variance (gossip (ieval p i) (Y t d)) ≤ variance (Y t d) - (ravg fun i_1 => Flag.d (Y t d i_1) (Y t d (HEquiv.eval (ieval p i) i_1)) ^ 2) / 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 _ _
      have q15 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El J) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) I q1 :); have q6 := (Plot.app (Plot.app (@legal_variance G kx C q1) q4) q5 :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ q6 (fun (q7 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q7 : NSA.Obj.El q1.obj) =>
        qi3)) :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ q8 (fun (q9 : NSA.Obj.El q1.obj) => qi4) (plot_proof (fun (q9 : NSA.Obj.El q1.obj) => qi4)) :); have q11 := (Plot.app (Plot.app (@legal_gossip G kx C q1) q4) q5 :);
        have q12 := (Plot.app (@legal_ieval_const J (HPerm I) p q1) q3 :); have q13 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q1 :); have q14 := (Plot.app (Plot.app (ly q1) q13) (@legal_auto _ _ _
        (NSA.instAllLegalEl D) d q1) :); (Plot.app q10 (Plot.app (Plot.app q11 q12) q14) :)
      let q16 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q17 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) q16 (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance (gossip (ieval p i) (Y t d))) q15
      have q18 := @instHFiniteOfTestable _ qi1
      let q19 := HDist.measure (HDist.unif J)
      have q20 := @HMeasure.slim_of_testable _ q19 qi1
      have q21 := @instModMassMeasure J G (HDist.unif J)
      have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q19) (fun i => variance (gossip (ieval p i) (Y t d))) q17
      have q23 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q20) (variance (Y t d)) rfl
      have q48 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      have q58 := fun (q24 : Probe) (q25 : NSA.Obj.El q24.obj → NSA.Obj.El J) (q26 : Plot q25) => have q27 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q24 :); have q29 := (plot_proof (fun
        (q28 : NSA.Obj.El q24.obj) => qi3) :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q24) q27) (fun (q28 : NSA.Obj.El q24.obj) => qi3) q29 :); have q32 := (fun (q31 : NSA.Obj.El q24.obj) =>
        @instHFiniteOfTestable _ qi3 :); have q33 := (@Plot.app _ _ _ _ _ _ _ _ q30 q32 (plot_proof q32) :); have q35 := (plot_proof (fun (q34 : NSA.Obj.El q24.obj) => qi4) :); have q36 := (@Plot.app _ _ _ _ _ _ _ _ q33 (fun
        (q34 : NSA.Obj.El q24.obj) => qi4) q35 :); have q56 := (fun (q37 : Probe) (q38 : NSA.Obj.El (Arr q37.obj q24.obj)) (q39 : NSA.Obj.El q37.obj → NSA.Obj.El I) (q40 : Plot q39) => have q41 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) V q37 :); have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q37 :); have q43 := (Plot.app (Plot.app (ly q37) q42) (@legal_auto _ _ _ (NSA.instAllLegalEl D) d q37) :); have q44 := (Plot.app
        (Plot.app (@Flag.legal_d G kx C q37) q41) (Plot.app q43 q40) :); have q47 := (fun (q45 : NSA.Obj.El q37.obj) => @HEquiv.eval._proof_1 I I (ieval p (q25 (ieval q38 q45))) (q39 q45) :); have q49 := (@legal_auto _ _ _ q48
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) q37 :); have q50 := (Plot.app
        (@legal_ieval_const q37.obj q24.obj q38 q37) (plot_id q37) :); have q51 := (Plot.app (@legal_ieval_const J (HPerm I) p q37) (Plot.app (Plot.asLegal q26 q37) q50) :); have q52 := (Transfer.Prog.plot_push _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) q49 q51 :); have q53 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q52 q40 :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ q43 (fun i => HEquiv.eval (ieval p (q25 (ieval q38 i))) (q39 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q53) :); (Plot.app (@Scale.legal_pow G 2 q37) (Plot.app q44 q54) :) :); have q57 := (@plot_fun q24 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) (internalSpace Dyn) q16 (fun i =>
        instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (Y t d i_1) (Y t d (HEquiv.eval (ieval p (q25 i)) i_1)) ^ 2) q56 :); (Plot.app q36 q57 :)
      have q59 := @instHFiniteOfTestable _ qi3
      have q60 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) q16 (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (Y t d i_1) (Y t d (HEquiv.eval
        (ieval p i) i_1)) ^ 2) q58
      have q61 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q19) (fun i => ravg fun i_1 => Flag.d (Y t d i_1) (Y t d (HEquiv.eval (ieval p i) i_1)) ^ 2) q60
      have q62 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q63 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q20 q21 _ (@instSupportSupp J q19)
      have q64 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q22 (Sums.sub _ q23
        (Sums.div _ 2 q61)) True.intro q0)); intro j; exact variance_gossip (lF := by exact fun I_1 => Plot.app (Plot.app (ly I_1) (legal_auto t I_1)) (legal_auto d I_1)) (p j) (Y t d)

omit [Testable I] [Nonempty I] in
set_option maxHeartbeats 4000000 in
/-- Expected convex payoff no higher on gossiped flag than starting field at
walk endpoint. -/
theorem compare [Testable (Trail n J)]
    (i : I) (Cst : (I → V.Flag) → V.Flag → G.R) (l : Legal Cst)
    (cv : ∀ x y z, Cst x (y.mid z) ≤ (Cst x y + Cst x z)/2)
    (k : ℕˢ) (kn : k ≤ n) (mk : G.Mod k) :
    ravg (fun d => Cst (Y 0 d) (Y k d i)) ≤
      ravg fun d => ravg fun x : Trail n J => Cst (Y 0 d) (Y 0 d (walk p x k i)) := by
  have ly : Legal Y := w.lic
  let f t := ravg fun d => ravg fun x : Trail n J => Cst (Y 0 d) (Y t d (walk p x (k-t) i))
  have lf : Legal f := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto D J_1)) (plot_proof fun i => ‹Testable D›)) (plot_proof fun i => instHFiniteOfTestable))
                            (plot_proof fun i => ‹Nonempty (NSA.Obj.El D)›)) (plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2) (legal_auto (Trail n J) J_2)) (plot_proof fun i => ‹Testable
    (Trail n J)›)) (plot_proof fun i => instHFiniteArr)) (plot_proof fun i => instNonemptyElArr)) (plot_fun fun J_3 r_1 x_2 a => Plot.app (Plot.app (l J_3) (Plot.app (Plot.app (ly J_3) (legal_auto 0 J_3)) (Plot.app
    (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (ly J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3)
    (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3)))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2)
    (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_3) (Transfer.Prog.plot_read
    ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2))
    (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ)
    (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Hop J)) n) (stay p)) J_3) ‹Plot x_2›)
    (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty k) J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))))))) (legal_auto i J_3))))))
  suffices f k ≤ f 0 by
    simpa [f,show k-k=0 by (suffices q0 : ∀ (k : ℕ), k - k = 0 from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                                 (@instSubHy._proof_1 ℕ instSubNat k k) _ q5 :); have q7 := (Transfer.tr_eq _ _ _ _ _ _ q6 (@Transfer.tr_std q1 ℕ 0) :); have q9 := (Transfer.finish _ _ q7 (fun (q8 : ShelfModel.Sample) => q0 (q2 q8)) :);
                                 (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                               exact Transfer.doneClose _ _ q12); clear k kn mk f lf this; intro k); simp,show k-0=k by 
                                                           (suffices q0 : ∀ (k : ℕ), k - 0 = k from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               have q11 := fun (q1 : ShelfModel.Stage) => have q9 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                 (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q4 (@Transfer.tr_std q1 ℕ 0) :);
                                                                 have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat k 0) _ q5 :); have q8 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q6 q3) (fun
                                                                 (q7 : ShelfModel.Sample) => q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                                                               exact Transfer.doneClose _ _ q11); clear k kn mk f lf this; intro k); simp]
  apply lf.descend mk; intro t tk
  have u : k-(t+1) < n := by (suffices q0 : ∀ (t k : ℕ), t < k → ∀ {n : ℕ}, k ≤ n → k - (t + 1) < n from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q34 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 q6 q5 :);
                                   have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q33 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                                   have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q31 := (fun (q11 : ShelfModel.Sample → ℕ)
                                   (q12 : Rep q9.stage n q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q11 q13 q12 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :);
                                   have q30 := (fun (q16 : Reidx q9.stage) (q17 : ∀ (i : ShelfModel.Sample), q4 (q9.run (q16.run i)) ≤ q11 (q16.run i)) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q4
                                   (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q5 q9) q16) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run (q16.run i)))
                                   (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q9) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q19 (@Transfer.tr_std q16.stage ℕ 1) :);
                                   have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t + 1) _ (fun i => q2 (q9.run
                                   (q16.run i)) + 1) q18 q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat k (t + 1)) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                   (k - (t + 1)) _ (fun i => q4 (q9.run (q16.run i)) - (q2 (q9.run (q16.run i)) + 1)) (@Transfer.Prog.models_empty q16.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
                                   (fun i => q11 (q16.run i)) q24 (Rep.reidx q12 q16) :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q25 :); have q28 := (fun (q27 : ShelfModel.Sample) => q0 _ _ (q10 (q16.run q27))
                                   (q17 q27) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q26 q28) :) :); (Transfer.dischargeProof _ _ _ kn _ q15 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q9.stage Type ℕ) q31 :) :); (Transfer.dischargeProof _ _ _ tk _ q8 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
                                 exact Transfer.doneClose _ _ q38); rename_i qc0; clear n w compare qc0 k kn mk f lf t tk; intro t k tk n kn); omega
  unfold f
  rw [w.law t (tk.trans_le kn) (fun b a =>
    ravg fun x : Trail n J => Cst b (a (walk p x
      (k-(t+1)) i))) (by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2) (legal_auto (Trail n J) J_2)) (plot_proof fun i => ‹Testable (Trail n J)›)) (plot_proof fun i => instHFiniteArr)) (plot_proof fun i => instNonemptyElArr)) (plot_fun fun J_3 r_1 x_2 a => Plot.app (Plot.app (l J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_3) (Transfer.Prog.plot_read ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Hop J)) n) (stay p)) J_3) ‹Plot x_2›) (legal_auto (k - (t + 1)) J_3)))) (legal_auto i J_3))))))]
  (suffices q0 : ∀ (i_1 : NSA.Obj.El D), (ravg fun (j : NSA.Obj.El J) => ravg fun (x : NSA.Obj.El (Trail n J)) => Cst (Y (OfNat.ofNat (nat_lit 0)) i_1) (gossip (ieval p j) (Y t i_1) (HEquiv.eval (walk p x (k - (t + OfNat.ofNat
     (nat_lit 1)))) i))) ≤ ravg fun (x : NSA.Obj.El (Trail n J)) => Cst (Y (OfNat.ofNat (nat_lit 0)) i_1) (Y t i_1 (HEquiv.eval (walk p x (k - t)) i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5
      let q4 : (Space.{1}) := internalSpace Dyn
      let q5 := GermKit.U.standard Type
      have q24 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi1) (@instHFiniteFixedOfFinite _ Bool.instFinite)
      have q28 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      have q29 := @instNonemptyElArr (HFin n) _ (@instNonemptyElProdObj _ _ qi2 q28)
      let q46 := k - (t + 1)
      have q49 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q50 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) I
      let q66 := Net I (Hop J)
      let q77 := Deck n (Hop J)
      let q88 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q66 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) (Hop J)) n) (stay p)
      let q110 := Space.witness q4
      have q113 := @instHFiniteArr _ _ (instHFiniteHFin n) q24
      have q115 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El D) (q3 : Plot q2) => have q6 := (Plot.app (@legal_ravg.{0} G q1) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) J q1) :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ q6 (fun
        (q7 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q7 : NSA.Obj.El q1.obj) => qi1)) :); have q10 := (fun (q9 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ q8 q10 (plot_proof q10) :);
        have q13 := (plot_proof (fun (q12 : NSA.Obj.El q1.obj) => qi2) :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q11 (fun (q12 : NSA.Obj.El q1.obj) => qi2) q13 :); have q112 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q1.obj))
        (q17 : NSA.Obj.El q15.obj → NSA.Obj.El J) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5) (Trail n J) q15 :); have q21 := (plot_proof (fun (q20 : NSA.Obj.El q15.obj) => qi5) :);
        have q22 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q15) q19) (fun (q20 : NSA.Obj.El q15.obj) => qi5) q21 :); have q25 := (fun (q23 : NSA.Obj.El q15.obj) => @instHFiniteArr _ _ (instHFiniteHFin n) q24 :);
        have q26 := (@Plot.app _ _ _ _ _ _ _ _ q22 q25 (plot_proof q25) :); have q30 := (plot_proof (fun (q27 : NSA.Obj.El q15.obj) => q29) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q26 (fun (q27 : NSA.Obj.El q15.obj) => q29) q30 :);
        have q109 := (fun (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q15.obj)) (q34 : NSA.Obj.El q32.obj → NSA.Obj.El (Trail n J)) (q35 : Plot q34) => have q36 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q32 :);
        have q37 := (Plot.app (@legal_ieval_const q32.obj q15.obj q33 q32) (plot_id q32) :); have q38 := (Plot.app (@legal_ieval_const q15.obj q1.obj q16 q32) q37 :); have q39 := (Plot.app (Plot.app (ly q32) q36) (Plot.app
        (Plot.asLegal q3 q32) q38) :); have q40 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q32 :); have q41 := (Plot.app (Plot.app (@legal_gossip G kx C q32) q40) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q32) :);
        have q42 := (Plot.app (@legal_ieval_const J (HPerm I) p q32) (Plot.app (Plot.asLegal q18 q32) q37) :); have q43 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q32 :); have q44 := (Plot.app (Plot.app (ly q32) q43) (Plot.app
        (Plot.asLegal q3 q32) q38) :); have q48 := (fun (q45 : NSA.Obj.El q32.obj) => @HEquiv.eval._proof_1 I I (walk p (q34 q45) q46) i :); have q101 := (fun (q51 : NSA.Obj.El q32.obj) => have q100 := (fun (q52 : ShelfModel.Stage) =>
        have q98 := (fun (q53 : ShelfModel.Sample → Type) (q54 : Rep q52 (Hop J) q53) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Hop J) _ q53 (@Transfer.Prog.models_empty q52) q54 :); have q96 := (fun
        (q55 : ShelfModel.Sample → Type) (q56 : Rep q52 I q55) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ q55 (@Transfer.Prog.models_empty q52) q56 :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ I _ q55 q58 q56 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (HPerm I) _ (fun i => q55 i ≃ q55 i) q57 q60 :);
        have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :); have q95 := (fun (q63 : Reidx q52) (q64 : (i : ShelfModel.Sample) → q53 (q63.run i) → q55 (q63.run i) ≃ q55 (q63.run i)) (q65 : Rep q63.stage
        (stay p) q64) => have q93 := (fun (q67 : ShelfModel.Sample → ℕ) (q68 : Rep q63.stage n q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q67 (@Transfer.Prog.models_empty q63.stage) q68 :);
        have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (HFin n) _ (fun i => Fin (q67 i)) (@Transfer.Prog.models_empty q63.stage) q70 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Hop J) _ (fun i => q53 (q63.run i)) q71 (Rep.reidx q54 q63) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q92 := (fun
        (q74 : Reidx q63.stage) (q75 : (i : ShelfModel.Sample) → Fin (q67 (q74.run i)) → q53 (q63.run (q74.run i))) (q76 : Rep q74.stage (q34 q51) q75) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ (fun i => q55
        (q63.run (q74.run i))) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx (Rep.reidx q56 q63) q74) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Hop J) _ (fun i => q53 (q63.run (q74.run i))) q80 (Rep.reidx
        (Rep.reidx q54 q63) q74) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q67 (q74.run i)) q81 (Rep.reidx q68 q74) :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q66 _ (stay p) _ (fun i => q64 (q74.run i)) q82 (@Rep.reidx _ q66 _ _ q64 q65 q74) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q77 _ (q34 q51) _ q75 q83 q76 :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ (fun i => q55 (q63.run (q74.run i))) q80 (Rep.reidx (Rep.reidx q56 q63) q74) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q86 :);
        have q90 := (fun (q78 : ShelfModel.Sample → ℕ) (q79 : Rep q74.stage q46 q78) => have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q46 _ q78 q84 q79 :); have q89 := (@Transfer.Prog.fits q74.stage
        ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q77 q88 (q34 q51)) q46) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q55 (q63.run (q74.run i))⟩, q53 (q63.run
        (q74.run i))⟩, q67 (q74.run i)⟩, q64 (q74.run i)⟩, q75 i⟩, q78 i⟩) q85 q87 :); (Transfer.doneBase q74.stage _ q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74.stage Type ℕ) q90 :) :);
        (Transfer.discharge _ _ q77 _ _ q73 q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63.stage Type ℕ) q93 :) :); (Transfer.discharge _ _ q66 _ _ q62 q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52
        (Type 1) Type) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 1) Type) q98 :) :); (Transfer.doneClose _ _ q100 :) :); have q102 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) q88 q32 :);
        have q103 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q102 q35 :); have q104 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) q46 q32 :); have q105 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q101
        (Transfer.Prog.plot_push _ (fun ρ => ℕ) q103 q104) :); have q106 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk p (q34 i) q46) (@legal_auto _ _ _ q49 q50 q32) q105 :);
        have q107 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q106 (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q32) :); have q108 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q41 q42) q44) (fun i_1 => HEquiv.eval (walk p
        (q34 i_1) q46) i) (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q107) :); (Plot.app (Plot.app (l q32) q39) q108 :) :); have q111 := (@plot_fun q15 (fun i => NSA.Obj.El (Trail n J)) (fun i x => Scale.R G) q4 q110 (fun i =>
        instLawElInternalSpaceDyn (Trail n J)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 x => Cst (Y 0 (q2 (ieval q16 i_1))) (gossip (ieval p (q17 i_1)) (Y t (q2 (ieval q16 i_1))) (HEquiv.eval
        (walk p x q46) i))) q109 :); (Plot.app q31 q111 :) :); have q114 := (@plot_fun q1 (fun i => NSA.Obj.El J) (fun i x => Scale.R G) q4 q110 (fun i => instLawElInternalSpaceDyn J) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
        (fun (i_1 : NSA.Obj.El q1.obj) (j : NSA.Obj.El J) => ravg fun (x : NSA.Obj.El (Trail n J)) => Cst (Y (OfNat.ofNat (nat_lit 0)) (q2 i_1)) (gossip (ieval p j) (Y t (q2 i_1)) (HEquiv.eval (walk p x q46) i))) q112 :);
        (Plot.app q14 q114 :)
      have q116 := @instHFiniteOfTestable _ qi1
      have q117 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) q4 q110 (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i_1 : NSA.Obj.El D) => ravg fun (j : NSA.Obj.El J) => ravg fun (x : NSA.Obj.El
        (Trail n J)) => Cst (Y (OfNat.ofNat (nat_lit 0)) i_1) (gossip (ieval p j) (Y t i_1) (HEquiv.eval (walk p x q46) i))) q115
      have q118 := @instHFiniteOfTestable _ qi3
      let q119 := HDist.measure (HDist.unif D)
      have q120 := @HMeasure.slim_of_testable _ q119 qi3
      have q121 := @instModMassMeasure D G (HDist.unif D)
      have q122 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q119) (fun (i_1 : NSA.Obj.El D) => ravg fun (j : NSA.Obj.El J) => ravg fun (x : NSA.Obj.El (Trail n J)) => Cst (Y (OfNat.ofNat
        (nat_lit 0)) i_1) (gossip (ieval p j) (Y t i_1) (HEquiv.eval (walk p x q46) i))) q117
      have q205 := fun (q123 : Probe) (q124 : NSA.Obj.El q123.obj → NSA.Obj.El D) (q125 : Plot q124) => have q126 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5) (Trail n J) q123 :); have q128 := (plot_proof (fun
        (q127 : NSA.Obj.El q123.obj) => qi5) :); have q129 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q123) q126) (fun (q127 : NSA.Obj.El q123.obj) => qi5) q128 :); have q131 := (plot_proof (fun
        (q130 : NSA.Obj.El q123.obj) => q113) :); have q132 := (@Plot.app _ _ _ _ _ _ _ _ q129 (fun (q130 : NSA.Obj.El q123.obj) => q113) q131 :); have q134 := (plot_proof (fun (q133 : NSA.Obj.El q123.obj) => q29) :);
        have q135 := (@Plot.app _ _ _ _ _ _ _ _ q132 (fun (q133 : NSA.Obj.El q123.obj) => q29) q134 :); have q203 := (fun (q136 : Probe) (q137 : NSA.Obj.El (Arr q136.obj q123.obj)) (q138 : NSA.Obj.El q136.obj → NSA.Obj.El (Trail n J))
        (q139 : Plot q138) => have q140 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q136 :); have q141 := (Plot.app (@legal_ieval_const q136.obj q123.obj q137 q136) (plot_id q136) :); have q142 := (Plot.app (Plot.app
        (ly q136) q140) (Plot.app (Plot.asLegal q125 q136) q141) :); have q143 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q136 :); have q144 := (Plot.app (Plot.app (ly q136) q143) (Plot.app (Plot.asLegal q125 q136) q141) :);
        have q147 := (fun (q145 : NSA.Obj.El q136.obj) => @HEquiv.eval._proof_1 I I (walk p (q138 q145) (k - t)) i :); have q195 := (fun (q148 : NSA.Obj.El q136.obj) => have q194 := (fun (q149 : ShelfModel.Stage) => have q192 := (fun
        (q150 : ShelfModel.Sample → Type) (q151 : Rep q149 (Hop J) q150) => have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Hop J) _ q150 (@Transfer.Prog.models_empty q149) q151 :); have q190 := (fun
        (q152 : ShelfModel.Sample → Type) (q153 : Rep q149 I q152) => have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ q152 (@Transfer.Prog.models_empty q149) q153 :); have q156 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ I _ q152 q155 q153 :); have q157 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (HPerm I) _ (fun i => q152 i ≃ q152 i) q154 q157 :);
        have q159 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q158 :); have q189 := (fun (q160 : Reidx q149) (q161 : (i : ShelfModel.Sample) → q150 (q160.run i) → q152 (q160.run i) ≃ q152 (q160.run i)) (q162 : Rep q160.stage
        (stay p) q161) => have q187 := (fun (q163 : ShelfModel.Sample → ℕ) (q164 : Rep q160.stage n q163) => have q165 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q163 (@Transfer.Prog.models_empty q160.stage) q164 :);
        have q166 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (HFin n) _ (fun i => Fin (q163 i)) (@Transfer.Prog.models_empty q160.stage) q166 :);
        have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Hop J) _ (fun i => q150 (q160.run i)) q167 (Rep.reidx q151 q160) :); have q169 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q168 :); have q186 := (fun
        (q170 : Reidx q160.stage) (q171 : (i : ShelfModel.Sample) → Fin (q163 (q170.run i)) → q150 (q160.run (q170.run i))) (q172 : Rep q170.stage (q138 q148) q171) => have q175 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _
        (fun i => q152 (q160.run (q170.run i))) (@Transfer.Prog.models_empty q170.stage) (Rep.reidx (Rep.reidx q153 q160) q170) :); have q176 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Hop J) _ (fun i => q150 (q160.run
        (q170.run i))) q175 (Rep.reidx (Rep.reidx q151 q160) q170) :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q163 (q170.run i)) q176 (Rep.reidx q164 q170) :);
        have q178 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q66 _ (stay p) _ (fun i => q161 (q170.run i)) q177 (@Rep.reidx _ q66 _ _ q161 q162 q170) :); have q179 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.2 → ρ.1.1.2) q77 _ (q138 q148) _ q171 q178 q172 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ (fun i => q152 (q160.run (q170.run i))) q175 (Rep.reidx (Rep.reidx q153 q160) q170) :);
        have q182 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q181 :); have q184 := (fun (q173 : ShelfModel.Sample → ℕ) (q174 : Rep q170.stage (k - t) q173) => have q180 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (k - t) _ q173 q179 q174 :); have q183 := (@Transfer.Prog.fits q170.stage ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ =>
        Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q77 q88 (q138 q148)) (k - t)) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q152 (q160.run
        (q170.run i))⟩, q150 (q160.run (q170.run i))⟩, q163 (q170.run i)⟩, q161 (q170.run i)⟩, q171 i⟩, q173 i⟩) q180 q182 :); (Transfer.doneBase q170.stage _ q183 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q170.stage Type ℕ) q184 :) :); (Transfer.discharge _ _ q77 _ _ q169 q186 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q160.stage Type ℕ) q187 :) :); (Transfer.discharge _ _ q66 _ _ q159 q189 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q149 (Type 1) Type) q190 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q149 (Type 1) Type) q192 :) :); (Transfer.doneClose _ _ q194 :) :);
        have q196 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) q88 q136 :); have q197 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q196 q139 :); have q198 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ))
        (k - t) q136 :); have q199 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q195 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q197 q198) :); have q200 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk p (q138 i) (k - t))
        (@legal_auto _ _ _ q49 q50 q136) q199 :); have q201 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q200 (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q136) :); have q202 := (@Plot.app _ _ _ _ _ _ _ _ q144 (fun i_1 => HEquiv.eval
        (walk p (q138 i_1) (k - t)) i) (@Transfer.Prog.plot_read _ _ _ _ _ _ q147 q201) :); (Plot.app (Plot.app (l q136) q142) q202 :) :); have q204 := (@plot_fun q123 (fun i => NSA.Obj.El (Trail n J)) (fun i x => Scale.R G) q4 q110
        (fun i => instLawElInternalSpaceDyn (Trail n J)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 x => Cst (Y 0 (q124 i_1)) (Y t (q124 i_1) (HEquiv.eval (walk p x (k - t)) i))) q203 :); (Plot.app q135 q204 :)
      have q206 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) q4 q110 (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i_1 : NSA.Obj.El D) => ravg fun (x : NSA.Obj.El (Trail n J)) => Cst (Y
        (OfNat.ofNat (nat_lit 0)) i_1) (Y t i_1 (HEquiv.eval (walk p x (k - t)) i))) q205
      have q207 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q119) (fun (i_1 : NSA.Obj.El D) => ravg fun (x : NSA.Obj.El (Trail n J)) => Cst (Y (OfNat.ofNat (nat_lit 0)) i_1) (Y t i_1 (HEquiv.eval
        (walk p x (k - t)) i))) q206
      have q208 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q120 q121 _ (@instSupportSupp D q119)
      have q209 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q122 q207 True.intro q0)); intro d
  rw [show k-t = k-(t+1)+1 by (suffices q0 : ∀ (t k : ℕ), t < k → k - t = k - (t + 1) + 1 from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q14 := t + 1
                                  have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q27 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 q6 q5 :);
                                    have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q26 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                                    have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q12 := (Transfer.Prog.models_push _
                                    (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run i)) q11 (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat k t) _ q12 :);
                                    have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q16 := (Transfer.Prog.models_push _
                                    (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q15 (@Transfer.tr_std q9.stage ℕ 1) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ q16 :);
                                    have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q2 (q9.run i) + 1) q11 q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
                                    (@instSubHy._proof_1 ℕ instSubNat k q14) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k - q14) _ (fun i => q4 (q9.run i) - (q2 (q9.run i) + 1))
                                    (@Transfer.Prog.models_empty q9.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q20 (@Transfer.tr_std q9.stage ℕ 1) :);
                                    have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (k - q14) 1) _ q21 :); have q24 := (fun (q23 : ShelfModel.Sample) => q0 _ _ (q10 q23) :); have q25 := (Transfer.finish _ _
                                    (Transfer.tr_eq _ _ _ _ _ _ q13 q22) q24 :); (Transfer.doneBase q9.stage _ q25 :) :); (Transfer.dischargeProof _ _ _ tk _ q8 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                    (@Transfer.tr_std q1 Type ℕ) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :)
                                  exact Transfer.doneClose _ _ q31); clear k kn mk f lf t tk u; intro t k tk); omega,
    walk_step (lf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (l J) (Plot.app (Plot.app (ly J) (legal_auto 0 J)) (legal_auto d J))) (Plot.app (Plot.app (Plot.app (ly J) (legal_auto t J))
      (legal_auto d J)) ‹Plot x›)) p i (fun b => Cst (Y 0 d) (Y t d b)) u]
  rw [ravg_swap (hf := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (l J_2) (Plot.app (Plot.app (ly J_2) (legal_auto 0 J_2)) (legal_auto d J_2))) (Plot.app (Plot.app (Plot.app (Plot.app
    (Plot.app (legal_gossip J_2) (legal_auto V J_2)) (legal_auto I J_2)) (Plot.app (legal_ieval_const p J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))) (Plot.app (Plot.app (ly J_2)
    (legal_auto t J_2)) (legal_auto d J_2))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_2) (Transfer.Prog.plot_read
    ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2))
    (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ)
    (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Hop J)) n) (stay p)) J_2) ‹Plot x_1›)
    (legal_auto (k - (t + 1)) J_2)))) (legal_auto i J_2))))) _]
  (suffices q0 : ∀ (i_1 : NSA.Obj.El (Trail n J)), (ravg fun i_2 => Cst (Y 0 d) (gossip (ieval p i_2) (Y t d) (HEquiv.eval (walk p i_1 (k - (t + 1))) i))) ≤ ravg fun j =>
     (Cst (Y 0 d) (Y t d (HEquiv.eval (walk p i_1 (k - (t + 1))) i)) + Cst (Y 0 d) (Y t d (HEquiv.eval (ieval p j) (HEquiv.eval (walk p i_1 (k - (t + 1))) i)))) / 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _ _ qi3
      let q3 := Trail n J
      let q5 : (Space.{1}) := internalSpace Dyn
      let q6 := GermKit.U.standard Type
      let q28 := k - (t + 1)
      have q31 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q32 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty I) I
      let q48 := Net I (Hop J)
      let q59 := Deck n (Hop J)
      let q70 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q48 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty I) (Hop J)) n) (stay p)
      let q93 := Space.witness q5
      have q95 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q7 := (Plot.app (@legal_ravg.{0} G q1) (@legal_auto _ _ _ (NSA.instAllLegalEl q6) J q1) :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ q7 (fun
        (q8 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q8 : NSA.Obj.El q1.obj) => qi1)) :); have q11 := (fun (q10 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ q9 q11
        (plot_proof q11) :); have q14 := (plot_proof (fun (q13 : NSA.Obj.El q1.obj) => qi2) :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ q12 (fun (q13 : NSA.Obj.El q1.obj) => qi2) q14 :); have q92 := (fun (q16 : Probe) (q17 : NSA.Obj.El
        (Arr q16.obj q1.obj)) (q18 : NSA.Obj.El q16.obj → NSA.Obj.El J) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q16 :); have q21 := (Plot.app (Plot.app (ly q16) q20) (@legal_auto _ _ _
        (NSA.instAllLegalEl D) d q16) :); have q22 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q16 :); have q23 := (Plot.app (Plot.app (@legal_gossip G kx C q16) q22) (@legal_auto _ _ _ (NSA.instAllLegalEl q6) I q16) :);
        have q24 := (Plot.app (@legal_ieval_const J (HPerm I) p q16) q19 :); have q25 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q16 :); have q26 := (Plot.app (Plot.app (ly q16) q25) (@legal_auto _ _ _
        (NSA.instAllLegalEl D) d q16) :); have q30 := (fun (q27 : NSA.Obj.El q16.obj) => @HEquiv.eval._proof_1 I I (walk p (q2 (ieval q17 q27)) q28) i :); have q83 := (fun (q33 : NSA.Obj.El q16.obj) => have q82 := (fun
        (q34 : ShelfModel.Stage) => have q80 := (fun (q35 : ShelfModel.Sample → Type) (q36 : Rep q34 (Hop J) q35) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Hop J) _ q35 (@Transfer.Prog.models_empty q34) q36 :);
        have q78 := (fun (q37 : ShelfModel.Sample → Type) (q38 : Rep q34 I q37) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q37 (@Transfer.Prog.models_empty q34) q38 :); have q41 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ I _ q37 q40 q38 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm I) _ (fun i => q37 i ≃ q37 i) q39 q42 :);
        have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q77 := (fun (q45 : Reidx q34) (q46 : (i : ShelfModel.Sample) → q35 (q45.run i) → q37 (q45.run i) ≃ q37 (q45.run i)) (q47 : Rep q45.stage
        (stay p) q46) => have q75 := (fun (q49 : ShelfModel.Sample → ℕ) (q50 : Rep q45.stage n q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q49 (@Transfer.Prog.models_empty q45.stage) q50 :);
        have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q49 i)) (@Transfer.Prog.models_empty q45.stage) q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Hop J) _ (fun i => q35 (q45.run i)) q53 (Rep.reidx q36 q45) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :); have q74 := (fun
        (q56 : Reidx q45.stage) (q57 : (i : ShelfModel.Sample) → Fin (q49 (q56.run i)) → q35 (q45.run (q56.run i))) (q58 : Rep q56.stage (q2 (ieval q17 q33)) q57) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _
        (fun i => q37 (q45.run (q56.run i))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx q38 q45) q56) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Hop J) _ (fun i => q35 (q45.run (q56.run i))) q62
        (Rep.reidx (Rep.reidx q36 q45) q56) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q49 (q56.run i)) q63 (Rep.reidx q50 q56) :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q48 _ (stay p) _ (fun i => q46 (q56.run i)) q64 (@Rep.reidx _ q48 _ _ q46 q47 q56) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q59 _ (q2 (ieval q17 q33)) _ q57 q65 q58 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q37 (q45.run (q56.run i))) q62 (Rep.reidx (Rep.reidx q38 q45) q56) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q68 :);
        have q72 := (fun (q60 : ShelfModel.Sample → ℕ) (q61 : Rep q56.stage q28 q60) => have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ q60 q66 q61 :); have q71 := (@Transfer.Prog.fits q56.stage
        ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q59 q70 (q2 (ieval q17 q33))) q28) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q37 (q45.run (q56.run i))⟩, q35 (q45.run
        (q56.run i))⟩, q49 (q56.run i)⟩, q46 (q56.run i)⟩, q57 i⟩, q60 i⟩) q67 q69 :); (Transfer.doneBase q56.stage _ q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56.stage Type ℕ) q72 :) :);
        (Transfer.discharge _ _ q59 _ _ q55 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45.stage Type ℕ) q75 :) :); (Transfer.discharge _ _ q48 _ _ q44 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34
        (Type 1) Type) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 1) Type) q80 :) :); (Transfer.doneClose _ _ q82 :) :); have q84 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) q70 q16 :); have q85 := (Plot.app
        (@legal_ieval_const q16.obj q1.obj q17 q16) (plot_id q16) :); have q86 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q84 (Plot.app (Plot.asLegal q4 q16) q85) :); have q87 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) q28 q16 :); have q88 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q86 q87) :); have q89 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk p (q2
        (ieval q17 i)) q28) (@legal_auto _ _ _ q31 q32 q16) q88 :); have q90 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q89 (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q16) :); have q91 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (Plot.app q23 q24) q26) (fun i_1 => HEquiv.eval (walk p (q2 (ieval q17 i_1)) q28) i) (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q90) :); (Plot.app (Plot.app (l q16) q21) q91 :) :); have q94 := (@plot_fun q1 (fun i => NSA.Obj.El J)
        (fun i x => Scale.R G) q5 q93 (fun i => instLawElInternalSpaceDyn J) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 i_2 => Cst (Y 0 d) (gossip (ieval p i_2) (Y t d) (HEquiv.eval (walk p (q2 i_1) q28) i))) q92 :);
        (Plot.app q15 q94 :)
      have q96 := @instHFiniteOfTestable _ qi1
      have q97 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q93 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun i_2 => Cst (Y 0 d) (gossip (ieval p i_2) (Y t d) (HEquiv.eval
        (walk p i_1 q28) i))) q95
      have q98 := @instHFiniteOfTestable _ qi3
      have q99 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      have q100 := @instNonemptyElArr (HFin n) _ (@instNonemptyElProdObj _ _ qi2 q99)
      let q101 := HDist.measure (HDist.unif q3)
      have q102 := @HMeasure.slim_of_testable _ q101 qi3
      have q103 := @instModMassMeasure q3 G (HDist.unif q3)
      have q104 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q101) (fun i_1 => ravg fun i_2 => Cst (Y 0 d) (gossip (ieval p i_2) (Y t d) (HEquiv.eval (walk p i_1 q28) i))) q97
      have q122 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q197 := fun (q105 : Probe) (q106 : NSA.Obj.El q105.obj → NSA.Obj.El q3) (q107 : Plot q106) => have q108 := (Plot.app (@legal_ravg.{0} G q105) (@legal_auto _ _ _ (NSA.instAllLegalEl q6) J q105) :); have q110 := (plot_proof (fun
        (q109 : NSA.Obj.El q105.obj) => qi1) :); have q111 := (@Plot.app _ _ _ _ _ _ _ _ q108 (fun (q109 : NSA.Obj.El q105.obj) => qi1) q110 :); have q113 := (plot_proof (fun (q112 : NSA.Obj.El q105.obj) => q96) :);
        have q114 := (@Plot.app _ _ _ _ _ _ _ _ q111 (fun (q112 : NSA.Obj.El q105.obj) => q96) q113 :); have q116 := (plot_proof (fun (q115 : NSA.Obj.El q105.obj) => qi2) :); have q117 := (@Plot.app _ _ _ _ _ _ _ _ q114 (fun
        (q115 : NSA.Obj.El q105.obj) => qi2) q116 :); have q195 := (fun (q118 : Probe) (q119 : NSA.Obj.El (Arr q118.obj q105.obj)) (q120 : NSA.Obj.El q118.obj → NSA.Obj.El J) (q121 : Plot q120) => have q123 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (fixed ℕ)) 0 q118 :); have q124 := (Plot.app (Plot.app (ly q118) q123) (@legal_auto _ _ _ (NSA.instAllLegalEl D) d q118) :); have q125 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q118 :);
        have q126 := (Plot.app (Plot.app (ly q118) q125) (@legal_auto _ _ _ (NSA.instAllLegalEl D) d q118) :); have q129 := (fun (q127 : NSA.Obj.El q118.obj) => @HEquiv.eval._proof_1 I I (walk p (q106 (ieval q119 q127)) q28) i :);
        have q177 := (fun (q130 : NSA.Obj.El q118.obj) => have q176 := (fun (q131 : ShelfModel.Stage) => have q174 := (fun (q132 : ShelfModel.Sample → Type) (q133 : Rep q131 (Hop J) q132) => have q136 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ (Hop J) _ q132 (@Transfer.Prog.models_empty q131) q133 :); have q172 := (fun (q134 : ShelfModel.Sample → Type) (q135 : Rep q131 I q134) => have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q134
        (@Transfer.Prog.models_empty q131) q135 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q134 q137 q135 :); have q139 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q138 :);
        have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm I) _ (fun i => q134 i ≃ q134 i) q136 q139 :); have q141 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q140 :); have q171 := (fun (q142 : Reidx q131)
        (q143 : (i : ShelfModel.Sample) → q132 (q142.run i) → q134 (q142.run i) ≃ q134 (q142.run i)) (q144 : Rep q142.stage (stay p) q143) => have q169 := (fun (q145 : ShelfModel.Sample → ℕ) (q146 : Rep q142.stage n q145) =>
        have q147 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q145 (@Transfer.Prog.models_empty q142.stage) q146 :); have q148 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q147 :);
        have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q145 i)) (@Transfer.Prog.models_empty q142.stage) q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Hop J) _ (fun i =>
        q132 (q142.run i)) q149 (Rep.reidx q133 q142) :); have q151 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q150 :); have q168 := (fun (q152 : Reidx q142.stage) (q153 : (i : ShelfModel.Sample) → Fin (q145
        (q152.run i)) → q132 (q142.run (q152.run i))) (q154 : Rep q152.stage (q106 (ieval q119 q130)) q153) => have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q134 (q142.run (q152.run i)))
        (@Transfer.Prog.models_empty q152.stage) (Rep.reidx (Rep.reidx q135 q142) q152) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Hop J) _ (fun i => q132 (q142.run (q152.run i))) q157 (Rep.reidx
        (Rep.reidx q133 q142) q152) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q145 (q152.run i)) q158 (Rep.reidx q146 q152) :); have q160 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q48 _ (stay p) _ (fun i => q143 (q152.run i)) q159 (@Rep.reidx _ q48 _ _ q143 q144 q152) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q59 _ (q106
        (ieval q119 q130)) _ q153 q160 q154 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q134 (q142.run (q152.run i))) q157 (Rep.reidx (Rep.reidx q135 q142) q152) :);
        have q164 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q163 :); have q166 := (fun (q155 : ShelfModel.Sample → ℕ) (q156 : Rep q152.stage q28 q155) => have q162 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q28 _ q155 q161 q156 :); have q165 := (@Transfer.Prog.fits q152.stage ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ =>
        Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q59 q70 (q106 (ieval q119 q130))) q28) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q134 (q142.run
        (q152.run i))⟩, q132 (q142.run (q152.run i))⟩, q145 (q152.run i)⟩, q143 (q152.run i)⟩, q153 i⟩, q155 i⟩) q162 q164 :); (Transfer.doneBase q152.stage _ q165 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q152.stage Type ℕ) q166 :) :); (Transfer.discharge _ _ q59 _ _ q151 q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q142.stage Type ℕ) q169 :) :); (Transfer.discharge _ _ q48 _ _ q141 q171 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q131 (Type 1) Type) q172 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q131 (Type 1) Type) q174 :) :); (Transfer.doneClose _ _ q176 :) :);
        have q178 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) q70 q118 :); have q179 := (Plot.app (@legal_ieval_const q118.obj q105.obj q119 q118) (plot_id q118) :); have q180 := (Transfer.Prog.plot_push _ (fun ρ =>
        Fin ρ.1.2 → ρ.1.1.2) q178 (Plot.app (Plot.asLegal q107 q118) q179) :); have q181 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) q28 q118 :); have q182 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q177 (Transfer.Prog.plot_push _
        (fun ρ => ℕ) q180 q181) :); have q183 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk p (q106 (ieval q119 i)) q28) (@legal_auto _ _ _ q31 q32 q118) q182 :); have q184 := (Transfer.Prog.plot_push _
        (fun ρ => ρ.1.1.2) q183 (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q118) :); have q185 := (@Plot.app _ _ _ _ _ _ _ _ q126 (fun i_1 => HEquiv.eval (walk p (q106 (ieval q119 i_1)) q28) i)
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q129 q184) :); have q186 := (Plot.app (@Scale.legal_add G q118) (Plot.app (Plot.app (l q118) q124) q185) :); have q189 := (fun (q187 : NSA.Obj.El q118.obj) => @HEquiv.eval._proof_1 I I (ieval p
        (q120 q187)) (HEquiv.eval (walk p (q106 (ieval q119 q187)) q28) i) :); have q190 := (Plot.app (@legal_ieval_const J (HPerm I) p q118) q121 :); have q191 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2)
        (@legal_auto _ _ _ q31 q32 q118) q190 :); have q192 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i_1 => HEquiv.eval (walk p (q106 (ieval q119 i_1)) q28) i) q191 (@Transfer.Prog.plot_read _ _ _ _ _ _ q129 q184) :);
        have q193 := (@Plot.app _ _ _ _ _ _ _ _ q126 (fun i_1 => HEquiv.eval (ieval p (q120 i_1)) (HEquiv.eval (walk p (q106 (ieval q119 i_1)) q28) i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q189 q192) :); have q194 := (Plot.app q186
        (Plot.app (Plot.app (l q118) q124) q193) :); (Plot.app (@Scale.legal_div_const G 2 q118) q194 :) :); have q196 := (@plot_fun q105 (fun i => NSA.Obj.El J) (fun i x => Scale.R G) q5 q93 (fun i => instLawElInternalSpaceDyn J)
        (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 j => (Cst (Y 0 d) (Y t d (HEquiv.eval (walk p (q106 i_1) q28) i)) + Cst (Y 0 d) (Y t d (HEquiv.eval (ieval p j) (HEquiv.eval (walk p (q106 i_1) q28) i)))) / 2) q195 :);
        (Plot.app q117 q196 :)
      have q198 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q93 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun j => (Cst (Y 0 d) (Y t d (HEquiv.eval
        (walk p i_1 q28) i)) + Cst (Y 0 d) (Y t d (HEquiv.eval (ieval p j) (HEquiv.eval (walk p i_1 q28) i)))) / 2) q197
      have q199 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q101) (fun i_1 => ravg fun j => (Cst (Y 0 d) (Y t d (HEquiv.eval (walk p i_1 q28) i)) + Cst (Y 0 d) (Y t d (HEquiv.eval (ieval p j)
        (HEquiv.eval (walk p i_1 q28) i)))) / 2) q198
      have q200 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q102 q103 _ (@instSupportSupp q3 q101)
      have q201 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q104 q199 True.intro q0)); intro x; 
                      (suffices q0 : ∀ (i_1 : NSA.Obj.El J), Cst (Y 0 d) (gossip (ieval p i_1) (Y t d) (HEquiv.eval (walk p x (k - (t + 1))) i)) ≤ (Cst (Y 0 d) (Y t d (HEquiv.eval (walk p x (k - (t + 1))) i)) + Cst (Y 0 d) (Y t d
                         (HEquiv.eval (ieval p i_1) (HEquiv.eval (walk p x (k - (t + 1))) i)))) / 2 from (by
                          set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 qi2 _ _ _
                          let q12 := HEquiv.eval (walk p x (k - (t + 1))) i
                          have q14 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El J) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q1 :); have q5 := (Plot.app (Plot.app (ly q1) q4)
                            (@legal_auto _ _ _ (NSA.instAllLegalEl D) d q1) :); have q6 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :);
                            have q8 := (Plot.app (Plot.app (@legal_gossip G kx C q1) q6) q7 :); have q9 := (Plot.app (@legal_ieval_const J (HPerm I) p q1) q3 :); have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q1 :);
                            have q11 := (Plot.app (Plot.app (ly q1) q10) (@legal_auto _ _ _ (NSA.instAllLegalEl D) d q1) :); have q13 := (Plot.app (Plot.app (Plot.app q8 q9) q11) (@legal_auto _ _ _ (NSA.instAllLegalEl I) q12 q1) :);
                            (Plot.app (Plot.app (l q1) q5) q13 :)
                          have q15 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Cst
                            (Y 0 d) (gossip (ieval p i) (Y t d) q12)) q14
                          have q16 := @instHFiniteOfTestable _ qi1
                          let q17 := HDist.measure (HDist.unif J)
                          have q18 := @HMeasure.slim_of_testable _ q17 qi1
                          have q19 := @instModMassMeasure J G (HDist.unif J)
                          have q20 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q17) (fun i => Cst (Y 0 d) (gossip (ieval p i) (Y t d) q12)) q15
                          have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q33 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                          have q40 := fun (q21 : Probe) (q22 : NSA.Obj.El q21.obj → NSA.Obj.El J) (q23 : Plot q22) => have q25 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (Cst (Y 0 d) (Y t d q12)) q21 :); have q26 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (fixed ℕ)) 0 q21 :); have q27 := (Plot.app (Plot.app (ly q21) q26) (@legal_auto _ _ _ (NSA.instAllLegalEl D) d q21) :); have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q21 :);
                            have q29 := (Plot.app (Plot.app (ly q21) q28) (@legal_auto _ _ _ (NSA.instAllLegalEl D) d q21) :); have q32 := (fun (q30 : NSA.Obj.El q21.obj) => @HEquiv.eval._proof_1 I I (ieval p (q22 q30)) q12 :);
                            have q34 := (@legal_auto _ _ _ q33 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                            (GermKit.U.standard Type) Transfer.Prog.empty I) I) q21 :); have q35 := (Plot.app (@legal_ieval_const J (HPerm I) p q21) q23 :); have q36 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q34 q35 :);
                            have q37 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q36 (@legal_auto _ _ _ (NSA.instAllLegalEl I) q12 q21) :); have q38 := (@Plot.app _ _ _ _ _ _ _ _ q29 (fun i => HEquiv.eval (ieval p (q22 i)) q12)
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q37) :); have q39 := (Plot.app (Plot.app (@Scale.legal_add G q21) q25) (Plot.app (Plot.app (l q21) q27) q38) :); (Plot.app (@Scale.legal_div_const G 2 q21) q39 :)
                          have q41 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => (Cst
                            (Y 0 d) (Y t d q12) + Cst (Y 0 d) (Y t d (HEquiv.eval (ieval p i) q12))) / 2) q40
                          have q42 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q17) (fun i => (Cst (Y 0 d) (Y t d q12) + Cst (Y 0 d) (Y t d (HEquiv.eval (ieval p i) q12))) / 2) q41
                          have q43 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q18 q19 _ (@instSupportSupp J q17)
                          have q44 := @Scale.instIsStrictOrderedRingR G
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q20 q42 True.intro q0)); intro j; exact cv ..

theorem range_drop [G.Small (HFin n)] [Nonempty (HFin n)] (pos : 0 < G.res n) :
    G.res n * ravg (fun t : HFin n => ravg fun d => edge p (Y (hval t) d)) ≤
      2 * ravg (fun d => variance (Y 0 d)) := by
  have ly : Legal Y := w.lic
  let f i := (-2 : G.R) * ravg (fun d => variance (Y i d))
  have lf : Legal f := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (-2) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto D J)) (plot_proof fun i =>
    ‹Testable D›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El D)›)) (plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_variance J_1) (legal_auto V J_1))
    (legal_auto I J_1)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (Plot.app (Plot.app (ly J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
    (plot_id J_1)))) ‹Plot x_1›)))
  rw [ravg,rexpect_unif (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto D J_1)) (plot_proof fun i => ‹Testable D›)) (plot_proof fun i => instHFiniteOfTestable))
                              (plot_proof fun i => ‹Nonempty (NSA.Obj.El D)›)) (plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_edge J_2) (legal_auto V J_2))
    (legal_auto I J_2)) (legal_auto J J_2)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => ‹Testable J›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El J)›)) (legal_auto p J_2))
    (Plot.app (Plot.app (ly J_2) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))))) ‹Plot x_1›))),hcard_hFin,mul_div_cancel₀ _ pos.ne']
  apply le_trans (b := f n - f 0)
  · rw [←lf.sum_step]; (suffices q0 : ∀ (i : NSA.Obj.El (HFin n)), (ravg fun d => edge p (Y (hval i) d)) ≤ f (hval i + 1) - f (hval i) from (by
                           set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1 qi2 qi3 qi4 qi5 qi6 qi7 _
                           have q34 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                           let q40 : (Space.{1}) := Space.witness (internalSpace Dyn)
                           have q42 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin n)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) D q1 :);
                             have q6 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q4) (fun (q5 : NSA.Obj.El q1.obj) => qi5) (plot_proof (fun (q5 : NSA.Obj.El q1.obj) => qi5)) :); have q8 := (fun (q7 : NSA.Obj.El q1.obj) =>
                             @instHFiniteOfTestable _ qi5 :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q6 q8 (plot_proof q8)) (fun (q9 : NSA.Obj.El q1.obj) => qi6) (plot_proof (fun (q9 : NSA.Obj.El q1.obj) =>
                             qi6)) :); have q39 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q1.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El D) (q14 : Plot q13) => have q15 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q11 :);
                             have q16 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q11 :); have q17 := (Plot.app (Plot.app (@legal_edge G kx C q11) q15) q16 :); have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                             (GermKit.U.standard Type)) J q11 :); have q20 := (plot_proof (fun (q19 : NSA.Obj.El q11.obj) => qi3) :); have q21 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q17 q18) (fun (q19 : NSA.Obj.El q11.obj) => qi3) q20 :);
                             have q23 := (plot_proof (fun (q22 : NSA.Obj.El q11.obj) => qi1) :); have q24 := (@Plot.app _ _ _ _ _ _ _ _ q21 (fun (q22 : NSA.Obj.El q11.obj) => qi1) q23 :); have q26 := (plot_proof (fun
                             (q25 : NSA.Obj.El q11.obj) => qi4) :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ q24 (fun (q25 : NSA.Obj.El q11.obj) => qi4) q26 :); have q29 := (plot_proof (fun (q28 : NSA.Obj.El q11.obj) => qi2) :);
                             have q30 := (@Plot.app _ _ _ _ _ _ _ _ q27 (fun (q28 : NSA.Obj.El q11.obj) => qi2) q29 :); have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net I J)) p q11 :); have q33 := (fun (q32 : NSA.Obj.El q11.obj) =>
                             @hval._proof_1 n (q2 (ieval q12 q32)) :); have q35 := (@legal_auto _ _ _ q34 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q11 :); have q36 := (Plot.app
                             (@legal_ieval_const q11.obj q1.obj q12 q11) (plot_id q11) :); have q37 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q35 (Plot.app (Plot.asLegal q3 q11) q36) :); have q38 := (@Plot.app _ _ _ _ _ _ _ _
                             (ly q11) (fun i => hval (q2 (ieval q12 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q37) :); (Plot.app (Plot.app q30 q31) (Plot.app q38 q14) :) :); have q41 := (@plot_fun q1 (fun i => NSA.Obj.El D) (fun i x =>
                             Scale.R G) (internalSpace Dyn) q40 (fun i => instLawElInternalSpaceDyn D) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i d => edge p (Y (hval (q2 i)) d)) q39 :); (Plot.app q10 q41 :)
                           have q43 := @instHFiniteOfTestable _ qi5
                           have q44 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) q40 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun d => edge p (Y
                             (hval i) d)) q42
                           have q45 := @Scale.small_hFinite _ _ qi7
                           have q46 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi7)
                           have q47 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q46
                           have q48 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi7)
                           have q49 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => ravg fun d => edge p (Y (hval i) d)) q44
                           have q66 := fun (q50 : Probe) (q51 : NSA.Obj.El q50.obj → NSA.Obj.El (HFin n)) (q52 : Plot q51) => have q55 := (fun (q53 : NSA.Obj.El q50.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q51 q53)) 1 :);
                             have q56 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q50 :); have q58 := (fun (q57 : NSA.Obj.El q50.obj) => @hval._proof_1 n (q51 q57) :);
                             have q59 := (@legal_auto _ _ _ q34 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q50 :); have q60 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q59 q52 :);
                             have q61 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q51 i)) q56 (@Transfer.Prog.plot_read _ _ _ _ _ _ q58 q60) :); have q62 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q50 :);
                             have q63 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q55 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q61 q62) :); have q64 := (Plot.app (@Scale.legal_sub G q50) (Plot.app (lf q50) q63) :);
                             have q65 := (@Plot.app _ _ _ _ _ _ _ _ (lf q50) (fun i => hval (q51 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q58 q60) :); (Plot.app q64 q65 :)
                           have q67 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) q40 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f (hval i + 1) - f
                             (hval i)) q66
                           have q68 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => f (hval i + 1) - f (hval i)) q67
                           have q69 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
                           have q70 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q47 q48 _ q69
                           have q71 := @Scale.instIsStrictOrderedRingR G
                           exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q49 q68 True.intro q0)); intro i
    have h := w.drop (t:=hval i) (by (suffices q0 : ∀ {n : ℕ} (i : Fin n), i.val < n from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q18 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i)))
                                           (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                           have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q10 :);
                                           have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                           ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) q12 (Rep.reidx q3 q6) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q16 := (fun (q15 : ShelfModel.Sample) => @q0
                                           (q2 (q6.run q15)) (q7 q15) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q14 q16) :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q18 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                         exact Transfer.doneClose _ _ q21); rename_i qc1 qc0; clear n w range_drop qc1 qc0 pos i; intro n i); exact i.isLt)
    unfold f; linarith only [h]
  unfold f; (suffices q0 : ∀ (i : NSA.Obj.El D), -2 * variance (Y n i) - -2 * variance (Y 0 i) ≤ 2 * variance (Y 0 i) from (by
                set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2 qi3 qi4 _ _
                have q13 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El D) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                  (GermKit.U.standard Type)) I q1 :); have q6 := (Plot.app (Plot.app (@legal_variance G kx C q1) q4) q5 :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ q6 (fun (q7 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun
                  (q7 : NSA.Obj.El q1.obj) => qi1)) :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ q8 (fun (q9 : NSA.Obj.El q1.obj) => qi2) (plot_proof (fun (q9 : NSA.Obj.El q1.obj) => qi2)) :); have q11 := (@legal_auto _ _ _
                  (NSA.instAllLegalEl (fixed ℕ)) n q1 :); (Plot.app q10 (Plot.app (Plot.app (ly q1) q11) q3) :)
                have q14 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance
                  (Y n i)) q13
                have q15 := @instHFiniteOfTestable _ qi3
                let q16 := HDist.measure (HDist.unif D)
                have q17 := @HMeasure.slim_of_testable _ q16 qi3
                have q18 := @instModMassMeasure D G (HDist.unif D)
                have q19 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q16) (fun i => variance (Y n i)) q14
                have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                have q35 := fun (q21 : Probe) (q22 : NSA.Obj.El q21.obj → NSA.Obj.El D) (q23 : Plot q22) => have q24 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q21 :); have q25 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                  (GermKit.U.standard Type)) I q21 :); have q26 := (Plot.app (Plot.app (@legal_variance G kx C q21) q24) q25 :); have q28 := (plot_proof (fun (q27 : NSA.Obj.El q21.obj) => qi1) :); have q29 := (@Plot.app _ _ _ _ _ _ _ _ q26
                  (fun (q27 : NSA.Obj.El q21.obj) => qi1) q28 :); have q31 := (plot_proof (fun (q30 : NSA.Obj.El q21.obj) => qi2) :); have q32 := (@Plot.app _ _ _ _ _ _ _ _ q29 (fun (q30 : NSA.Obj.El q21.obj) => qi2) q31 :);
                  have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q21 :); (Plot.app q32 (Plot.app (Plot.app (ly q21) q33) q23) :)
                have q36 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance
                  (Y 0 i)) q35
                have q37 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q16) (fun i => variance (Y 0 i)) q36
                have q38 := Sums.sub _ (Sums.mul_left _ (-2) q19) (Sums.mul_left _ (-2) q37)
                have q39 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q17 q18 _ (@instSupportSupp D q16)
                have q40 := @Scale.instIsStrictOrderedRingR G
                exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q38 (Sums.mul_left _ 2 q37) True.intro q0)); intro d
  linarith only [variance_nonneg (lF := by exact fun I_1 => Plot.app (Plot.app (ly I_1) (legal_auto n I_1)) (legal_auto d I_1)) (Y n d)]

end Wind

abbrev TimeTrail (n : ℕˢ) (J : NSA.Obj.{0}) := HFin n ×ᵢ Trail n J

/-- Lazy walk to uniform time below n. -/
def stroll (n : ℕˢ) (p : Net I J) : Net I (TimeTrail n J) :=
  Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2) ≃ (delta% ρ.2))) (fun ρ => Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2) × (Fin
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) × Bool) → Equiv.Perm (delta% (delta% ρ.1).2)) (fun ρ z => follow (stepK (delta% ρ.2)) (delta% z.2) (delta% z.1).val) (Transfer.Prog.push
    ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2) → (delta% ρ.2) ≃ (delta% ρ.2)) (Net I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) I) p) (Net I (TimeTrail n J)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q35 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q4 _ I _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q5 i ≃ q5 i) q7 q10 :);
         have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q34 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q2 (q13.run i) → q5 (q13.run i) ≃ q5 (q13.run i)) (q15 : Rep q13.stage p q14) =>
         have q32 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q13.stage n q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q16 (@Transfer.Prog.models_empty q13.stage) q17 :);
         have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q13.run i)) q18 (Rep.reidx q3 q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run i)) q19
         (Rep.reidx q6 q13) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2 ≃ ρ.2) (Net I J) _ p _ q14 q20 q15 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :);
         have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q16 i)) (@Transfer.Prog.models_empty q13.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop J) _ (fun i => q2
         (q13.run i) × Bool) q23 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13))
         (@Transfer.tr_std _ Type Bool))) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Trail n J) _ (fun i => Fin (q16 i) → q2
         (q13.run i) × Bool) q23 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (TimeTrail n J) _ (fun i => Fin (q16 i) × (Fin (q16 i) → q2
         (q13.run i) × Bool)) (@Transfer.Prog.models_empty q13.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q5 (q13.run i) ≃ q5 (q13.run i)) q28 (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q6 q13)) (Rep.reidx q6 q13))) :); have q30 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q31 := (@Transfer.Prog.fits q13.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (ρ.1.2 → ρ.2 ≃ ρ.2)) (fun ρ =>
         Fin ρ.1.1.1.2 × (Fin ρ.1.1.1.2 → ρ.1.1.2 × Bool) → Equiv.Perm ρ.1.2) (fun ρ z => follow (stepK ρ.2) z.2 z.1.val) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 ≃ ρ.2) (Net I J)
         (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) I) p) (Net I
         (TimeTrail n J)) (fun i => ⟨⟨⟨⟨PUnit.unit, q16 i⟩, q2 (q13.run i)⟩, q5 (q13.run i)⟩, q14 i⟩) q21 q30 :); (Transfer.doneBase q13.stage _ q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q32 :) :);
         (Transfer.discharge _ _ (Net I J) _ _ q12 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q37 :)
       exact Transfer.doneClose _ _ q39))

omit [Testable J] [Nonempty J] [Testable I] [Nonempty I] in
@[simp] theorem stroll_apply (p : Net I J) (i : HFin n) (x : Trail n J) :
    stroll n p (ipair i x) = walk p x (hval i) := by (suffices q0 : ∀ {x7 : Type}, ∀ {x8 : ℕ}, ∀ {x9 : Type}, ∀ (x10 : x9 → x7 ≃ x7), ∀ (x11 : Fin x8), ∀ (x12 : Fin x8 → x9 × Bool), @Eq (x7 ≃ x7) ((fun z => follow (stepK x10) z.2 z.1.val)
                                                        (x11, x12)) (follow (stepK x10) x12 x11.val) from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         let q4 := GermKit.U.standard Type
                                                         let q18 := Net I J
                                                         let q33 := TimeTrail n J
                                                         have q34 := @ieval._proof_1 q33 (HPerm I) (stroll n p) (ipair i x)
                                                         have q87 := fun (q50 : ShelfModel.Stage) => have q85 := (fun (q51 : ShelfModel.Sample → Type) (q52 : Rep q50 J q51) => have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q4 _ J _ q51 (@Transfer.Prog.models_empty q50) q52 :); have q83 := (fun (q53 : ShelfModel.Sample → Type) (q54 : Rep q50 I q53) => have q56 := (Transfer.Prog.models_push _
                                                           (fun ρ => Type) q4 _ I _ q53 (@Transfer.Prog.models_empty q50) q54 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q53 q56 q54 :);
                                                           have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i =>
                                                           q53 i ≃ q53 i) q55 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q82 := (fun (q61 : Reidx q50) (q62 : (i : ShelfModel.Sample) → q51
                                                           (q61.run i) → q53 (q61.run i) ≃ q53 (q61.run i)) (q63 : Rep q61.stage p q62) => have q80 := (fun (q64 : ShelfModel.Sample → ℕ) (q65 : Rep q61.stage n q64) =>
                                                           have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q64 (@Transfer.Prog.models_empty q61.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q4 _ J _ (fun i => q51 (q61.run i)) q66 (Rep.reidx q52 q61) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q53 (q61.run i)) q67
                                                           (Rep.reidx q54 q61) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2 ≃ ρ.2) q18 _ p _ q62 q68 q63 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                           Fin ρ.2) _ _ q66 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q64 i)) (@Transfer.Prog.models_empty q61.stage) q70 :);
                                                           have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop J) _ (fun i => q51 (q61.run i) × Bool) q71 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                           (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q52 q61))
                                                           (@Transfer.tr_std _ Type Bool))) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                                           (Trail n J) _ (fun i => Fin (q64 i) → q51 (q61.run i) × Bool) q71 q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q74 :);
                                                           have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q33 _ (fun i => Fin (q64 i) × (Fin (q64 i) → q51 (q61.run i) × Bool)) (@Transfer.Prog.models_empty q61.stage) q75 :);
                                                           have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q53 (q61.run i) ≃ q53 (q61.run i)) q76 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                           (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q54 q61))
                                                           (Rep.reidx q54 q61))) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :); have q79 := (@Transfer.Prog.fits q61.stage
                                                           ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (ρ.1.2 → ρ.2 ≃ ρ.2)) (fun ρ => Fin ρ.1.1.1.2 × (Fin ρ.1.1.1.2 → ρ.1.1.2 × Bool) → Equiv.Perm ρ.1.2) (fun ρ z => follow
                                                           (stepK ρ.2) z.2 z.1.val) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 ≃ ρ.2) q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type)
                                                           (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) I) p) (Net I q33)
                                                           (fun i => ⟨⟨⟨⟨PUnit.unit, q64 i⟩, q51 (q61.run i)⟩, q53 (q61.run i)⟩, q62 i⟩) q69 q78 :); (Transfer.doneBase q61.stage _ q79 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                           (@Transfer.tr_std q61.stage Type ℕ) q80 :) :); (Transfer.discharge _ _ q18 _ _ q60 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 (Type 1) Type) q83 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 (Type 1) Type) q85 :)
                                                         let q89 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q33) (HPerm I)
                                                         let q107 := Net I (Hop J)
                                                         let q128 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (Hop J)) n
                                                         have q141 := fun (q93 : ShelfModel.Stage) => have q139 := (fun (q94 : ShelfModel.Sample → Type) (q95 : Rep q93 (Hop J) q94) => have q98 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q4 _ (Hop J) _ q94 (@Transfer.Prog.models_empty q93) q95 :); have q137 := (fun (q96 : ShelfModel.Sample → Type) (q97 : Rep q93 I q96) =>
                                                           have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q96 (@Transfer.Prog.models_empty q93) q97 :); have q100 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q4 _ I _ q96 q99 q97 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                                           (HPerm I) _ (fun i => q96 i ≃ q96 i) q98 q101 :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q102 :); have q136 := (fun (q104 : Reidx q93)
                                                           (q105 : (i : ShelfModel.Sample) → q94 (q104.run i) → q96 (q104.run i) ≃ q96 (q104.run i)) (q106 : Rep q104.stage (stay p) q105) => have q134 := (fun (q108 : ShelfModel.Sample → ℕ)
                                                           (q109 : Rep q104.stage n q108) => have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q108 (@Transfer.Prog.models_empty q104.stage) q109 :);
                                                           have q111 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q108 i))
                                                           (@Transfer.Prog.models_empty q104.stage) q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop J) _ (fun i => q94 (q104.run i)) q112 (Rep.reidx q95 q104) :);
                                                           have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q113 :); have q132 := (fun (q115 : Reidx q104.stage) (q116 : (i : ShelfModel.Sample) → Fin (q108
                                                           (q115.run i)) → q94 (q104.run (q115.run i))) (q117 : Rep q115.stage x q116) => have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q96 (q104.run
                                                           (q115.run i))) (@Transfer.Prog.models_empty q115.stage) (Rep.reidx (Rep.reidx q97 q104) q115) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop J) _ (fun i =>
                                                           q94 (q104.run (q115.run i))) q120 (Rep.reidx (Rep.reidx q95 q104) q115) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q108 (q115.run i)) q121
                                                           (Rep.reidx q109 q115) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q107 _ (stay p) _ (fun i => q105 (q115.run i)) q122
                                                           (@Rep.reidx _ q107 _ _ q105 q106 q115) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (Deck n (Hop J)) _ x _ q116 q123 q117 :);
                                                           have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q96 (q104.run (q115.run i))) q120 (Rep.reidx (Rep.reidx q97 q104) q115) :);
                                                           have q127 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q126 :); have q130 := (fun (q118 : ShelfModel.Sample → ℕ) (q119 : Rep q115.stage (hval i) q118) =>
                                                           have q125 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ q118 q124 q119 :); have q129 := (@Transfer.Prog.fits q115.stage
                                                           ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ =>
                                                           follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ)
                                                           (fixed ℕ) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (Deck n (Hop J)) (Transfer.Prog.push
                                                           ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q107 q128 (stay p)) x) (hval i)) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q96 (q104.run
                                                           (q115.run i))⟩, q94 (q104.run (q115.run i))⟩, q108 (q115.run i)⟩, q105 (q115.run i)⟩, q116 i⟩, q118 i⟩) q125 q127 :); (Transfer.doneBase q115.stage _ q129 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q115.stage Type ℕ) q130 :) :); (Transfer.discharge _ _ (Deck n (Hop J)) _ _ q114 q132 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                           (@Transfer.tr_std q104.stage Type ℕ) q134 :) :); (Transfer.discharge _ _ q107 _ _ q103 q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q93
                                                           (Type 1) Type) q137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q93 (Type 1) Type) q139 :)
                                                         have q168 := fun (q142 : ShelfModel.Stage) => have q166 := (fun (q143 : ShelfModel.Sample → Type) (q144 : Rep q142 J q143) => have q147 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q4 _ J _ q143 (@Transfer.Prog.models_empty q142) q144 :); have q164 := (fun (q145 : ShelfModel.Sample → Type) (q146 : Rep q142 I q145) =>
                                                           have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q145 (@Transfer.Prog.models_empty q142) q146 :); have q149 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q4 _ I _ q145 q148 q146 :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                                           (HPerm I) _ (fun i => q145 i ≃ q145 i) q147 q150 :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q151 :); have q163 := (fun (q153 : Reidx q142)
                                                           (q154 : (i : ShelfModel.Sample) → q143 (q153.run i) → q145 (q153.run i) ≃ q145 (q153.run i)) (q155 : Rep q153.stage p q154) => have q156 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q4 _ I _ (fun i => q145 (q153.run i)) (@Transfer.Prog.models_empty q153.stage) (Rep.reidx q146 q153) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _
                                                           (fun i => q143 (q153.run i)) q156 (Rep.reidx q144 q153) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.1.2 ≃ ρ.1.2) q18 _ p _ q154 q157 q155 :);
                                                           have q159 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop J) _ (fun i => q143 (q153.run i) × Bool) (@Transfer.Prog.models_empty q153.stage)
                                                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q153.stage)
                                                           (Rep.reidx q144 q153)) (@Transfer.tr_std _ Type Bool))) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q145 (q153.run i) ≃ q145
                                                           (q153.run i)) q159 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ q156 (Rep.reidx q146 q153))) :); have q161 := (Transfer.Prog.rep_readType _
                                                           (fun ρ => ρ.1.2 → ρ.2) _ _ q160 :); have q162 := (@Transfer.Prog.fits q153.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.1.2 ≃ ρ.1.2)) (fun ρ =>
                                                           ρ.1.2 × Bool → Equiv.Perm ρ.1.1.2) (fun ρ => stepK ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ρ.1.2 ≃ ρ.1.2) q18 (Transfer.Prog.push
                                                           ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J) p) q107 (fun i => ⟨⟨⟨PUnit.unit, q145 (q153.run i)⟩, q143
                                                           (q153.run i)⟩, q154 i⟩) q158 q161 :); (Transfer.doneBase q153.stage _ q162 :) :); (Transfer.discharge _ _ q18 _ _ q152 q163 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                           (@Transfer.tr_std q142 (Type 1) Type) q164 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q142 (Type 1) Type) q166 :)
                                                         have q192 := fun (q1 : ShelfModel.Stage) => have q190 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 q10 q3 :); have q12 := (Transfer.Prog.rep_readType _
                                                           (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :); have q188 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) => have q186 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 J q7) =>
                                                           have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _
                                                           (fun i => q2 i ≃ q2 i) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q185 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q7
                                                           (q15.run i) → q2 (q15.run i) ≃ q2 (q15.run i)) (q17 : Rep q15.stage p q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q15.run i))
                                                           (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q6 q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q184 := (fun (q21 : Reidx q15.stage)
                                                           (q22 : (i : ShelfModel.Sample) → Fin (q5 (q15.run (q21.run i)))) (q23 : Rep q21.stage i q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i =>
                                                           Fin (q5 (q15.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _
                                                           (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q6 q15) q21))) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q15.run
                                                           (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q8 q15) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q25
                                                           (@Transfer.tr_std q21.stage Type Bool) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                                           (Hop J) _ (fun i => q7 (q15.run (q21.run i)) × Bool) q24 q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q183 := (fun
                                                           (q30 : Reidx q21.stage) (q31 : (i : ShelfModel.Sample) → Fin (q5 (q15.run (q21.run (q30.run i)))) → q7 (q15.run (q21.run (q30.run i))) × Bool) (q32 : Rep q30.stage x q31) =>
                                                           have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q15.run (q21.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx
                                                           (Rep.reidx q6 q15) q21) q30) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _
                                                           (fun i => Fin (q5 (q15.run (q21.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7
                                                           (q15.run (q21.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q15) q21) q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q4 _ Bit _ (fun i => Bool) q38 (@Transfer.tr_std q30.stage Type Bool) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q39 :);
                                                           have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop J) _ (fun i => q7 (q15.run (q21.run (q30.run i))) × Bool) q37 q40 :); have q42 := (Transfer.Prog.rep_readType _
                                                           (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Trail n J) _ (fun i => Fin (q5 (q15.run (q21.run (q30.run i)))) → q7 (q15.run
                                                           (q21.run (q30.run i))) × Bool) q37 q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q4 _ q33 _ (fun i => Fin (q5 (q15.run (q21.run (q30.run i)))) × (Fin (q5 (q15.run (q21.run (q30.run i)))) → q7 (q15.run (q21.run (q30.run i))) × Bool))
                                                           (@Transfer.Prog.models_empty q30.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q15.run (q21.run (q30.run i))))
                                                           (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q21) q30) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2
                                                           (q15.run (q21.run (q30.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q21) q30) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q47 :);
                                                           have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q2 (q15.run (q21.run (q30.run i))) ≃ q2 (q15.run (q21.run (q30.run i)))) q45 q48 :);
                                                           have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q87) _ (@Transfer.Prog.models_push _ _ _ q18 _ p _ _ (@Transfer.Prog.models_push _ _ _ q4 _ I _ _
                                                           (@Transfer.Prog.models_push _ _ _ q4 _ J _ _ q35 (Rep.reidx (Rep.reidx (Rep.reidx q8 q15) q21) q30)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q21) q30)) (@Rep.reidx _ q18 _ p _
                                                           (@Rep.reidx _ q18 _ p q16 q17 q21) q30)) :); have q90 := (@Transfer.Prog.models_push q30.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q33 (HPerm I)) q89
                                                           (stroll n p) (fun i => ⟨⟨PUnit.unit, Fin (q5 (q15.run (q21.run (q30.run i)))) × (Fin (q5 (q15.run (q21.run (q30.run i)))) → q7 (q15.run (q21.run (q30.run i))) × Bool)⟩, q2 (q15.run
                                                           (q21.run (q30.run i))) ≃ q2 (q15.run (q21.run (q30.run i)))⟩) (fun i z => follow (stepK (q16 (q21.run (q30.run i)))) z.2 z.1.val) q49 q88 :);
                                                           have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (HFin n) (Trail n J) i x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q31
                                                           (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q43 (@Rep.reidx _ _ _ i q22 q23 q30)) q32) :); have q92 := (@Transfer.Prog.models_push q30.stage
                                                           ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q33
                                                           (HPerm I)) q89 (stroll n p)) (ipair i x) (fun i => ⟨⟨⟨PUnit.unit, Fin (q5 (q15.run (q21.run (q30.run i)))) × (Fin (q5 (q15.run (q21.run (q30.run i)))) → q7 (q15.run (q21.run
                                                           (q30.run i))) × Bool)⟩, q2 (q15.run (q21.run (q30.run i))) ≃ q2 (q15.run (q21.run (q30.run i)))⟩, fun z => follow (stepK (q16 (q21.run (q30.run i)))) z.2 z.1.val⟩) (fun i => (q22
                                                           (q30.run i), q31 i)) q90 q91 :); have q169 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q168) _ (@Transfer.Prog.models_push _ _ _ q18 _ p _ _
                                                           (@Transfer.Prog.models_push _ _ _ q4 _ J _ _ q46 (Rep.reidx (Rep.reidx (Rep.reidx q8 q15) q21) q30)) (@Rep.reidx _ q18 _ p _ (@Rep.reidx _ q18 _ p q16 q17 q21) q30)) :);
                                                           have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop J) _ (fun i => q7 (q15.run (q21.run (q30.run i))) × Bool) q46 q40 :); have q171 := (Transfer.Prog.models_push _
                                                           (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q15.run (q21.run (q30.run i)))) q170 (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q21) q30) :);
                                                           have q172 := (@Transfer.Prog.models_push q30.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q107 q128 (stay p) (fun i =>
                                                           ⟨⟨⟨PUnit.unit, q2 (q15.run (q21.run (q30.run i)))⟩, q7 (q15.run (q21.run (q30.run i))) × Bool⟩, q5 (q15.run (q21.run (q30.run i)))⟩) (fun i => stepK (q16 (q21.run
                                                           (q30.run i)))) q171 q169 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (Deck n (Hop J)) _ x _ q31 q172 q32 :);
                                                           have q174 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q35 (@Rep.reidx _ _ _ i q22 q23 q30)) :);
                                                           have q175 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q22 (q30.run i)).val) q173 q174 :); have q176 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (Transfer.doneClose _ _ q141) _ q175 :); have q177 := (Transfer.tr_eq _ _ (ieval (stroll n p) (ipair i x)) (walk p x (hval i)) _ _
                                                           (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q92) q176 :); have q181 := (fun (q178 : ShelfModel.Sample) => let q179 := (q15.run (q21.run (q30.run q178)) :); (@q0 (q2 q179) (q5 q179)
                                                           (q7 q179) (q16 (q21.run (q30.run q178))) (q22 (q30.run q178)) (q31 q178) :) :); (Transfer.doneBase q30.stage _ (Transfer.finish _ _ q177 q181) :) :); (Transfer.discharge _ _
                                                           (Trail n J) _ _ q29 q183 :) :); (Transfer.discharge _ _ (HFin n) _ _ q20 q184 :) :); (Transfer.discharge _ _ q18 _ _ q14 q185 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                           (@Transfer.tr_std q1 (Type 1) Type) q186 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q188 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q190 :)
                                                         exact Transfer.doneClose _ _ q192); clear I J n stroll_apply p i x; intro I n J p i x); rfl

set_option maxHeartbeats 4000000 in
theorem Wind.range_gap {p : Net I J} {Y : ℕˢ → D → I → V.Flag}
    (w : Wind p Y n)
    [G.Small (HFin n)] [Nonempty (HFin n)] [Testable (Trail n J)] :
    ravg (fun t : HFin n => ravg fun d => gap (Y (hval t) d) (Y 0 d)) ≤
      ravg (fun d => edge (stroll n p) (Y 0 d)) := by
  have ly : Legal Y := w.lic
  simp_rw [gap_comm _ (Y 0 _)]
  simp only [gap,edge]
  conv_rhs =>
    arg 1; ext d
    rw [ravg_pair (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto I J_1)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => instHFiniteOfTestable))
                              (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_2 r x_1 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (legal_auto V J_2)) (Plot.app (Plot.app (Plot.app
      (ly J_2) (legal_auto 0 J_2)) (legal_auto d J_2)) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (ly J_2) (legal_auto 0 J_2)) (legal_auto d J_2)) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_2) (Plot.app (legal_ieval_const (stroll n p) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))) ‹Plot x_1›)))))) _]
    simp only [stroll_apply]
  rw [ravg_swap (hf := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2) (legal_auto (Trail n J) J_2)) (plot_proof fun i => ‹Testable (Trail n J)›))
                            (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => instNonemptyElArr)) (plot_fun fun J_3 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_3) (legal_auto I J_3))
    (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_4 r_2 x_3 a => Plot.app (Scale.legal_pow 2 J_4) (Plot.app (Plot.app (Plot.app
    (Flag.legal_d J_4) (legal_auto V J_4)) (Plot.app (Plot.app (Plot.app (ly J_4) (legal_auto 0 J_4)) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
    (legal_ieval_const r_2 J_4) (plot_id J_4)))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (ly J_4) (legal_auto 0 J_4)) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4)
    (Plot.app (legal_ieval_const r_2 J_4) (plot_id J_4)))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_4) (Transfer.Prog.plot_read
    ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2))
    (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ)
    (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Hop J)) n) (stay p)) J_4) (Plot.app
    (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (plot_id J_4)))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
    Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J_4) (Plot.app
    (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (plot_id J_4))))))))) ‹Plot x_3›))))))) (I:=D) _]
  (suffices q0 : ∀ (i : NSA.Obj.El (HFin n)), @LE.le (Scale.R G) _ (ravg fun d => ravg fun i_1 => Flag.d (Y 0 d i_1) (Y (hval i) d i_1) ^ 2) (@ravg G D _ _ (fun (x23 : NSA.Obj.El D) => @ravg G (Trail n J) instHFiniteOfTestable _ (fun j =>
     ravg fun i_1 => Flag.d (Y 0 x23 i_1) (Y 0 x23 (HEquiv.eval (walk p j (hval i)) i_1)) ^ 2))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5 qi6 qi7 qi8
      let q4 : (Space.{1}) := internalSpace Dyn
      let q5 := GermKit.U.standard Type
      have q41 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
      let q49 := Space.witness q4
      have q52 := @instHFiniteOfTestable _ qi2
      have q54 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin n)) (q3 : Plot q2) => have q6 := (Plot.app (@legal_ravg.{0} G q1) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) D q1) :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ q6
        (fun (q7 : NSA.Obj.El q1.obj) => qi4) (plot_proof (fun (q7 : NSA.Obj.El q1.obj) => qi4)) :); have q10 := (fun (q9 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi4 :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ q8 q10
        (plot_proof q10) :); have q13 := (plot_proof (fun (q12 : NSA.Obj.El q1.obj) => qi5) :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q11 (fun (q12 : NSA.Obj.El q1.obj) => qi5) q13 :); have q51 := (fun (q15 : Probe) (q16 : NSA.Obj.El
        (Arr q15.obj q1.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El D) (q18 : Plot q17) => have q19 := (Plot.app (@legal_ravg.{0} G q15) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q15) :); have q21 := (plot_proof (fun
        (q20 : NSA.Obj.El q15.obj) => qi2) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ q19 (fun (q20 : NSA.Obj.El q15.obj) => qi2) q21 :); have q24 := (fun (q23 : NSA.Obj.El q15.obj) => @instHFiniteOfTestable _ qi2 :);
        have q25 := (@Plot.app _ _ _ _ _ _ _ _ q22 q24 (plot_proof q24) :); have q27 := (plot_proof (fun (q26 : NSA.Obj.El q15.obj) => qi3) :); have q28 := (@Plot.app _ _ _ _ _ _ _ _ q25 (fun (q26 : NSA.Obj.El q15.obj) => qi3) q27 :);
        have q48 := (fun (q29 : Probe) (q30 : NSA.Obj.El (Arr q29.obj q15.obj)) (q31 : NSA.Obj.El q29.obj → NSA.Obj.El I) (q32 : Plot q31) => have q33 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q29 :); have q34 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (fixed ℕ)) 0 q29 :); have q35 := (Plot.app (@legal_ieval_const q29.obj q15.obj q30 q29) (plot_id q29) :); have q36 := (Plot.app (Plot.app (ly q29) q34) (Plot.app (Plot.asLegal q18 q29) q35) :);
        have q37 := (Plot.app (Plot.app (@Flag.legal_d G kx C q29) q33) (Plot.app q36 q32) :); have q40 := (fun (q38 : NSA.Obj.El q29.obj) => @hval._proof_1 n (q2 (ieval q16 (ieval q30 q38))) :); have q42 := (@legal_auto _ _ _ q41
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q29 :); have q43 := (Plot.app (@legal_ieval_const q15.obj q1.obj q16 q29) q35 :); have q44 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q42 (Plot.app
        (Plot.asLegal q3 q29) q43) :); have q45 := (@Plot.app _ _ _ _ _ _ _ _ (ly q29) (fun i => hval (q2 (ieval q16 (ieval q30 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q44) :); have q46 := (Plot.app q45 (Plot.app
        (Plot.asLegal q18 q29) q35) :); (Plot.app (@Scale.legal_pow G 2 q29) (Plot.app q37 (Plot.app q46 q32)) :) :); have q50 := (@plot_fun q15 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q49 (fun i => instLawElInternalSpaceDyn I)
        (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (Y 0 (q17 i) i_1) (Y (hval (q2 (ieval q16 i))) (q17 i) i_1) ^ 2) q48 :); (Plot.app q28 q50 :) :); have q53 := (@plot_fun q1 (fun i => NSA.Obj.El D)
        (fun i x => Scale.R G) q4 q49 (fun i => instLawElInternalSpaceDyn D) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i d => ravg fun i_1 => Flag.d (Y 0 d i_1) (Y (hval (q2 i)) d i_1) ^ 2) q51 :); (Plot.app q14 q53 :)
      have q55 := @instHFiniteOfTestable _ qi4
      have q56 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q49 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun d => ravg fun i_1 => Flag.d (Y 0 d i_1) (Y
        (hval i) d i_1) ^ 2) q54
      have q57 := instHFiniteHFin n
      let q58 := HDist.measure (HDist.unif (HFin n))
      have q59 := @HMeasure.slim_of_testable _ q58 (@Scale.Small.testable _ _ qi6)
      have q60 := @instModMassMeasure (HFin n) G (HDist.unif (HFin n))
      have q61 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) ravg (instSummatorRElReval q58) (fun i => ravg fun d => ravg fun i_1 => Flag.d (Y 0 d i_1) (Y (hval i) d i_1) ^ 2) q56
      have q87 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      have q88 := @instNonemptyElArr (HFin n) _ (@instNonemptyElProdObj _ _ qi1 q87)
      have q118 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q156 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) (Hop J)) n) (stay p)
      have q190 := @instHFiniteOfTestable _ qi8
      have q192 := fun (q62 : Probe) (q63 : NSA.Obj.El q62.obj → NSA.Obj.El (HFin n)) (q64 : Plot q63) => have q65 := (Plot.app (@legal_ravg.{0} G q62) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) D q62) :); have q67 := (plot_proof (fun
        (q66 : NSA.Obj.El q62.obj) => qi4) :); have q68 := (@Plot.app _ _ _ _ _ _ _ _ q65 (fun (q66 : NSA.Obj.El q62.obj) => qi4) q67 :); have q70 := (plot_proof (fun (q69 : NSA.Obj.El q62.obj) => q55) :);
        have q71 := (@Plot.app _ _ _ _ _ _ _ _ q68 (fun (q69 : NSA.Obj.El q62.obj) => q55) q70 :); have q73 := (plot_proof (fun (q72 : NSA.Obj.El q62.obj) => qi5) :); have q74 := (@Plot.app _ _ _ _ _ _ _ _ q71 (fun
        (q72 : NSA.Obj.El q62.obj) => qi5) q73 :); have q189 := (fun (q75 : Probe) (q76 : NSA.Obj.El (Arr q75.obj q62.obj)) (q77 : NSA.Obj.El q75.obj → NSA.Obj.El D) (q78 : Plot q77) => have q79 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5)
        (Trail n J) q75 :); have q81 := (plot_proof (fun (q80 : NSA.Obj.El q75.obj) => qi8) :); have q82 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q75) q79) (fun (q80 : NSA.Obj.El q75.obj) => qi8) q81 :); have q84 := (fun
        (q83 : NSA.Obj.El q75.obj) => @instHFiniteOfTestable _ qi8 :); have q85 := (@Plot.app _ _ _ _ _ _ _ _ q82 q84 (plot_proof q84) :); have q89 := (plot_proof (fun (q86 : NSA.Obj.El q75.obj) => q88) :);
        have q90 := (@Plot.app _ _ _ _ _ _ _ _ q85 (fun (q86 : NSA.Obj.El q75.obj) => q88) q89 :); have q187 := (fun (q91 : Probe) (q92 : NSA.Obj.El (Arr q91.obj q75.obj)) (q93 : NSA.Obj.El q91.obj → NSA.Obj.El (Trail n J))
        (q94 : Plot q93) => have q95 := (Plot.app (@legal_ravg.{0} G q91) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q91) :); have q97 := (plot_proof (fun (q96 : NSA.Obj.El q91.obj) => qi2) :); have q98 := (@Plot.app _ _ _ _ _ _ _ _ q95
        (fun (q96 : NSA.Obj.El q91.obj) => qi2) q97 :); have q100 := (plot_proof (fun (q99 : NSA.Obj.El q91.obj) => q52) :); have q101 := (@Plot.app _ _ _ _ _ _ _ _ q98 (fun (q99 : NSA.Obj.El q91.obj) => q52) q100 :);
        have q103 := (plot_proof (fun (q102 : NSA.Obj.El q91.obj) => qi3) :); have q104 := (@Plot.app _ _ _ _ _ _ _ _ q101 (fun (q102 : NSA.Obj.El q91.obj) => qi3) q103 :); have q185 := (fun (q105 : Probe) (q106 : NSA.Obj.El
        (Arr q105.obj q91.obj)) (q107 : NSA.Obj.El q105.obj → NSA.Obj.El I) (q108 : Plot q107) => have q109 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q105 :); have q110 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) 0 q105 :); have q111 := (Plot.app (@legal_ieval_const q105.obj q91.obj q106 q105) (plot_id q105) :); have q112 := (Plot.app (@legal_ieval_const q91.obj q75.obj q92 q105) q111 :); have q113 := (Plot.app (Plot.app
        (ly q105) q110) (Plot.app (Plot.asLegal q78 q105) q112) :); have q114 := (Plot.app (Plot.app (@Flag.legal_d G kx C q105) q109) (Plot.app q113 q108) :); have q117 := (fun (q115 : NSA.Obj.El q105.obj) => @HEquiv.eval._proof_1 I I
        (walk p (q93 (ieval q106 q115)) (hval (q63 (ieval q76 (ieval q92 (ieval q106 q115)))))) (q107 q115) :); have q119 := (@legal_auto _ _ _ q118 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) I) q105 :); have q171 := (fun (q120 : NSA.Obj.El q105.obj) => let q147 := (hval (q63 (ieval q76 (ieval q92 (ieval q106 q120)))) :); have q170 := (fun
        (q121 : ShelfModel.Stage) => have q168 := (fun (q122 : ShelfModel.Sample → Type) (q123 : Rep q121 (Hop J) q122) => have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Hop J) _ q122
        (@Transfer.Prog.models_empty q121) q123 :); have q166 := (fun (q124 : ShelfModel.Sample → Type) (q125 : Rep q121 I q124) => have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ q124
        (@Transfer.Prog.models_empty q121) q125 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ q124 q127 q125 :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q128 :);
        have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (HPerm I) _ (fun i => q124 i ≃ q124 i) q126 q129 :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q130 :); have q164 := (fun (q132 : Reidx q121)
        (q133 : (i : ShelfModel.Sample) → q122 (q132.run i) → q124 (q132.run i) ≃ q124 (q132.run i)) (q134 : Rep q132.stage (stay p) q133) => have q162 := (fun (q135 : ShelfModel.Sample → ℕ) (q136 : Rep q132.stage n q135) =>
        have q137 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q135 (@Transfer.Prog.models_empty q132.stage) q136 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q137 :);
        have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (HFin n) _ (fun i => Fin (q135 i)) (@Transfer.Prog.models_empty q132.stage) q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Hop J) _ (fun i =>
        q122 (q132.run i)) q139 (Rep.reidx q123 q132) :); have q141 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q140 :); have q160 := (fun (q142 : Reidx q132.stage) (q143 : (i : ShelfModel.Sample) → Fin (q135
        (q142.run i)) → q122 (q132.run (q142.run i))) (q144 : Rep q142.stage (q93 (ieval q106 q120)) q143) => have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ (fun i => q124 (q132.run (q142.run i)))
        (@Transfer.Prog.models_empty q142.stage) (Rep.reidx (Rep.reidx q125 q132) q142) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Hop J) _ (fun i => q122 (q132.run (q142.run i))) q148 (Rep.reidx
        (Rep.reidx q123 q132) q142) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q135 (q142.run i)) q149 (Rep.reidx q136 q142) :); have q151 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) _ (stay p) _ (fun i => q133 (q142.run i)) q150 (@Rep.reidx _ _ _ _ q133 q134 q142) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (Deck n (Hop J)) _ (q93
        (ieval q106 q120)) _ q143 q151 q144 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ (fun i => q124 (q132.run (q142.run i))) q148 (Rep.reidx (Rep.reidx q125 q132) q142) :);
        have q155 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q154 :); have q158 := (fun (q145 : ShelfModel.Sample → ℕ) (q146 : Rep q142.stage q147 q145) => have q153 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q147 _ q145 q152 q146 :); have q157 := (@Transfer.Prog.fits q142.stage ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ =>
        Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (Deck n (Hop J)) q156 (q93 (ieval q106 q120))) q147) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q124
        (q132.run (q142.run i))⟩, q122 (q132.run (q142.run i))⟩, q135 (q142.run i)⟩, q133 (q142.run i)⟩, q143 i⟩, q145 i⟩) q153 q155 :); (Transfer.doneBase q142.stage _ q157 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q142.stage Type ℕ) q158 :) :); (Transfer.discharge _ _ (Deck n (Hop J)) _ _ q141 q160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q132.stage Type ℕ) q162 :) :); (Transfer.discharge _ _ (Net I
        (Hop J)) _ _ q131 q164 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q121 (Type 1) Type) q166 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q121 (Type 1) Type) q168 :) :);
        (Transfer.doneClose _ _ q170 :) :); have q172 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) q156 q105 :); have q173 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q172 (Plot.app (Plot.asLegal q94 q105) q111) :);
        have q176 := (fun (q174 : NSA.Obj.El q105.obj) => @hval._proof_1 n (q63 (ieval q76 (ieval q92 (ieval q106 q174)))) :); have q177 := (@legal_auto _ _ _ q41 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty n) q105 :); have q178 := (Plot.app (@legal_ieval_const q75.obj q62.obj q76 q105) q112 :); have q179 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q177 (Plot.app (Plot.asLegal q64 q105) q178) :);
        have q180 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q63 (ieval q76 (ieval q92 (ieval q106 i))))) q173 (@Transfer.Prog.plot_read _ _ _ _ _ _ q176 q179) :); have q181 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ (fun i => walk p (q93 (ieval q106 i)) (hval (q63 (ieval q76 (ieval q92 (ieval q106 i)))))) q119 (@Transfer.Prog.plot_read _ _ _ _ _ _ q171 q180) :); have q182 := (Transfer.Prog.plot_push _ (fun ρ =>
        ρ.1.1.2) q181 q108 :); have q183 := (@Plot.app _ _ _ _ _ _ _ _ q113 (fun i => HEquiv.eval (walk p (q93 (ieval q106 i)) (hval (q63 (ieval q76 (ieval q92 (ieval q106 i)))))) (q107 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q117 q182) :); (Plot.app (@Scale.legal_pow G 2 q105) (Plot.app q114 q183) :) :); have q186 := (@plot_fun q91 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q49 (fun i =>
        instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (Y 0 (q77 (ieval q92 i)) i_1) (Y 0 (q77 (ieval q92 i)) (HEquiv.eval (walk p (q93 i) (hval (q63 (ieval q76
        (ieval q92 i))))) i_1)) ^ 2) q185 :); (Plot.app q104 q186 :) :); have q188 := (@plot_fun q75 (fun i => NSA.Obj.El (Trail n J)) (fun i x => Scale.R G) q4 q49 (fun i => instLawElInternalSpaceDyn (Trail n J)) (fun i x =>
        Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => ravg fun i_1 => Flag.d (Y 0 (q77 i) i_1) (Y 0 (q77 i) (HEquiv.eval (walk p j (hval (q63 (ieval q76 i)))) i_1)) ^ 2) q187 :); (Plot.app q90 q188 :) :); have q191 := (@plot_fun q62
        (fun i => NSA.Obj.El D) (fun i x => Scale.R G) q4 q49 (fun i => instLawElInternalSpaceDyn D) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El q62.obj) (i_1 : NSA.Obj.El D) => ravg fun (j : NSA.Obj.El
        (Trail n J)) => ravg fun (i_2 : NSA.Obj.El I) => Flag.d (Y (OfNat.ofNat (nat_lit 0)) i_1 i_2) (Y (OfNat.ofNat (nat_lit 0)) i_1 (HEquiv.eval (walk p j (hval (q63 i))) i_2)) ^ OfNat.ofNat (nat_lit 2)) q189 :); (Plot.app q74 q191 :)
      have q193 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q49 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El (HFin n)) => ravg fun (i_1 : NSA.Obj.El D) => ravg
        fun (j : NSA.Obj.El (Trail n J)) => ravg fun (i_2 : NSA.Obj.El I) => Flag.d (Y (OfNat.ofNat (nat_lit 0)) i_1 i_2) (Y (OfNat.ofNat (nat_lit 0)) i_1 (HEquiv.eval (walk p j (hval i)) i_2)) ^ OfNat.ofNat (nat_lit 2)) q192
      have q194 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) ravg (instSummatorRElReval q58) (fun (i : NSA.Obj.El (HFin n)) => ravg fun (i_1 : NSA.Obj.El D) => ravg fun (j : NSA.Obj.El (Trail n J)) => ravg fun
        (i_2 : NSA.Obj.El I) => Flag.d (Y (OfNat.ofNat (nat_lit 0)) i_1 i_2) (Y (OfNat.ofNat (nat_lit 0)) i_1 (HEquiv.eval (walk p j (hval i)) i_2)) ^ OfNat.ofNat (nat_lit 2)) q193
      have q195 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q59 q60 _ (@instSupportSupp (HFin n) q58)
      have q196 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q61 q194 True.intro q0)); intro t
  rw [ravg_swap (hf := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (ly J_1)
    (legal_auto 0 J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (ly J_1) (legal_auto (hval t) J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1)
    (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) _]
  conv_rhs =>
    arg 1; ext d; rw [ravg_swap (hf := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (legal_auto V J_2)) (Plot.app (Plot.app
      (Plot.app (ly J_2) (legal_auto 0 J_2)) (legal_auto d J_2)) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (ly J_2) (legal_auto 0 J_2)) (legal_auto d J_2)) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_2) (Transfer.Prog.plot_read ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ =>
      Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ)
      (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ =>
      ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Hop J)) n) (stay p)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) (legal_auto
      (hval t) J_2)))) ‹Plot x_1›))))) _]
  rw [ravg_swap (hf := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2) (legal_auto (Trail n J) J_2)) (plot_proof fun i => ‹Testable (Trail n J)›))
                            (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => instNonemptyElArr)) (plot_fun fun J_3 r_1 x_2 a => Plot.app (Scale.legal_pow 2 J_3) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_3)
    (legal_auto V J_3)) (Plot.app (Plot.app (Plot.app (ly J_3) (legal_auto 0 J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) (Plot.app
    (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (ly J_3) (legal_auto 0 J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
    (legal_ieval_const r_1 J_3) (plot_id J_3))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_3) (Transfer.Prog.plot_read
    ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2))
    (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ)
    (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Hop J)) n) (stay p)) J_3) ‹Plot x_2›)
    (legal_auto (hval t) J_3)))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))))))) (I:=D) _]
  (suffices q0 : ∀ (i : NSA.Obj.El I), @LE.le (Scale.R G) _ (ravg fun i_1 => Flag.d (Y 0 i_1 i) (Y (hval t) i_1 i) ^ 2) (@ravg G D _ _ (fun (x24 : NSA.Obj.El D) => @ravg G (Trail n J) instHFiniteOfTestable _ (fun i_1 => Flag.d (Y 0 x24 i)
     (Y 0 x24 (HEquiv.eval (walk p i_1 (hval t)) i)) ^ 2))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5 _ _ qi6
      let q4 : (Space.{1}) := internalSpace Dyn
      let q5 := GermKit.U.standard Type
      let q28 := Space.witness q4
      have q30 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q6 := (Plot.app (@legal_ravg.{0} G q1) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) D q1) :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ q6 (fun
        (q7 : NSA.Obj.El q1.obj) => qi4) (plot_proof (fun (q7 : NSA.Obj.El q1.obj) => qi4)) :); have q10 := (fun (q9 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi4 :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ q8 q10 (plot_proof q10) :);
        have q13 := (plot_proof (fun (q12 : NSA.Obj.El q1.obj) => qi5) :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q11 (fun (q12 : NSA.Obj.El q1.obj) => qi5) q13 :); have q27 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q1.obj))
        (q17 : NSA.Obj.El q15.obj → NSA.Obj.El D) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q15 :); have q20 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q15 :); have q21 := (Plot.app
        (@legal_ieval_const q15.obj q1.obj q16 q15) (plot_id q15) :); have q22 := (Plot.app (Plot.app (Plot.app (ly q15) q20) q18) (Plot.app (Plot.asLegal q3 q15) q21) :); have q23 := (Plot.app (Plot.app
        (@Flag.legal_d G kx C q15) q19) q22 :); have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval t) q15 :); have q25 := (Plot.app (Plot.app (Plot.app (ly q15) q24) q18) (Plot.app (Plot.asLegal q3 q15) q21) :); (Plot.app
        (@Scale.legal_pow G 2 q15) (Plot.app q23 q25) :) :); have q29 := (@plot_fun q1 (fun i => NSA.Obj.El D) (fun i x => Scale.R G) q4 q28 (fun i => instLawElInternalSpaceDyn D) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
        (fun i i_1 => Flag.d (Y 0 i_1 (q2 i)) (Y (hval t) i_1 (q2 i)) ^ 2) q27 :); (Plot.app q14 q29 :)
      have q31 := @instHFiniteOfTestable _ qi4
      have q32 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q28 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (Y 0 i_1 i) (Y (hval t) i_1 i) ^ 2) q30
      have q33 := @instHFiniteOfTestable _ qi2
      let q34 := HDist.measure (HDist.unif I)
      have q35 := @HMeasure.slim_of_testable _ q34 qi2
      have q36 := @instModMassMeasure I G (HDist.unif I)
      have q37 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q34) (fun i => ravg fun i_1 => Flag.d (Y 0 i_1 i) (Y (hval t) i_1 i) ^ 2) q32
      have q63 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      have q64 := @instNonemptyElArr (HFin n) _ (@instNonemptyElProdObj _ _ qi1 q63)
      have q81 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q118 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) (Hop J)) n) (stay p)
      have q145 := @instHFiniteOfTestable _ qi6
      have q147 := fun (q38 : Probe) (q39 : NSA.Obj.El q38.obj → NSA.Obj.El I) (q40 : Plot q39) => have q41 := (Plot.app (@legal_ravg.{0} G q38) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) D q38) :); have q43 := (plot_proof (fun
        (q42 : NSA.Obj.El q38.obj) => qi4) :); have q44 := (@Plot.app _ _ _ _ _ _ _ _ q41 (fun (q42 : NSA.Obj.El q38.obj) => qi4) q43 :); have q46 := (plot_proof (fun (q45 : NSA.Obj.El q38.obj) => q31) :);
        have q47 := (@Plot.app _ _ _ _ _ _ _ _ q44 (fun (q45 : NSA.Obj.El q38.obj) => q31) q46 :); have q49 := (plot_proof (fun (q48 : NSA.Obj.El q38.obj) => qi5) :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ q47 (fun
        (q48 : NSA.Obj.El q38.obj) => qi5) q49 :); have q144 := (fun (q51 : Probe) (q52 : NSA.Obj.El (Arr q51.obj q38.obj)) (q53 : NSA.Obj.El q51.obj → NSA.Obj.El D) (q54 : Plot q53) => have q55 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5)
        (Trail n J) q51 :); have q57 := (plot_proof (fun (q56 : NSA.Obj.El q51.obj) => qi6) :); have q58 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q51) q55) (fun (q56 : NSA.Obj.El q51.obj) => qi6) q57 :); have q60 := (fun
        (q59 : NSA.Obj.El q51.obj) => @instHFiniteOfTestable _ qi6 :); have q61 := (@Plot.app _ _ _ _ _ _ _ _ q58 q60 (plot_proof q60) :); have q65 := (plot_proof (fun (q62 : NSA.Obj.El q51.obj) => q64) :);
        have q66 := (@Plot.app _ _ _ _ _ _ _ _ q61 (fun (q62 : NSA.Obj.El q51.obj) => q64) q65 :); have q142 := (fun (q67 : Probe) (q68 : NSA.Obj.El (Arr q67.obj q51.obj)) (q69 : NSA.Obj.El q67.obj → NSA.Obj.El (Trail n J))
        (q70 : Plot q69) => have q71 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q67 :); have q72 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q67 :); have q73 := (Plot.app (@legal_ieval_const q67.obj q51.obj q68 q67)
        (plot_id q67) :); have q74 := (Plot.app (Plot.app (ly q67) q72) (Plot.app (Plot.asLegal q54 q67) q73) :); have q75 := (Plot.app (@legal_ieval_const q51.obj q38.obj q52 q67) q73 :); have q76 := (Plot.app q74 (Plot.app
        (Plot.asLegal q40 q67) q75) :); have q77 := (Plot.app (Plot.app (@Flag.legal_d G kx C q67) q71) q76 :); have q80 := (fun (q78 : NSA.Obj.El q67.obj) => @HEquiv.eval._proof_1 I I (walk p (q69 q78) (hval t)) (q39 (ieval q52
        (ieval q68 q78))) :); have q82 := (@legal_auto _ _ _ q81 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) I) q67 :); have q133 := (fun
        (q83 : NSA.Obj.El q67.obj) => have q132 := (fun (q84 : ShelfModel.Stage) => have q130 := (fun (q85 : ShelfModel.Sample → Type) (q86 : Rep q84 (Hop J) q85) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _
        (Hop J) _ q85 (@Transfer.Prog.models_empty q84) q86 :); have q128 := (fun (q87 : ShelfModel.Sample → Type) (q88 : Rep q84 I q87) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ q87
        (@Transfer.Prog.models_empty q84) q88 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ q87 q90 q88 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q91 :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (HPerm I) _ (fun i => q87 i ≃ q87 i) q89 q92 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q93 :); have q126 := (fun (q95 : Reidx q84)
        (q96 : (i : ShelfModel.Sample) → q85 (q95.run i) → q87 (q95.run i) ≃ q87 (q95.run i)) (q97 : Rep q95.stage (stay p) q96) => have q124 := (fun (q98 : ShelfModel.Sample → ℕ) (q99 : Rep q95.stage n q98) =>
        have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q98 (@Transfer.Prog.models_empty q95.stage) q99 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q100 :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (HFin n) _ (fun i => Fin (q98 i)) (@Transfer.Prog.models_empty q95.stage) q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Hop J) _ (fun i => q85
        (q95.run i)) q102 (Rep.reidx q86 q95) :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q103 :); have q122 := (fun (q105 : Reidx q95.stage) (q106 : (i : ShelfModel.Sample) → Fin (q98 (q105.run i)) → q85
        (q95.run (q105.run i))) (q107 : Rep q105.stage (q69 q83) q106) => have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ (fun i => q87 (q95.run (q105.run i))) (@Transfer.Prog.models_empty q105.stage) (Rep.reidx
        (Rep.reidx q88 q95) q105) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Hop J) _ (fun i => q85 (q95.run (q105.run i))) q110 (Rep.reidx (Rep.reidx q86 q95) q105) :); have q112 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q98 (q105.run i)) q111 (Rep.reidx q99 q105) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) _ (stay p) _ (fun i => q96 (q105.run i)) q112
        (@Rep.reidx _ _ _ _ q96 q97 q105) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (Deck n (Hop J)) _ (q69 q83) _ q106 q113 q107 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _
        (fun i => q87 (q95.run (q105.run i))) q110 (Rep.reidx (Rep.reidx q88 q95) q105) :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q116 :); have q120 := (fun (q108 : ShelfModel.Sample → ℕ)
        (q109 : Rep q105.stage (hval t) q108) => have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ q108 q114 q109 :); have q119 := (@Transfer.Prog.fits q105.stage
        ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (Deck n (Hop J)) q118 (q69 q83)) (hval t)) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q87 (q95.run (q105.run i))⟩, q85
        (q95.run (q105.run i))⟩, q98 (q105.run i)⟩, q96 (q105.run i)⟩, q106 i⟩, q108 i⟩) q115 q117 :); (Transfer.doneBase q105.stage _ q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q105.stage Type ℕ) q120 :) :);
        (Transfer.discharge _ _ (Deck n (Hop J)) _ _ q104 q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95.stage Type ℕ) q124 :) :); (Transfer.discharge _ _ (Net I (Hop J)) _ _ q94 q126 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84 (Type 1) Type) q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84 (Type 1) Type) q130 :) :); (Transfer.doneClose _ _ q132 :) :);
        have q134 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) q118 q67 :); have q135 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q134 q70 :); have q136 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval t) q67 :);
        have q137 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q133 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q135 q136) :); have q138 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk p (q69 i) (hval t)) q82 q137 :);
        have q139 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q138 (Plot.app (Plot.asLegal q40 q67) q75) :); have q140 := (@Plot.app _ _ _ _ _ _ _ _ q74 (fun i => HEquiv.eval (walk p (q69 i) (hval t)) (q39 (ieval q52 (ieval q68 i))))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q80 q139) :); (Plot.app (@Scale.legal_pow G 2 q67) (Plot.app q77 q140) :) :); have q143 := (@plot_fun q51 (fun i => NSA.Obj.El (Trail n J)) (fun i x => Scale.R G) q4 q28 (fun i =>
        instLawElInternalSpaceDyn (Trail n J)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (Y 0 (q53 i) (q39 (ieval q52 i))) (Y 0 (q53 i) (HEquiv.eval (walk p i_1 (hval t)) (q39 (ieval q52 i)))) ^ 2) q142 :);
        (Plot.app q66 q143 :) :); have q146 := (@plot_fun q38 (fun i => NSA.Obj.El D) (fun i x => Scale.R G) q4 q28 (fun i => instLawElInternalSpaceDyn D) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El q38.obj)
        (i_1 : NSA.Obj.El D) => ravg fun (i_2 : NSA.Obj.El (Trail n J)) => Flag.d (Y (OfNat.ofNat (nat_lit 0)) i_1 (q39 i)) (Y (OfNat.ofNat (nat_lit 0)) i_1 (HEquiv.eval (walk p i_2 (hval t)) (q39 i))) ^ OfNat.ofNat (nat_lit 2)) q144 :);
        (Plot.app q50 q146 :)
      have q148 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q28 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El I) => ravg fun (i_1 : NSA.Obj.El D) => ravg fun (i_2 : NSA.Obj.El
        (Trail n J)) => Flag.d (Y (OfNat.ofNat (nat_lit 0)) i_1 i) (Y (OfNat.ofNat (nat_lit 0)) i_1 (HEquiv.eval (walk p i_2 (hval t)) i)) ^ OfNat.ofNat (nat_lit 2)) q147
      have q149 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q34) (fun (i : NSA.Obj.El I) => ravg fun (i_1 : NSA.Obj.El D) => ravg fun (i_2 : NSA.Obj.El (Trail n J)) => Flag.d (Y (OfNat.ofNat
        (nat_lit 0)) i_1 i) (Y (OfNat.ofNat (nat_lit 0)) i_1 (HEquiv.eval (walk p i_2 (hval t)) i)) ^ OfNat.ofNat (nat_lit 2)) q148
      have q150 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q35 q36 _ (@instSupportSupp I q34)
      have q151 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q37 q149 True.intro q0)); intro i
  apply w.compare i (fun a y => (a i).d y ^ 2) (by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (Plot.app
    (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))) (legal_auto i J_1))) ‹Plot x_1›))
  · intro x y z
    simp only [Flag.d_comm (x i)]
    exact (y.d_mid_sq z _).trans (sub_le_self _ (by positivity))
  · (suffices q0 : ∀ {n : ℕ} (t : Fin n), t.val ≤ n from (by
        set_option backward.isDefEq.respectTransparency false in
        have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q18 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage t q7) => have q9 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ t _ q7 q9 q8 :);
          have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n t) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q11 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) q12 (Rep.reidx q3 q6) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :); have q16 := (fun
          (q15 : ShelfModel.Sample) => @q0 (q2 (q6.run q15)) (q7 q15) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q14 q16) :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q18 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
        exact Transfer.doneClose _ _ q21); rename_i qc2 qc1 qc0; clear n range_gap w qc2 qc1 qc0 t; intro n t); exact t.isLt.le
  have r := G.small_mod (HFin n)
  rw [hcard_hFin] at r
  have u : (hval t:ℝˢ) ≤ n := by (suffices q0 : ∀ {n : ℕ} (t : Fin n), LE.le (α := ℝ) (Nat.cast t.val) (Nat.cast n) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q21 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i)))
                                       (q8 : Rep q6.stage t q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                       have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ t _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n t) _ q10 :);
                                       have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@hnatCast._proof_1 ℝ Real.instNatCast (hval t)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval t)) _ (fun i => Nat.cast (q7 i).val)
                                       (@Transfer.Prog.models_empty q6.stage) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q9 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                       (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 (q6.run i))) q14 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q19 := (fun (q18 : ShelfModel.Sample) => @q0
                                       (q2 (q6.run q18)) (q7 q18) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q21 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                     exact Transfer.doneClose _ _ q24); rename_i qc2 qc1 qc0; clear n range_gap w qc2 qc1 qc0 t r; intro n t); exact_mod_cast t.isLt.le
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (hval t)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q10 := Tropic.Op.sub q5 q2 (hnatCast n)
   let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => q10) }
   have q12 := Tropic.spot_intro q5 q11 2 (hnatCast n) 7 rfl rfl
   have q13 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 (hnatCast n)) u
   have q14 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) q13
   have q25 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q27 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hval t)) q17 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q18 :) :);
     have q21 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast n)) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 3))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _
     (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q15 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :);
     have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) r q22 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q12
     (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _
     (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) q25 :); (Tropic.Mag.finish _ _ q26 :)
   exact Classical.byContradiction q27)

end OAI.NumberTheory.EllipticRank.SAM
