-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Spread
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Freeze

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

/-- With S = deck, inputs are used only on deck; freeze other columns into copy index. -/
def splice (S : Mask) : (Vertex ×ᵢ World) ⟶ᵢ World :=
  Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Finset (Fin (delta% ρ.2))) (fun ρ => (Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2) × Fin (delta% (delta% (delta% ρ.1).1).2) → Fin
    (delta% (delta% ρ.1).2) → Bool) × (Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2) × Fin (delta% (delta% (delta% ρ.1).1).2) → Fin (delta% (delta% ρ.1).2) → Bool) × (Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2) × Fin
    (delta% (delta% (delta% ρ.1).1).2) → Fin (delta% (delta% ρ.1).2) → Bool) → (Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2) × Fin (delta% (delta% (delta% ρ.1).1).2) → Fin (delta% (delta% ρ.1).2) → Bool) × (Fin
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) × Fin (delta% (delta% (delta% ρ.1).1).2) → Fin (delta% (delta% ρ.1).2) → Bool)) (fun ρ z => (fun r i => if i ∈ (delta% ρ.2) then (delta% z.1) r i else
    (delta% (delta% z.2).1) r i, (delta% (delta% z.2).2))) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finset (Fin (delta% ρ.2))) Mask (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty chunks) height) cols) S) (Arr (ProdObj Vertex World) World) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :); have q42 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q9.run i)))) (q11 : Rep q9.stage S q10) =>
         have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
         (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9))) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q26 (@Transfer.tr_std q9.stage Type Bool) :);
         have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q40 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q9.stage chunks q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ chunks _ q12 (@Transfer.Prog.models_empty q9.stage) q13 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q12 i)) (@Transfer.Prog.models_empty q9.stage)
         (@Transfer.Prog.rep_readType _ _ _ _ _ q16) :); have q38 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q9.stage height q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q14 q16 q15 :);
         have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q9.run i)) q17 (Rep.reidx q3 q9) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Finset (Fin ρ.2)) Mask _ S _ q10 q18 q11 :);
         have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q14 (@Transfer.Prog.models_empty q9.stage) q15 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :);
         have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q14 i)) q20 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _
         (fun ρ => Type) q4 _ Row _ (fun i => Fin (q12 i) × Fin (q14 i)) (@Transfer.Prog.models_empty q9.stage) q24 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet Col) _ (fun i => Fin (q2
         (q9.run i)) → Bool) q25 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Vertex _ (fun i => Fin (q12 i) × Fin (q14 i) → Fin (q2
         (q9.run i)) → Bool) (@Transfer.Prog.models_empty q9.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ World _ (fun i => (Fin (q12 i) × Fin (q14 i) → Fin (q2 (q9.run i)) → Bool) × (Fin (q12 i) × Fin
         (q14 i) → Fin (q2 (q9.run i)) → Bool)) q31 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q31 q30)) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :);
         have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj Vertex World) _ (fun i => (Fin (q12 i) × Fin (q14 i) → Fin (q2 (q9.run i)) → Bool) × (Fin (q12 i) × Fin (q14 i) → Fin (q2 (q9.run i)) → Bool) × (Fin
         (q12 i) × Fin (q14 i) → Fin (q2 (q9.run i)) → Bool)) (@Transfer.Prog.models_empty q9.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ World _ (fun i => (Fin (q12 i) × Fin (q14 i) → Fin (q2
         (q9.run i)) → Bool) × (Fin (q12 i) × Fin (q14 i) → Fin (q2 (q9.run i)) → Bool)) q34 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q31 q30)) :); have q36 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (@Transfer.Prog.fits q9.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Finset (Fin ρ.2)) (fun ρ =>
         (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) × (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) × (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) → (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) × (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool))
         (fun ρ z => (fun r i => if i ∈ ρ.2 then z.1 r i else z.2.1 r i, z.2.2)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finset (Fin ρ.2)) Mask (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ)
         (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty chunks) height) cols) S) (Arr (ProdObj Vertex World) World) (fun i =>
         ⟨⟨⟨⟨PUnit.unit, q12 i⟩, q14 i⟩, q2 (q9.run i)⟩, q10 i⟩) q19 q36 :); (Transfer.doneBase q9.stage _ q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q9.stage Type ℕ) q40 :) :); (Transfer.discharge _ _ Mask _ _ q8 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :)
       exact Transfer.doneClose _ _ q45))

open scoped Classical

theorem sp_balanced (S) : Balanced (splice S) := by
  (suffices q0 : ∀ (capture capture_1 capture_2 : ℕ) (S : Finset (Fin capture_2)), Std.Balanced fun
     (z : (Fin capture × Fin capture_1 → Fin capture_2 → Bool) × (Fin capture × Fin capture_1 → Fin capture_2 → Bool) × (Fin capture × Fin capture_1 → Fin capture_2 → Bool)) =>
     (fun (r : Fin capture × Fin capture_1) (i : Fin capture_2) => if i ∈ S then z.1 r i else z.2.1 r i, z.2.2) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := GermKit.U.standard Type
      let q28 := ProdObj Vertex World
      have q74 := fun (q31 : ShelfModel.Stage) => have q72 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q31 cols q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q32
        (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q32 i))
        (@Transfer.Prog.models_empty q31) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q36 :); have q71 := (fun (q38 : Reidx q31) (q39 : (i : ShelfModel.Sample) → Finset (Fin (q32 (q38.run i))))
        (q40 : Rep q38.stage S q39) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q32 (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q33 q38))) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q55
        (@Transfer.tr_std q38.stage Type Bool) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q69 := (fun (q41 : ShelfModel.Sample → ℕ) (q42 : Rep q38.stage chunks q41) =>
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q41 (@Transfer.Prog.models_empty q38.stage) q42 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Current.Piece _ (fun i => Fin (q41 i))
        (@Transfer.Prog.models_empty q38.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q45) :); have q67 := (fun (q43 : ShelfModel.Sample → ℕ) (q44 : Rep q38.stage height q43) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ height _ q43 q45 q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q32 (q38.run i)) q46 (Rep.reidx q33 q38) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Fin ρ.2)) Mask _ S _ q39 q47 q40 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q43 (@Transfer.Prog.models_empty q38.stage) q44 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q43 i)) q49 q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i => Fin (q41 i) × Fin (q43 i)) (@Transfer.Prog.models_empty q38.stage) q53 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Packet Col) _
        (fun i => Fin (q32 (q38.run i)) → Bool) q54 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q41 i) × Fin
        (q43 i) → Fin (q32 (q38.run i)) → Bool) (@Transfer.Prog.models_empty q38.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ World _ (fun i => (Fin (q41 i) × Fin (q43 i) → Fin (q32
        (q38.run i)) → Bool) × (Fin (q41 i) × Fin (q43 i) → Fin (q32 (q38.run i)) → Bool)) q60 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q60 q59)) :); have q62 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q28 _ (fun i => (Fin (q41 i) × Fin (q43 i) → Fin (q32 (q38.run i)) → Bool) × (Fin (q41 i) × Fin (q43 i) → Fin (q32
        (q38.run i)) → Bool) × (Fin (q41 i) × Fin (q43 i) → Fin (q32 (q38.run i)) → Bool)) (@Transfer.Prog.models_empty q38.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ World _ (fun i => (Fin (q41 i) × Fin
        (q43 i) → Fin (q32 (q38.run i)) → Bool) × (Fin (q41 i) × Fin (q43 i) → Fin (q32 (q38.run i)) → Bool)) q63 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q60 q59)) :);
        have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q64 :); have q66 := (@Transfer.Prog.fits q38.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Finset (Fin ρ.2)) (fun ρ =>
        (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) × (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) × (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) → (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) × (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool))
        (fun ρ z => (fun r i => if i ∈ ρ.2 then z.1 r i else z.2.1 r i, z.2.2)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finset (Fin ρ.2)) Mask (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ)
        (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty chunks) height) cols) S) (Arr q28 World) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q41 i⟩, q43 i⟩, q32 (q38.run i)⟩, q39 i⟩) q48 q65 :); (Transfer.doneBase q38.stage _ q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38.stage Type ℕ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q38.stage Type ℕ) q69 :) :); (Transfer.discharge _ _ Mask _ _ q37 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q72 :)
      have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 chunks q2) => have q89 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 height q4) => have q87 := (fun (q6 : ShelfModel.Sample → ℕ)
        (q7 : Rep q1 cols q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q11 :); have q86 := (fun
        (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Finset (Fin (q6 (q13.run i)))) (q15 : Rep q13.stage S q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Current.Piece _ (fun i => Fin (q2 (q13.run i)))
        (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q2 q3 q13))) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q4 (q13.run i))) q16 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q4 q5 q13))) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i =>
        Fin (q2 (q13.run i)) × Fin (q4 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q13.run i))) (@Transfer.Prog.models_empty q13.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q6 q7 q13))) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ Bit _ (fun i => Bool) q20 (@Transfer.tr_std q13.stage Type Bool) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
        (Packet Col) _ (fun i => Fin (q6 (q13.run i)) → Bool) q19 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2
        (q13.run i)) × Fin (q4 (q13.run i)) → Fin (q6 (q13.run i)) → Bool) (@Transfer.Prog.models_empty q13.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ World _ (fun i => (Fin (q2 (q13.run i)) × Fin (q4
        (q13.run i)) → Fin (q6 (q13.run i)) → Bool) × (Fin (q2 (q13.run i)) × Fin (q4 (q13.run i)) → Fin (q6 (q13.run i)) → Bool)) q25 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q25 q24)) :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q28 _ (fun i => (Fin (q2 (q13.run i)) × Fin (q4 (q13.run i)) → Fin (q6
        (q13.run i)) → Bool) × (Fin (q2 (q13.run i)) × Fin (q4 (q13.run i)) → Fin (q6 (q13.run i)) → Bool) × (Fin (q2 (q13.run i)) × Fin (q4 (q13.run i)) → Fin (q6 (q13.run i)) → Bool)) (@Transfer.Prog.models_empty q13.stage) q27 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ World _ (fun i => (Fin (q2 (q13.run i)) × Fin (q4 (q13.run i)) → Fin (q6 (q13.run i)) → Bool) × (Fin (q2 (q13.run i)) × Fin (q4 (q13.run i)) → Fin (q6
        (q13.run i)) → Bool)) q29 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q25 q24)) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q2 (q13.run i))
        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4 (q13.run i)) q75 (Rep.reidx q5 q13) :); have q77 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q6 (q13.run i)) q76 (Rep.reidx q7 q13) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Finset (Fin ρ.2)) Mask _ S _ q14 q77 q15 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q74) _ q78 :); have q80 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q28 World) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q28) World) (splice S) (fun i => ⟨⟨PUnit.unit, (Fin (q2 (q13.run i)) × Fin (q4 (q13.run i)) → Fin (q6 (q13.run i)) → Bool) × (Fin (q2 (q13.run i)) × Fin (q4
        (q13.run i)) → Fin (q6 (q13.run i)) → Bool) × (Fin (q2 (q13.run i)) × Fin (q4 (q13.run i)) → Fin (q6 (q13.run i)) → Bool)⟩, (Fin (q2 (q13.run i)) × Fin (q4 (q13.run i)) → Fin (q6 (q13.run i)) → Bool) × (Fin (q2 (q13.run i)) × Fin
        (q4 (q13.run i)) → Fin (q6 (q13.run i)) → Bool)⟩) (fun i z => (fun r i_1 => if i_1 ∈ q14 i then z.1 r i_1 else z.2.1 r i_1, z.2.2)) q30 q79 :); have q81 := (Transfer.Prog.tr_readProp _ (fun ρ => Std.Balanced ρ.2) _ _ q80 :);
        have q84 := (fun (q82 : ShelfModel.Sample) => q0 (q2 (q13.run q82)) (q4 (q13.run q82)) (q6 (q13.run q82)) (q14 q82) :); (Transfer.doneBase q13.stage _ (Transfer.finish (Balanced (splice S)) _ q81 q84) :) :);
        (Transfer.discharge _ _ Mask _ _ q12 q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q89 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q91 :)
      exact Transfer.doneClose _ _ q93); clear S; intro capture capture capture S)
  refine ⟨_, ( Function.Involutive.toPerm (fun z : (_ → _ → Bool) × (_ → _ → Bool) × (_ → _ → Bool) =>
    ((fun r i => if i ∈ S then z.2.1 r i else z.1 r i),
     (fun r i => if i ∈ S then z.1 r i else z.2.1 r i, z.2.2))) (by
      intro; ext r i <;> by_cases m : i ∈ S <;> simp [m])).trans (Equiv.prodComm ..), by intro; rfl⟩

abbrev Cube (V : C.Obj) := Mask → Vertex → V.Flag

/-- Short reading with suffix. -/
def shortRead (Y : Run V) (S : Mask) (i : Time) (w b) :=
  Y (hval i) w (S ∪ road (hval i+1) w b)

theorem legal_shortRead : Legal (@shortRead G κ C) := by unfold shortRead; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                           fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                                           (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
                                                           (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty rounds) J_5) (Plot.app
                                                           (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app
                                                           (legal_ieval_const r_4 J_5) (plot_id J_5)))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ =>
  ρ.1.2 ∪ ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty Col) J_5) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app
  (Plot.app (Plot.app (legal_road J_5) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
  (legal_auto Transfer.Prog.empty J_5) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty rounds) J_5) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))
  (legal_auto 1 J_5)))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) ‹Plot x_5›)))

def compatible (p : HPerm Vertex) :=
  ∀ x z, splice deck (ipair (p x) z) = act p (splice deck (ipair x z))

/-- Approximate short readings by a cube on a stack, in normalized
pair statistics. Keep exact input dependence. -/
structure Print (Y : Run V) (r : G.R) (W : C.Obj) (Z : Cube W) : Prop where
  stack : Stack V W
  big : 1 ≤ W.dim
  mass : ledgerD.Mod W.dim.val
  legal : Legal Z
  unit : ∀ S x, (Z S x).Within 0 1
  reads : ∀ S x x', (∀ r i, i ∈ S → x r i = x' r i) → Z S x = Z S x'
  pair (S T) (p : HPerm Vertex) (c : compatible p) :
    |d2 (Z S) (fun x => Z T (p x)) / W.dim -
      ravg (fun i => ravg fun w => ravg fun b =>
        d2 (shortRead Y S i w b) (fun z => shortRead Y T i w b (act p z)))| ≤ dust r

namespace Good
variable {f : File} {X : Vertex → V.Flag} {r : G.R} {Y : Run V}
variable (h : Good f X r Y)
include h

set_option maxHeartbeats 4000000 in
theorem vp (S x x') (c : ∀ r i, i ∈ S → x r i = x' r i)
    (j : Time) (w b z) :
    shortRead Y S j w b (splice deck (ipair x z)) =
    shortRead Y S j w b (splice deck (ipair x' z)) := by
  let u y := ifst (splice deck (ipair y z))
  have e y : splice deck (ipair y z) = ipair (u y) (isnd z) := by
    unfold u; (suffices q0 : ∀ (capture capture_1 capture_2 : ℕ) (capture_3 : Finset (Fin capture_2)) (y : Fin capture × Fin capture_1 → Fin capture_2 → Bool)
                 (z : (Fin capture × Fin capture_1 → Fin capture_2 → Bool) × (Fin capture × Fin capture_1 → Fin capture_2 → Bool)), (fun z => (fun r i => if i ∈ capture_3 then z.1 r i else z.2.1 r i, z.2.2)) (y, z) = (((fun z => (fun r i =>
                 if i ∈ capture_3 then z.1 r i else z.2.1 r i, z.2.2)) (y, z)).1, z.2) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  let q8 := GermKit.U.standard Type
                  let q49 := ProdObj Vertex World
                  have q50 := @ieval._proof_1 q49 World (splice deck) (ipair y z)
                  have q108 := fun (q65 : ShelfModel.Stage) => have q106 := (fun (q66 : ShelfModel.Sample → ℕ) (q67 : Rep q65 cols q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q66
                    (@Transfer.Prog.models_empty q65) q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q66 i))
                    (@Transfer.Prog.models_empty q65) q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q70 :); have q105 := (fun (q72 : Reidx q65) (q73 : (i : ShelfModel.Sample) → Finset (Fin (q66 (q72.run i))))
                    (q74 : Rep q72.stage deck q73) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q66 (q72.run i))) (@Transfer.Prog.models_empty q72.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                    (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q72.stage) (Rep.reidx q67 q72))) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q89
                    (@Transfer.tr_std q72.stage Type Bool) :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q90 :); have q103 := (fun (q75 : ShelfModel.Sample → ℕ) (q76 : Rep q72.stage chunks q75) =>
                    have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q75 (@Transfer.Prog.models_empty q72.stage) q76 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Current.Piece _ (fun i => Fin
                    (q75 i)) (@Transfer.Prog.models_empty q72.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q79) :); have q101 := (fun (q77 : ShelfModel.Sample → ℕ) (q78 : Rep q72.stage height q77) =>
                    have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q77 q79 q78 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q66 (q72.run i)) q80 (Rep.reidx q67 q72) :);
                    have q82 := (Transfer.Prog.models_push _ (fun ρ => Finset (Fin ρ.2)) Mask _ deck _ q73 q81 q74 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q77
                    (@Transfer.Prog.models_empty q72.stage) q78 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin
                    (q77 i)) q83 q85 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i => Fin (q75 i) × Fin (q77 i))
                    (@Transfer.Prog.models_empty q72.stage) q87 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Packet Col) _ (fun i => Fin (q66 (q72.run i)) → Bool) q88 q91 :); have q93 := (Transfer.Prog.rep_readType _
                    (fun ρ => ρ.1.2 → ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q75 i) × Fin (q77 i) → Fin (q66 (q72.run i)) → Bool)
                    (@Transfer.Prog.models_empty q72.stage) q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ World _ (fun i => (Fin (q75 i) × Fin (q77 i) → Fin (q66 (q72.run i)) → Bool) × (Fin (q75 i) × Fin
                    (q77 i) → Fin (q66 (q72.run i)) → Bool)) q94 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q94 q93)) :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q95 :);
                    have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q49 _ (fun i => (Fin (q75 i) × Fin (q77 i) → Fin (q66 (q72.run i)) → Bool) × (Fin (q75 i) × Fin (q77 i) → Fin (q66 (q72.run i)) → Bool) × (Fin (q75 i) × Fin
                    (q77 i) → Fin (q66 (q72.run i)) → Bool)) (@Transfer.Prog.models_empty q72.stage) q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ World _ (fun i => (Fin (q75 i) × Fin (q77 i) → Fin (q66
                    (q72.run i)) → Bool) × (Fin (q75 i) × Fin (q77 i) → Fin (q66 (q72.run i)) → Bool)) q97 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q94 q93)) :);
                    have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q98 :); have q100 := (@Transfer.Prog.fits q72.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Finset (Fin ρ.2)) (fun ρ =>
                    (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) × (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) × (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) → (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) × (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool))
                    (fun ρ z => (fun r i => if i ∈ ρ.2 then z.1 r i else z.2.1 r i, z.2.2)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finset (Fin ρ.2)) Mask (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
                    (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty chunks) height) cols) deck) (Arr q49 World) (fun i =>
                    ⟨⟨⟨⟨PUnit.unit, q75 i⟩, q77 i⟩, q66 (q72.run i)⟩, q73 i⟩) q82 q99 :); (Transfer.doneBase q72.stage _ q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72.stage Type ℕ) q101 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72.stage Type ℕ) q103 :) :); (Transfer.discharge _ _ Mask _ _ q71 q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type ℕ) q106 :)
                  let q117 := ieval (splice deck) (ipair y z)
                  let q118 := ifst q117
                  have q140 := fun (q1 : ShelfModel.Stage) => have q138 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 chunks q2) => have q136 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 height q4) => have q134 := (fun
                    (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 cols q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    Finset ρ.2) _ _ q11 :); have q133 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Finset (Fin (q6 (q13.run i)))) (q15 : Rep q13.stage deck q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type) q8 _ Current.Piece _ (fun i => Fin (q2 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                    (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q2 q3 q13))) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q4 (q13.run i))) q16
                    (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q4 q5 q13))) :); have q18 := (Transfer.Prog.rep_readType _
                    (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i => Fin (q2 (q13.run i)) × Fin (q4 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) q18 :);
                    have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                    (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q6 q7 q13))) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q20
                    (@Transfer.tr_std q13.stage Type Bool) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Packet Col) _ (fun i => Fin (q6
                    (q13.run i)) → Bool) q19 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q132 := (fun (q25 : Reidx q13.stage) (q26 : (i : ShelfModel.Sample) → Fin (q2 (q13.run
                    (q25.run i))) × Fin (q4 (q13.run (q25.run i))) → Fin (q6 (q13.run (q25.run i))) → Bool) (q27 : Rep q25.stage y q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q2 (q13.run
                    (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q13) q25) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type) q8 _ Current.Piece _ (fun i => Fin (q2 (q13.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4 (q13.run
                    (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q5 q13) q25) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type) q8 _ Depth _ (fun i => Fin (q4 (q13.run (q25.run i)))) q30 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _
                    (fun i => Fin (q2 (q13.run (q25.run i))) × Fin (q4 (q13.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q6 (q13.run
                    (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q7 q13) q25) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q38
                    (@Transfer.tr_std q25.stage Type Bool) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Packet Col) _ (fun i => Fin (q6
                    (q13.run (q25.run i))) → Bool) q35 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 (q13.run
                    (q25.run i))) × Fin (q4 (q13.run (q25.run i))) → Fin (q6 (q13.run (q25.run i))) → Bool) (@Transfer.Prog.models_empty q25.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin
                    (q2 (q13.run (q25.run i))) × Fin (q4 (q13.run (q25.run i))) → Fin (q6 (q13.run (q25.run i))) → Bool) q43 q42 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q44 :); have q131 := (fun
                    (q46 : Reidx q25.stage) (q47 : (i : ShelfModel.Sample) → (Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool) × (Fin (q2 (q13.run
                    (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool)) (q48 : Rep q46.stage z q47) => have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type) q8 _ Current.Piece _ (fun i => Fin (q2 (q13.run (q25.run (q46.run i))))) (@Transfer.Prog.models_empty q46.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                    (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q13) q25) q46))) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q4 (q13.run (q25.run
                    (q46.run i))))) q51 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q13) q25) q46))) :);
                    have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i => Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run
                    (q25.run (q46.run i))))) (@Transfer.Prog.models_empty q46.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q13.run (q25.run (q46.run i)))))
                    (@Transfer.Prog.models_empty q46.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
                    (Rep.reidx q7 q13) q25) q46))) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q55 (@Transfer.tr_std q46.stage Type Bool) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    ρ.1.2 → ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Packet Col) _ (fun i => Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool) q54 q57 :); have q59 := (Transfer.Prog.rep_readType _
                    (fun ρ => ρ.1.2 → ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run
                    (q25.run (q46.run i)))) → Bool) (@Transfer.Prog.models_empty q46.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ World _ (fun i => (Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run
                    (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool) × (Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool)) q60
                    (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q60 q59)) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _
                    (fun ρ => Type) q8 _ q49 _ (fun i => (Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool) × (Fin (q2 (q13.run (q25.run
                    (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool) × (Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run
                    (q25.run (q46.run i)))) → Bool)) (@Transfer.Prog.models_empty q46.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ World _ (fun i => (Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4
                    (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool) × (Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run
                    (q46.run i)))) → Bool)) q63 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q60 q59)) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q2
                    (q13.run (q25.run (q46.run i)))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q25) q46) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4
                    (q13.run (q25.run (q46.run i)))) q109 (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q25) q46) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q6 (q13.run (q25.run (q46.run i)))) q110
                    (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q25) q46) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Finset (Fin ρ.2)) Mask _ deck _ (fun i => q14 (q25.run (q46.run i))) q111 (Rep.reidx (Rep.reidx q15 q25) q46) :);
                    have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q108) _ q112 :); have q114 := (@Transfer.Prog.models_push q46.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q49 World)
                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q49) World) (splice deck) (fun i => ⟨⟨PUnit.unit, (Fin (q2 (q13.run (q25.run
                    (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool) × (Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run
                    (q25.run (q46.run i)))) → Bool) × (Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool)⟩, (Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin
                    (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool) × (Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run
                    (q46.run i)))) → Bool)⟩) (fun i z => (fun r i_1 => if i_1 ∈ q14 (q25.run (q46.run i)) then z.1 r i_1 else z.2.1 r i_1, z.2.2)) q64 q113 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@ipair._proof_1 Vertex World y z) _ (@Transfer.Prog.models_push _ _ _ _ _ z _ q47 (@Transfer.Prog.models_push _ _ _ _ _ y _ _ q61 (@Rep.reidx _ _ _ y q26 q27 q46)) q48) :);
                    have q116 := (@Transfer.Prog.models_push q46.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q49 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                    (Arr q49 World) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q49) World) (splice deck)) (ipair y z) (fun i => ⟨⟨⟨PUnit.unit, (Fin
                    (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool) × (Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run
                    (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool) × (Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool)⟩, (Fin (q2
                    (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool) × (Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin
                    (q6 (q13.run (q25.run (q46.run i)))) → Bool)⟩, fun z => (fun r i_1 => if i_1 ∈ q14 (q25.run (q46.run i)) then z.1 r i_1 else z.2.1 r i_1, z.2.2)⟩) (fun i => (q26 (q46.run i), q47 i)) q114 q115 :);
                    have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 Vertex Vertex q117) _ (@Transfer.Prog.models_push _ _ _ _ _ q117 _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q60 q59)
                    (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q116)) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run
                    (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool) q60 q59 :); have q121 := (@Transfer.Prog.models_push q46.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Vertex (Transfer.Prog.push
                    ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Vertex) Vertex) q118 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run
                    (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool⟩, Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool⟩)
                    (fun i => (fun r i_1 => if i_1 ∈ q14 (q25.run (q46.run i)) then (q26 (q46.run i), q47 i).1 r i_1 else (q26 (q46.run i), q47 i).2.1 r i_1, (q26 (q46.run i), q47 i).2.2).1) q120 q119 :);
                    have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Vertex Vertex z) _ (@Transfer.Prog.models_push _ _ _ _ _ z _ q47 q120 q48) :); have q123 := (@Transfer.Prog.models_push q46.stage
                    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) Vertex (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Vertex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                    Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Vertex) Vertex) q118) (isnd z) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run
                    (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool⟩, Fin (q2 (q13.run (q25.run (q46.run i)))) × Fin (q4 (q13.run (q25.run (q46.run i)))) → Fin (q6 (q13.run (q25.run (q46.run i)))) → Bool⟩, (fun r i_1 =>
                    if i_1 ∈ q14 (q25.run (q46.run i)) then (q26 (q46.run i), q47 i).1 r i_1 else (q26 (q46.run i), q47 i).2.1 r i_1, (q26 (q46.run i), q47 i).2.2).1⟩) (fun i => (q47 i).2) q121 q122 :);
                    have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Vertex Vertex q118 (isnd z)) _ q123 :); have q125 := (Transfer.tr_eq _ _ q117 (ipair q118 (isnd z)) _ _
                    (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q116) q124 :); have q129 : (∀ (q126 : ShelfModel.Sample), (fun z => (fun r i => if i ∈ q14 (q25.run (q46.run q126)) then z.1 r i else z.2.1 r i, z.2.2)) (q26
                                                                             (q46.run q126), q47 q126) = (((fun z => (fun r i => if i ∈ q14 (q25.run (q46.run q126)) then z.1 r i else z.2.1 r i, z.2.2)) (q26
                                                                             (q46.run q126), q47 q126)).1, (q47 q126).2)) := (fun (q126 : ShelfModel.Sample) => let q127 := (q13.run (q25.run (q46.run q126)) :); (q0 (q2 q127) (q4 q127)
                    (q6 q127) (q14 (q25.run (q46.run q126))) (q26 (q46.run q126)) (q47 q126) :) :); (Transfer.doneBase q46.stage _ (Transfer.finish _ _ q125 q129) :) :); (Transfer.discharge _ _ World _ _ q45 q131 :) :);
                    (Transfer.discharge _ _ Vertex _ _ q24 q132 :) :); (Transfer.discharge _ _ Mask _ _ q12 q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q134 :) :); (Transfer.dischargeFixed _ _ _ _ _
                    (@Transfer.tr_std q1 Type ℕ) q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q138 :)
                  exact Transfer.doneClose _ _ q140); clear z u y; intro capture capture capture capture y z); rfl
  rw [e,e]
  apply h.reads
  intro row i m
  have k : i ∈ deck → x row i = x' row i := by
    intro d; apply c
    rcases HFinset.mem_union.mp (m d) with a|a
    · exact a
    · exact ((clear_road (by (suffices q0 : ∀ (capture : ℕ), ∀ (x26 : Fin capture), @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x26.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) capture from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                                   (q6 : Rep q4.stage j q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                   have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ j _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 rounds j) _ q8 :);
                                   have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                   (fixed ℕ) _ 1 _ (fun i => 1) q10 (@Transfer.tr_std q4.stage ℕ 1) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval j) 1) _ q11 :);
                                   have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j + 1) _ (fun i => (q5 i).val + 1) (@Transfer.Prog.models_empty q4.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                   ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) q13 (Rep.reidx q3 q4) :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q17 := (fun (q16 : ShelfModel.Sample) => q0 (q2
                                   (q4.run q16)) (q5 q16) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.discharge _ _ Time _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                   (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
                                 exact Transfer.doneClose _ _ q23); clear j m a; intro capture j); omega) a).1 d).elim
  unfold u; (suffices q0 : ∀ (capture : ℕ) (capture_1 : Finset (Fin capture)) (i : Fin capture) (capture_2 capture_3 : ℕ) (x : Fin capture_2 × Fin capture_3 → Fin capture → Bool) (row : Fin capture_2 × Fin capture_3)
               (x' : Fin capture_2 × Fin capture_3 → Fin capture → Bool), (i ∈ capture_1 → x row i = x' row i) → ∀ (z : (Fin capture_2 × Fin capture_3 → Fin capture → Bool) × (Fin capture_2 × Fin capture_3 → Fin capture → Bool)), ((fun z =>
               (fun r i => if i ∈ capture_1 then z.1 r i else z.2.1 r i, z.2.2)) (x, z)).1 row i = ((fun z => (fun r i => if i ∈ capture_1 then z.1 r i else z.2.1 r i, z.2.2)) (x', z)).1 row i from (by
                set_option backward.isDefEq.respectTransparency false in
                let q4 := GermKit.U.standard Type
                let q32 := Packet Col
                let q73 := Arr Row q32
                let q77 := Arr Col Bit
                let q112 := ProdObj Vertex World
                let q113 := splice deck
                let q114 := ieval q113 (ipair x z)
                let q115 := ifst q114
                let q116 := ieval q115 row
                have q177 := fun (q134 : ShelfModel.Stage) => have q175 := (fun (q135 : ShelfModel.Sample → ℕ) (q136 : Rep q134 cols q135) => have q137 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q135
                  (@Transfer.Prog.models_empty q134) q136 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q135 i))
                  (@Transfer.Prog.models_empty q134) q138 :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q139 :); have q174 := (fun (q141 : Reidx q134) (q142 : (i : ShelfModel.Sample) → Finset (Fin (q135
                  (q141.run i)))) (q143 : Rep q141.stage deck q142) => have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q135 (q141.run i))) (@Transfer.Prog.models_empty q141.stage)
                  (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q141.stage) (Rep.reidx q136 q141))) :); have q159 := (Transfer.Prog.models_push _ (fun ρ =>
                  Type) q4 _ Bit _ (fun i => Bool) q158 (@Transfer.tr_std q141.stage Type Bool) :); have q160 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q159 :); have q172 := (fun (q144 : ShelfModel.Sample → ℕ)
                  (q145 : Rep q141.stage chunks q144) => have q148 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q144 (@Transfer.Prog.models_empty q141.stage) q145 :); have q152 := (Transfer.Prog.models_push _ (fun ρ =>
                  Type) q4 _ Current.Piece _ (fun i => Fin (q144 i)) (@Transfer.Prog.models_empty q141.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q148) :); have q170 := (fun (q146 : ShelfModel.Sample → ℕ)
                  (q147 : Rep q141.stage height q146) => have q149 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q146 q148 q147 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q135
                  (q141.run i)) q149 (Rep.reidx q136 q141) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Finset (Fin ρ.2)) Mask _ deck _ q142 q150 q143 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                  (fixed ℕ) _ height _ q146 (@Transfer.Prog.models_empty q141.stage) q147 :); have q154 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _
                  (fun i => Fin (q146 i)) q152 q154 :); have q156 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q144 i) × Fin
                  (q146 i)) (@Transfer.Prog.models_empty q141.stage) q156 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => Fin (q135 (q141.run i)) → Bool) q157 q160 :);
                  have q162 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Vertex _ (fun i => Fin (q144 i) × Fin (q146 i) → Fin (q135 (q141.run i)) → Bool)
                  (@Transfer.Prog.models_empty q141.stage) q162 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ World _ (fun i => (Fin (q144 i) × Fin (q146 i) → Fin (q135 (q141.run i)) → Bool) × (Fin (q144 i) × Fin
                  (q146 i) → Fin (q135 (q141.run i)) → Bool)) q163 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q163 q162)) :); have q165 := (Transfer.Prog.rep_readType _ (fun ρ =>
                  ρ.1.2 × ρ.2) _ _ q164 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q112 _ (fun i => (Fin (q144 i) × Fin (q146 i) → Fin (q135 (q141.run i)) → Bool) × (Fin (q144 i) × Fin (q146 i) → Fin (q135
                  (q141.run i)) → Bool) × (Fin (q144 i) × Fin (q146 i) → Fin (q135 (q141.run i)) → Bool)) (@Transfer.Prog.models_empty q141.stage) q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ World _ (fun i =>
                  (Fin (q144 i) × Fin (q146 i) → Fin (q135 (q141.run i)) → Bool) × (Fin (q144 i) × Fin (q146 i) → Fin (q135 (q141.run i)) → Bool)) q166 (@Transfer.Prog.rep_readType _ _ _ _ _
                  (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q163 q162)) :); have q168 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q167 :); have q169 := (@Transfer.Prog.fits q141.stage
                  ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × Finset (Fin ρ.2)) (fun ρ =>
                  (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) × (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) × (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) → (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool) × (Fin ρ.1.1.1.2 × Fin ρ.1.1.2 → Fin ρ.1.2 → Bool))
                  (fun ρ z => (fun r i => if i ∈ ρ.2 then z.1 r i else z.2.1 r i, z.2.2)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finset (Fin ρ.2)) Mask (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
                  (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty chunks) height) cols) deck) (Arr q112 World) (fun i =>
                  ⟨⟨⟨⟨PUnit.unit, q144 i⟩, q146 i⟩, q135 (q141.run i)⟩, q142 i⟩) q151 q168 :); (Transfer.doneBase q141.stage _ q169 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q141.stage Type ℕ) q170 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q141.stage Type ℕ) q172 :) :); (Transfer.discharge _ _ Mask _ _ q140 q174 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q134 Type ℕ) q175 :)
                let q200 := ieval q113 (ipair x' z)
                let q201 := ifst q200
                let q202 := ieval q201 row
                have q236 := fun (q1 : ShelfModel.Stage) => have q234 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q2
                  (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 i))
                  (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :); have q233 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q9.run i))))
                  (q11 : Rep q9.stage deck q10) => have q231 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q12.run i)))) (q14 : Rep q12.stage i q13) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                  (fixed ℕ) _ cols _ (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :);
                  have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                  Type) q4 _ Bit _ (fun i => Bool) q29 (@Transfer.tr_std q12.stage Type Bool) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q229 := (fun (q15 : ShelfModel.Sample → ℕ)
                  (q16 : Rep q12.stage chunks q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q15 (@Transfer.Prog.models_empty q12.stage) q16 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
                  Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q15 i)) (@Transfer.Prog.models_empty q12.stage) q20 :); have q227 := (fun (q17 : ShelfModel.Sample → ℕ)
                  (q18 : Rep q12.stage height q17) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q17 (@Transfer.Prog.models_empty q12.stage) q18 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
                  Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q17 i)) q21 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :);
                  have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q15 i) × Fin (q17 i)) (@Transfer.Prog.models_empty q12.stage) q25 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _
                  (fun i => Fin (q2 (q9.run (q12.run i))) → Bool) q26 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q226 := (fun (q35 : Reidx q12.stage) (q36 : (i : ShelfModel.Sample) → Fin (q15
                  (q35.run i)) × Fin (q17 (q35.run i)) → Fin (q2 (q9.run (q12.run (q35.run i)))) → Bool) (q37 : Rep q35.stage x q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q15
                  (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q35.stage)
                  (@Rep.reidx _ _ _ _ q15 q16 q35))) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q17 (q35.run i))) q38 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                  (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ _ q17 q18 q35))) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q39 :); have q225 := (fun (q41 : Reidx q35.stage)
                  (q42 : (i : ShelfModel.Sample) → Fin (q15 (q35.run (q41.run i))) × Fin (q17 (q35.run (q41.run i)))) (q43 : Rep q41.stage row q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q15
                  (q35.run (q41.run i))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q16 q35) q41) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _
                  (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q15 (q35.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q17
                  (q35.run (q41.run i))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q18 q35) q41) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _
                  (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q17 (q35.run (q41.run i)))) q46 q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                  Type) q4 _ Row _ (fun i => Fin (q15 (q35.run (q41.run i))) × Fin (q17 (q35.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) q50 :); have q52 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q35) q41 :);
                  have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q9.run (q12.run (q35.run (q41.run i))))) (@Transfer.Prog.models_empty q41.stage) q52 :); have q54 := (Transfer.Prog.rep_readType _
                  (fun ρ => Fin ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q12.run (q35.run (q41.run i)))))) (@Transfer.Prog.models_empty q41.stage) q54 :);
                  have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q55 (@Transfer.tr_std q41.stage Type Bool) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :);
                  have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => Fin (q2 (q9.run (q12.run (q35.run (q41.run i))))) → Bool) q51 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ =>
                  ρ.1.2 → ρ.2) _ _ q58 :); have q224 := (fun (q60 : Reidx q41.stage) (q61 : (i : ShelfModel.Sample) → Fin (q15 (q35.run (q41.run (q60.run i)))) × Fin (q17 (q35.run (q41.run (q60.run i)))) → Fin (q2 (q9.run (q12.run (q35.run
                  (q41.run (q60.run i)))))) → Bool) (q62 : Rep q60.stage x' q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run i)))))))
                  (@Transfer.Prog.models_empty q60.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q60.stage) (@Rep.reidx _ _ _ _ _ q52 q60))) :);
                  have q64 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q10 q11 q12) q35) q41) q60 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Col) _ deck _ (fun i => q10
                  (q12.run (q35.run (q41.run (q60.run i))))) q63 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ i _ (fun i => q13 (q35.run (q41.run (q60.run i)))) q65 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _
                  (@Rep.reidx _ _ _ i q13 q14 q35) q41) q60) :); have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q15
                  (q35.run (q41.run (q60.run i))))) (@Transfer.Prog.models_empty q60.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q60.stage)
                  (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q16 q35) q41) q60))) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q17 (q35.run (q41.run (q60.run i))))) q68
                  (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q60.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q18 q35) q41) q60))) :);
                  have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q15 (q35.run (q41.run (q60.run i)))) × Fin (q17 (q35.run
                  (q41.run (q60.run i))))) (@Transfer.Prog.models_empty q60.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run i)))))) → Bool) q71
                  (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q63 (@Transfer.tr_std _ Type Bool))) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q73 _ x _ (fun i => q36 (q41.run
                  (q60.run i))) q72 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q36 q37 q41) q60) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Row _ row _ (fun i => q42 (q60.run i)) q74
                  (@Rep.reidx _ _ _ row q42 q43 q60) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Row q32 x row) _ q75 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q63
                  (@Transfer.tr_std q60.stage Type Bool) :); have q79 := (@Transfer.Prog.models_push q60.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q77 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Col) Bit) (ieval x row) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run i))))))⟩, Bool⟩) (fun i => q36 (q41.run (q60.run i))
                  (q42 (q60.run i))) q78 q76 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Col _ i _ (fun i => q13 (q35.run (q41.run (q60.run i)))) q79 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _
                  (@Rep.reidx _ _ _ i q13 q14 q35) q41) q60) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Col Bit (ieval x row) i) _ q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _
                  (@ieval._proof_1 Row q32 x' row) _ (@Transfer.Prog.models_push _ _ _ _ _ row _ _ (@Transfer.Prog.models_push _ _ _ q73 _ x' _ q61 q72 q62) (@Rep.reidx _ _ _ row q42 q43 q60)) :);
                  have q83 := (@Transfer.Prog.models_push q60.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q77 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                  Type) q4 Transfer.Prog.empty Col) Bit) (ieval x' row) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run i))))))⟩, Bool⟩) (fun i => q61 i (q42 (q60.run i))) q78 q82 :);
                  have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Col _ i _ (fun i => q13 (q35.run (q41.run (q60.run i)))) q83 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q13 q14 q35) q41) q60) :);
                  have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Col Bit (ieval x' row) i) _ q84 :); have q86 := (Transfer.tr_eq _ _ (ieval (ieval x row) i) (ieval (ieval x' row) i) _ _ q81 q85 :); have q89 := (Rep.reidx
                  (Rep.reidx (Rep.reidx q16 q35) q41) q60 :); have q93 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q35) q41) q60 :); have q222 := (fun (q87 : Reidx q60.stage) (q88 : ∀ (i : ShelfModel.Sample), q13 (q35.run (q41.run (q60.run
                  (q87.run i)))) ∈ q10 (q12.run (q35.run (q41.run (q60.run (q87.run i))))) → q36 (q41.run (q60.run (q87.run i))) (q42 (q60.run (q87.run i))) (q13 (q35.run (q41.run (q60.run (q87.run i))))) = q61 (q87.run i) (q42 (q60.run
                  (q87.run i))) (q13 (q35.run (q41.run (q60.run (q87.run i)))))) => have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q15 (q35.run (q41.run (q60.run (q87.run i)))))
                  (@Transfer.Prog.models_empty q87.stage) (Rep.reidx q89 q87) :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _
                  (fun i => Fin (q15 (q35.run (q41.run (q60.run (q87.run i)))))) (@Transfer.Prog.models_empty q87.stage) q91 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q17 (q35.run (q41.run
                  (q60.run (q87.run i))))) (@Transfer.Prog.models_empty q87.stage) (Rep.reidx q93 q87) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
                  Type) q4 _ Depth _ (fun i => Fin (q17 (q35.run (q41.run (q60.run (q87.run i)))))) q92 q95 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
                  Type) q4 _ Row _ (fun i => Fin (q15 (q35.run (q41.run (q60.run (q87.run i))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run i)))))) (@Transfer.Prog.models_empty q87.stage) q97 :); have q99 := (Transfer.Prog.models_push _
                  (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run i))))))) (@Transfer.Prog.models_empty q87.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q52 q60) q87) :);
                  have q100 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run
                  (q87.run i)))))))) (@Transfer.Prog.models_empty q87.stage) q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q101 (@Transfer.tr_std q87.stage Type Bool) :);
                  have q103 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run
                  (q87.run i))))))) → Bool) q98 q103 :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Vertex _ (fun i => Fin (q15 (q35.run
                  (q41.run (q60.run (q87.run i))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run i))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run i))))))) → Bool) (@Transfer.Prog.models_empty q87.stage) q105 :);
                  have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Vertex _ (fun i => Fin (q15 (q35.run (q41.run (q60.run (q87.run i))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run i))))) → Fin (q2 (q9.run (q12.run
                  (q35.run (q41.run (q60.run (q87.run i))))))) → Bool) q106 q105 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q107 :); have q197 := (Rep.reidx (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _
                  (@Rep.reidx _ _ _ i q13 q14 q35) q41) q60) q87 :); have q221 := (fun (q109 : Reidx q87.stage) (q110 : (i : ShelfModel.Sample) → (Fin (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run
                  (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool) × (Fin (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run
                  (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool)) (q111 : Rep q109.stage z q110) => have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                  (fixed ℕ) _ cols _ (fun i => q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) (@Transfer.Prog.models_empty q109.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
                  (@Rep.reidx _ _ _ _ _ q52 q60) q87) q109) :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run
                  (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i))))))))) (@Transfer.Prog.models_empty q109.stage) q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q119
                  (@Transfer.tr_std q109.stage Type Bool) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))
                  (@Transfer.Prog.models_empty q109.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q109.stage) (@Rep.reidx _ _ _ _ _
                  (Rep.reidx q89 q87) q109))) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i))))))) q121 (@Transfer.Prog.rep_readType _ _ _ _ _
                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q109.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q93 q87) q109))) :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ =>
                  ρ.1.2 × ρ.2) _ _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run
                  (q109.run i))))))) (@Transfer.Prog.models_empty q109.stage) q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run
                  (q109.run i)))))))) → Bool) q124 (@Transfer.Prog.rep_readType _ _ _ _ _ q120) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Vertex _ (fun i => Fin (q15 (q35.run (q41.run (q60.run (q87.run
                  (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool) (@Transfer.Prog.models_empty q109.stage)
                  (@Transfer.Prog.rep_readType _ _ _ _ _ q125) :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q125 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Vertex _ (fun i => Fin (q15
                  (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run
                  (q109.run i)))))))) → Bool) q126 q127 :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ World _ (fun i => (Fin (q15 (q35.run
                  (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool) × (Fin (q15 (q35.run
                  (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool)) q126 q129 :);
                  have q131 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q112 _ (fun i => (Fin (q15 (q35.run (q41.run (q60.run (q87.run
                  (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool) × (Fin (q15 (q35.run (q41.run (q60.run (q87.run
                  (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool) × (Fin (q15 (q35.run (q41.run (q60.run (q87.run
                  (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool))
                  (@Transfer.Prog.models_empty q109.stage) q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ World _ (fun i => (Fin (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run
                  (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool) × (Fin (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run
                  (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool)) q132 q129 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                  (fixed ℕ) _ chunks _ (fun i => q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) (@Transfer.Prog.models_empty q109.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q89 q87) q109) :);
                  have q179 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) q178 (Rep.reidx (Rep.reidx q93 q87) q109) :); have q180 := (Rep.reidx
                  (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q52 q60) q87) q109 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run
                  (q109.run i)))))))) q179 q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Finset (Fin ρ.2)) Mask _ deck _ (fun i => q10 (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i))))))) q181 (@Rep.reidx _ _ _ _ _
                  (@Rep.reidx _ _ _ _ _ q64 q87) q109) :); have q183 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q177) _ q182 :); have q184 := (@Transfer.Prog.models_push q109.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                  (fun ρ => ρ.1.2 → ρ.2) (Arr q112 World) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q112) World) q113 (fun i => ⟨⟨PUnit.unit, (Fin
                  (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool) × (Fin
                  (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool) × (Fin
                  (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool)⟩, (Fin
                  (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool) × (Fin
                  (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool)⟩)
                  (fun i z => (fun r i_1 => if i_1 ∈ q10 (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) then z.1 r i_1 else z.2.1 r i_1, z.2.2)) q133 q183 :); have q185 := (Rep.reidx (@Rep.reidx _ _ _ x _
                  (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q36 q37 q41) q60) q87) q109 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Vertex _ x _ (fun i => q36 (q41.run (q60.run (q87.run (q109.run i))))) q130 q185 :);
                  have q187 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) World _ z _ q110 q186 q111 :); have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Vertex World x z) _ q187 :);
                  have q189 := (@Transfer.Prog.models_push q109.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q112 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                  (Arr q112 World) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q112) World) q113) (ipair x z) (fun i => ⟨⟨⟨PUnit.unit, (Fin (q15
                  (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool) × (Fin (q15
                  (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool) × (Fin (q15
                  (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool)⟩, (Fin (q15
                  (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool) × (Fin (q15
                  (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool)⟩, fun z =>
                  (fun r i_1 => if i_1 ∈ q10 (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) then z.1 r i_1 else z.2.1 r i_1, z.2.2)⟩) (fun i => (q36 (q41.run (q60.run (q87.run (q109.run i)))), q110 i)) q184 q188 :);
                  have q190 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q112 World q113 (ipair x z)) _ q189 :); have q191 := (@Transfer.Prog.models_push q109.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                  (ProdObj Vertex Vertex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Vertex) Vertex) q114 (fun i => ⟨⟨PUnit.unit, Fin (q15 (q35.run
                  (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool⟩, Fin (q15 (q35.run
                  (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool⟩) (fun i =>
                  (fun r i_1 => if i_1 ∈ q10 (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) then (q36 (q41.run (q60.run (q87.run (q109.run i)))), q110 i).1 r i_1 else (q36 (q41.run (q60.run (q87.run
                  (q109.run i)))), q110 i).2.1 r i_1, (q36 (q41.run (q60.run (q87.run (q109.run i)))), q110 i).2.2)) q128 q190 :); have q192 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 Vertex Vertex q114) _ q191 :);
                  have q193 := (@Transfer.Prog.models_push q109.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q73 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                  Type) q4 Transfer.Prog.empty Row) q32) q115 (fun i => ⟨⟨PUnit.unit, Fin (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i))))))⟩, Fin (q2 (q9.run (q12.run
                  (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool⟩) (fun i => (fun r i_1 => if i_1 ∈ q10 (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) then (q36 (q41.run (q60.run (q87.run
                  (q109.run i)))), q110 i).1 r i_1 else (q36 (q41.run (q60.run (q87.run (q109.run i)))), q110 i).2.1 r i_1, (q36 (q41.run (q60.run (q87.run (q109.run i)))), q110 i).2.2).1) q125 q192 :);
                  have q194 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Row _ row _ (fun i => q42 (q60.run (q87.run (q109.run i)))) q193 (@Rep.reidx _ _ _ row _ (@Rep.reidx _ _ _ row _
                  (@Rep.reidx _ _ _ row q42 q43 q60) q87) q109) :); have q195 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Row q32 q115 row) _ q194 :); have q196 := (@Transfer.Prog.models_push q109.stage
                  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q77 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Col) Bit) q116 (fun i =>
                  ⟨⟨PUnit.unit, Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i))))))))⟩, Bool⟩) (fun i => (fun r i_1 => if i_1 ∈ q10 (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) then (q36 (q41.run
                  (q60.run (q87.run (q109.run i)))), q110 i).1 r i_1 else (q36 (q41.run (q60.run (q87.run (q109.run i)))), q110 i).2.1 r i_1, (q36 (q41.run (q60.run (q87.run (q109.run i)))), q110 i).2.2).1 (q42 (q60.run (q87.run
                  (q109.run i))))) q120 q195 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Col _ i _ (fun i => q13 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) q196 (Rep.reidx q197 q109) :);
                  have q199 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Col Bit q116 i) _ q198 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Vertex _ x' _ (fun i => q61 (q87.run (q109.run i))) q130
                  (@Rep.reidx _ _ _ x' _ (@Rep.reidx _ _ _ x' q61 q62 q87) q109) :); have q204 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) World _ z _ q110 q203 q111 :); have q205 := (Transfer.Prog.rep_read _ _ _ _ _
                  (@ipair._proof_1 Vertex World x' z) _ q204 :); have q206 := (@Transfer.Prog.models_push q109.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q112 (Transfer.Prog.push
                  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q112 World) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                  Type) q4 Transfer.Prog.empty q112) World) q113) (ipair x' z) (fun i => ⟨⟨⟨PUnit.unit, (Fin (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin
                  (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool) × (Fin (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin
                  (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool) × (Fin (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin
                  (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool)⟩, (Fin (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin
                  (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool) × (Fin (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) → Fin
                  (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool)⟩, fun z => (fun r i_1 => if i_1 ∈ q10 (q12.run (q35.run (q41.run (q60.run (q87.run
                  (q109.run i)))))) then z.1 r i_1 else z.2.1 r i_1, z.2.2)⟩) (fun i => (q61 (q87.run (q109.run i)), q110 i)) q184 q205 :); have q207 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q112 World q113
                  (ipair x' z)) _ q206 :); have q208 := (@Transfer.Prog.models_push q109.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj Vertex Vertex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                  Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Vertex) Vertex) q200 (fun i => ⟨⟨PUnit.unit, Fin (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run
                  (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool⟩, Fin (q15 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) × Fin (q17 (q35.run (q41.run
                  (q60.run (q87.run (q109.run i)))))) → Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool⟩) (fun i => (fun r i_1 => if i_1 ∈ q10 (q12.run (q35.run (q41.run (q60.run (q87.run
                  (q109.run i)))))) then (q61 (q87.run (q109.run i)), q110 i).1 r i_1 else (q61 (q87.run (q109.run i)), q110 i).2.1 r i_1, (q61 (q87.run (q109.run i)), q110 i).2.2)) q128 q207 :);
                  have q209 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 Vertex Vertex q200) _ q208 :); have q210 := (@Transfer.Prog.models_push q109.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q73
                  (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Row) q32) q201 (fun i => ⟨⟨PUnit.unit, Fin (q15 (q35.run (q41.run (q60.run (q87.run
                  (q109.run i)))))) × Fin (q17 (q35.run (q41.run (q60.run (q87.run (q109.run i))))))⟩, Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))))) → Bool⟩) (fun i => (fun r i_1 => if i_1 ∈ q10 (q12.run
                  (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) then (q61 (q87.run (q109.run i)), q110 i).1 r i_1 else (q61 (q87.run (q109.run i)), q110 i).2.1 r i_1, (q61 (q87.run (q109.run i)), q110 i).2.2).1) q125 q209 :);
                  have q211 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Row _ row _ (fun i => q42 (q60.run (q87.run (q109.run i)))) q210 (@Rep.reidx _ _ _ row _ (@Rep.reidx _ _ _ row _
                  (@Rep.reidx _ _ _ row q42 q43 q60) q87) q109) :); have q212 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Row q32 q201 row) _ q211 :); have q213 := (@Transfer.Prog.models_push q109.stage
                  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q77 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Col) Bit) q202 (fun i =>
                  ⟨⟨PUnit.unit, Fin (q2 (q9.run (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i))))))))⟩, Bool⟩) (fun i => (fun r i_1 => if i_1 ∈ q10 (q12.run (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) then (q61 (q87.run
                  (q109.run i)), q110 i).1 r i_1 else (q61 (q87.run (q109.run i)), q110 i).2.1 r i_1, (q61 (q87.run (q109.run i)), q110 i).2.2).1 (q42 (q60.run (q87.run (q109.run i))))) q120 q212 :);
                  have q214 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Col _ i _ (fun i => q13 (q35.run (q41.run (q60.run (q87.run (q109.run i)))))) q213 (Rep.reidx q197 q109) :); have q215 := (Transfer.Prog.rep_read _ _ _ _ _
                  (@ieval._proof_1 Col Bit q202 i) _ q214 :); have q216 := (Transfer.tr_eq _ _ (ieval q116 i) (ieval q202 i) _ _ q199 q215 :); have q219 := (fun (q217 : ShelfModel.Sample) => q0 _ _ _ _ _ _ _ _ (q88 (q109.run q217))
                  (q110 q217) :); (Transfer.doneBase q109.stage _ (Transfer.finish _ _ q216 q219) :) :); (Transfer.discharge _ _ World _ _ q108 q221 :) :); (Transfer.dischargeProof _ _ _ k _ (Transfer.tr_arrow _ _ _ _ q67 q86) q222 :) :);
                  (Transfer.discharge _ _ Vertex _ _ q59 q224 :) :); (Transfer.discharge _ _ Row _ _ q40 q225 :) :); (Transfer.discharge _ _ Vertex _ _ q34 q226 :) :); (Transfer.dischargeFixed _ _ _ _ _
                  (@Transfer.tr_std q12.stage Type ℕ) q227 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℕ) q229 :) :); (Transfer.discharge _ _ Col _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q9))) q231 :) :); (Transfer.discharge _ _ Mask _ _ q8 q233 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q234 :)
                exact Transfer.doneClose _ _ q236); clear x x' c z u e row i m k; intro capture capture i capture capture x row x' k z); dsimp; split <;> simp_all

abbrev Take := Time ×ᵢ Stream ×ᵢ Flip

set_option maxHeartbeats 4000000 in
theorem render : ∃ W Z, Print Y r W Z := by
  have ly : Legal Y := h.legal
  let read (t : Take) S := shortRead Y S (ifst t) (ifst (isnd t)) (isnd (isnd t))
  let F (a : Mask ×ᵢ Vertex) (z : Take ×ᵢ World) :=
    read (ifst z) (ifst a) (splice deck (ipair (isnd a) (isnd z)))
  have lf : Legal F := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_shortRead J_1) (legal_auto V J_1)) (ly J_1)) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Mask) Vertex) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
    (plot_id J_1)))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Time) (Stream ×ᵢ Flip)) J_1) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Take) World) J_1) ‹Plot x_1›))))) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Stream) Flip) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
    (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Time) (Stream ×ᵢ Flip)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ =>
    ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Type) (GermKit.U.standard Type) Transfer.Prog.empty Take) World) J_1) ‹Plot x_1›))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
                            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                              (GermKit.U.standard Type) Transfer.Prog.empty Stream) Flip) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
                              ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                              (GermKit.U.standard Type) Transfer.Prog.empty Time) (Stream ×ᵢ Flip)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
                              (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                              (GermKit.U.standard Type) Transfer.Prog.empty Take) World) J_1) ‹Plot x_1›))))))) (Plot.app (legal_ieval_const (splice deck) J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Vertex) World) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Mask) Vertex) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Take) World) J_1) ‹Plot x_1›)))))
  have m : ledgerD.Mod (dust r).val⁻¹ := by
    have p := h.charge.pays; have c := h.charge.coarse
    unfold dust
    unfold ledgerD at *
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast cols
     let q3 := Scale.res G q2
     let q4 := (Scale.R.val (r / q3 ^ 8))⁻¹
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.one q7
     have q9 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
     let q10 := Q 510000000
     have q11 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509999999) q10 q8) (@Iff.refl _) (Q_gap q9)
     let q12 := Scale.v (QS 510000000)
     have q13 := Tropic.Step.cmp_link q7 q12 q10 q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
     let q14 := Tropic.Mag.join q7 (Scale.v G) q12
     let q15 := Scale.R.val q3
     let q16 := q2 - q15
     let q17 := Scale.R.val r / Scale.R.val (q3 ^ 8)
     let q18 : (Hy ℝ) := hnatCast Current.base
     let q19 := q18 ^ 100
     let q20 := Slack 700000000
     let q21 := Slack 0
     let q22 : (Tropic.Basis q7) := { base := 4863, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q16) fun h => q8) (Tropic.fork q7 2 (fun h => q15) fun h => q15 ^ 8)) (Tropic.fork q7 5
                                        (Tropic.fork q7 4 (fun h => Tropic.Op.inv q7 (q15 ^ 8)) fun h => Scale.R.val r) (Tropic.fork q7 6 (fun h => q17) (Tropic.fork q7 7 (fun h => q4) fun h => Tropic.Step.cost q7 q10)))) (Tropic.fork q7 13
       (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q10) fun h => q2) (Tropic.fork q7 11 (fun h => q18) (Tropic.fork q7 12 (fun h => q19) fun h => q20))) (Tropic.fork q7 15 (Tropic.fork q7 14 (fun h => q21) fun h =>
       Tropic.Step.cost q7 q20) (Tropic.fork q7 16 (fun h => Tropic.Op.sub q7 q21 q10) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 q18 q20) fun h => Tropic.Op.sub q7 q2 q19)))) }
     have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q22 1 q8 4863 rfl rfl)
     have q24 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q23)
     let q26 := Tropic.Step.two q7
     have q27 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509999999) q20 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
     have q29 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q22 15 _ 4863 rfl rfl) (Tropic.Mag.rootMark q7 q20)
     have q30 := Tropic.Mag.ofUnit _ _ q20 _ q23
     have q33 := fun (q31 : Tropic.Good q7 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q7 true true q20) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q20) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q7 q20 true q31)
     have q34 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q7 q22 13 q20 4863 rfl rfl) _ _ (@Tropic.spot_intro q7 q22 15 _ 4863 rfl rfl) (Tropic.Step.cost_lb q7 q20) q33 (Tropic.Mag.twoMark q7 q20)
     have q37 := And.right (And.right (And.right (Slack_growth 700000000)))
     have q38 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q21 q10)) (Tropic.Op.eqSub q7 q21 q10) q37
     have q39 := Tropic.Lin.ofGood _ _ false q21 true _ _ (@Tropic.spot_intro q7 q22 16 _ 4863 rfl rfl) q38
     have q42 := @Nat.le_of_ble_eq_true (Nat.succ 0) 700000000 rfl
     have q43 := @Iff.mp _ (¬Tropic.Cmp q7 q20 q21 q8) (@Iff.refl _) (Slack_gap q42)
     have q45 := fun (q35 : ¬Tropic.Cmp q7 q26 q21 q10) => have q36 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q22 9 q10 4863 rfl rfl) q35 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 4863 9))) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 16))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q22 _ q21 _ (@Tropic.Lin.radd q7 q22 _ _
       (@Tropic.spot_intro q7 q22 16 _ 4863 rfl rfl) q10 _ (Tropic.spot_intro q7 q22 9 q10 4863 rfl rfl) q21 _ (Tropic.spot_intro q7 q22 14 q21 4863 rfl rfl) (@Tropic.Op.subRow q7 q21 q10))) _ q40 :);
       (Tropic.Lin.finish q7 q22 false q21 true (Tropic.Pack.spot (Nat.pow 4863 14)) (Tropic.spot_intro q7 q22 14 q21 4863 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4863 16)) (Tropic.Pack.spot
          (Nat.pow 4863 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 16))))) q41 0
          (@Tropic.checked q7 q22 _ 4863 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q43) :)
     have q46 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 14 q21 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 9 q10 4863 rfl rfl) (Classical.byContradiction q45) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q7 q20)
     have q50 := Tropic.checked q7 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4863 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4863 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4863 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 13)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 4863 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4863 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 9)))))))) 4863 rfl rfl
     have q52 := fun (q28 : Tropic.Cmp q7 q26 q10 q20) => have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 9 q10 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 13 q20 4863 rfl rfl) q28 (Tropic.Step.cmp_z _ _ _ _ q11)
       (Tropic.Mag.twoMark q7 q20) :); have q48 := (Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.plus _ _ _ _ q46 _ q47) :); have q49 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q30 _ q29) _ q48 :);
       have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q22 1 q8 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 14 q21 4863 rfl rfl) q43 q13 _ q49 q50 :); (Tropic.Mag.finish _ _ q51 :)
     have q53 := Tropic.Mag.strong _ _ (Q 509999999) _ _ _ (Tropic.spot_intro q7 q22 13 q20 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 9 q10 4863 rfl rfl) q52 q33
     have q57 := fun (q25 : Tropic.Cmp q7 q26 (Tropic.Step.cost q7 q10) q8) => have q54 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q22 _ q26 _ _ (@Tropic.spot_intro q7 q22 8 _ 4863 rfl rfl) q8 _
       (Tropic.spot_intro q7 q22 1 q8 4863 rfl rfl) q25 (@Tropic.Step.cmp_link q7 q26 q10 _ (@Tropic.Step.cost_lb q7 q10) (Tropic.Step.cmp_z _ _ _ _ q11)) (@Tropic.Mag.twoMark q7 _)) _ q53 :); have q55 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q7 q22 _ q26 q10 _ (Tropic.spot_intro q7 q22 9 q10 4863 rfl rfl) _ _ (@Tropic.spot_intro q7 q22 8 _ 4863 rfl rfl) (@Tropic.Step.cost_lb q7 q10) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.twoMark q7 _)) _ q54 :);
       have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q22 1 q8 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 13 q20 4863 rfl rfl) q27 q13 _ q55 (@Tropic.checked q7 q22 _ 4863 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :)
     have q58 := Tropic.Mag.weak _ _ _ q26 _ _ (@Tropic.spot_intro q7 q22 8 _ 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 9 q10 4863 rfl rfl) (Tropic.Step.cost_ub _ _ q57) (@Tropic.Step.cmp_link q7 q26 q10 _ (@Tropic.Step.cost_lb q7 q10)
       (Tropic.Step.cmp_z _ _ _ _ q11)) (Tropic.Mag.twoMark q7 q14)
     have q59 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q14)
     have q60 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 9 q10 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 1 q8 4863 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11) q59
     have q61 := Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q58 _ q60)
     have q62 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 8 _ 4863 rfl rfl) _ q61 (@Tropic.checked q7 q22 _ 4863 rfl rfl)
     have q63 := Tropic.spot_intro q7 q22 8 (Tropic.Step.cost q7 q10) 4863 rfl rfl
     have q64 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q63 q62) 100
     have q65 := Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.times q7 q22 q14 _ (@Tropic.Mag.weak q7 q22 q14 q26 q10 _ (Tropic.spot_intro q7 q22 9 q10 4863 rfl rfl) _ _ q63 (@Tropic.Step.cost_lb q7 q10) (Tropic.Step.cmp_z _ _ _ _ q11)
       (Tropic.Mag.twoMark q7 q14)) 100)
     have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q8 4863 rfl rfl))) _ q65
     have q68 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q7 q22 _ (@Tropic.Lin.radd q7 q22 _ _ (@Tropic.spot_intro q7 q22 17 _ 4863 rfl rfl) q20 _ (Tropic.spot_intro q7 q22 13 q20 4863 rfl rfl) q18 _
       (Tropic.spot_intro q7 q22 11 q18 4863 rfl rfl) (@Tropic.Op.subRow q7 q18 q20)))
     have q70 := Tropic.spot_intro q7 q22 17 (Tropic.Op.sub q7 q18 q20) 4863 rfl rfl
     have q71 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q18 q20) base_cast)
     have q74 := fun (q67 : ¬Tropic.Cmp q7 q26 q20 q18) => have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q22 11 q18 4863 rfl rfl) q67 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 4863 11))) q69 (Tropic.Pack.spot (Nat.pow 4863 17)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q70 q71) :);
       (Tropic.Lin.finish q7 q22 true q20 true (Tropic.Pack.spot (Nat.pow 4863 13)) (Tropic.spot_intro q7 q22 13 q20 4863 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4863 17))
          (Tropic.Pack.spot (Nat.pow 4863 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 11))) (Tropic.Pack.spot (Nat.pow 4863 17))))
          (Tropic.Lin.plus _ _ _ _ _ q68 _ q72) 0 (@Tropic.checked q7 q22 _ 4863 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q20) (@And.left _ _ (Slack_growth 700000000))) :)
     have q75 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q33
     have q76 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q22 11 q18 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 12 q19 4863 rfl rfl) _ rfl q75
     have q79 := Tropic.spot_intro q7 q22 18 (Tropic.Op.sub q7 q2 q19) 4863 rfl rfl
     have q80 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 q19) cols_cast)
     have q85 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q7 q22 _ (@Tropic.Lin.radd q7 q22 _ _ q79 q19 _ (Tropic.spot_intro q7 q22 12 q19 4863 rfl rfl) q2 _ (Tropic.spot_intro q7 q22 10 q2 4863 rfl rfl)
       (@Tropic.Op.subRow q7 q2 q19)))
     have q87 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 q19) cols_cast)
     have q91 := fun (q89 : Tropic.Good q7 true true q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q33 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q18 q19 99 rfl) (@Tropic.Step.sign_zero q7 q19
       (@Tropic.Step.pow_even q7 q18 q19 50 rfl) q89))
     have q93 := fun (q84 : ¬Tropic.Cmp q7 q26 q19 q2) => have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q22 10 q2 4863 rfl rfl) q84 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 4863 10))) q86 (Tropic.Pack.spot (Nat.pow 4863 18)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q79 q87) :);
       (Tropic.Lin.finish q7 q22 true q19 true (Tropic.Pack.spot (Nat.pow 4863 12)) (Tropic.spot_intro q7 q22 12 q19 4863 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4863 18))
          (Tropic.Pack.spot (Nat.pow 4863 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 10))) (Tropic.Pack.spot (Nat.pow 4863 18))))
          (Tropic.Lin.plus _ _ _ _ _ q85 _ q88) 0 (@Tropic.checked q7 q22 _ 4863 rfl rfl) q91 :)
     have q96 := fun (q94 : Tropic.Good q7 false false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q33 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q18 q19 99 rfl) q94)
     have q99 := fun (q83 : Tropic.Good q7 true true q2) => have q97 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast cols) q83 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q93) q96 q97 :)
     have q101 := fun (q77 : ¬Tropic.Cmp q7 q26 q2 q19) => have q78 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q22 12 q19 4863 rfl rfl) q77 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 4863 12))) q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 18))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q79 q80) :); have q82 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q22 _ q2 _ (@Tropic.Lin.radd q7 q22 _ _
       (@Tropic.spot_intro q7 q22 18 _ 4863 rfl rfl) q19 _ (Tropic.spot_intro q7 q22 12 q19 4863 rfl rfl) q2 _ (Tropic.spot_intro q7 q22 10 q2 4863 rfl rfl) (@Tropic.Op.subRow q7 q2 q19))) _ q81 :);
       (Tropic.Lin.finish q7 q22 true q2 true (Tropic.Pack.spot (Nat.pow 4863 10)) (Tropic.spot_intro q7 q22 10 q2 4863 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4863 18)) (Tropic.Pack.spot
          (Nat.pow 4863 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 18))))) q82 0
          (@Tropic.checked q7 q22 _ 4863 rfl rfl) q99 :)
     have q102 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q93) q96
     have q103 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 10 q2 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 12 q19 4863 rfl rfl) (Classical.byContradiction q101) q102 (Tropic.Mag.twoMark q7 q14)
     have q104 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q76) _ q103
     have q107 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q18 q20) base_cast)
     have q113 := fun (q110 : Tropic.Good q7 true true q18) => have q111 := (Tropic.Step.sign_zero q7 q18 (trop_hnatCast (SlackN 700000000)) q110 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q33 q111 :)
     have q115 := fun (q105 : ¬Tropic.Cmp q7 q26 q18 q20) => have q106 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q22 13 q20 4863 rfl rfl) q105 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 4863 13))) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 17))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q70 q107) :); have q109 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q22 _ q18 _
       (@Tropic.Lin.radd q7 q22 _ _ q70 q20 _ (Tropic.spot_intro q7 q22 13 q20 4863 rfl rfl) q18 _ (Tropic.spot_intro q7 q22 11 q18 4863 rfl rfl) (@Tropic.Op.subRow q7 q18 q20))) _ q108 :);
       (Tropic.Lin.finish q7 q22 true q18 true (Tropic.Pack.spot (Nat.pow 4863 11)) (Tropic.spot_intro q7 q22 11 q18 4863 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4863 17)) (Tropic.Pack.spot
          (Nat.pow 4863 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 17))))) q109 0
          (@Tropic.checked q7 q22 _ 4863 rfl rfl) q113 :)
     have q116 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 11 q18 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 13 q20 4863 rfl rfl) (Classical.byContradiction q115) q75 (Tropic.Mag.twoMark q7 q14)
     have q117 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q116 100) _ (@Tropic.Mag.times q7 q22 q14 _ (@Tropic.Mag.strong q7 q22 q14 q26 q20 _ (Tropic.spot_intro q7 q22 13 q20 4863 rfl rfl) q10 _
       (Tropic.spot_intro q7 q22 9 q10 4863 rfl rfl) q52 q33) 100)
     have q118 := Tropic.Mag.plus _ _ _ _ q66 _ (Tropic.Mag.plus _ _ _ _ q104 _ q117)
     have q126 := Tropic.spot_intro q7 q22 5 (Scale.R.val r) 4863 rfl rfl
     have q135 := Iff.refl (¬Scale.Tiny (QS 510000000) (Scale.R.val r))
     have q137 := fun (q134 : ¬Tropic.Cmp q7 q12 q8 (Scale.R.val r)) => @Iff.mp _ (¬¬Grow q12 1 (Scale.R.val r)) q135 p (@Iff.mpr _ _ (@Iff.refl _) q134)
     have q138 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 1 q8 4863 rfl rfl) _ _ q126 (Classical.byContradiction q137) q13 q59
     have q139 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q14)
     have q140 := Tropic.spot_intro q7 q22 3 (q15 ^ 8 :) 4863 rfl rfl
     have q149 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q7 q22 _ (@Tropic.Lin.radd q7 q22 q16 _ (@Tropic.spot_intro q7 q22 0 q16 4863 rfl rfl) q15 _ (Tropic.spot_intro q7 q22 2 q15 4863 rfl rfl) q2 _
       (Tropic.spot_intro q7 q22 10 q2 4863 rfl rfl) (@Tropic.Op.subRow q7 q2 q15)))
     have q152 := Tropic.Step.inv_good q7 (q15 ^ 8 :) (Tropic.Op.inv q7 (q15 ^ 8) :) rfl false false
     let q158 := Tropic.Mag.join q7 q12 q20
     have q161 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q158)
     have q162 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 1 q8 4863 rfl rfl) _ _ q126 (Classical.byContradiction q137) q13 q161
     have q179 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q158)
     have q180 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q22 15 _ 4863 rfl rfl) q179
     have q181 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q180 800) _ (@Tropic.Mag.times q7 q22 q158 _ (@Tropic.Mag.weak q7 q22 q158 q26 q20 _ (Tropic.spot_intro q7 q22 13 q20 4863 rfl rfl) _ _
       (@Tropic.spot_intro q7 q22 15 _ 4863 rfl rfl) (Tropic.Step.cost_lb q7 q20) q33 (@Tropic.Mag.twoMark q7 q158)) 800)
     have q197 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 9 q10 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 1 q8 4863 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11) q161
     have q198 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 14 q21 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 9 q10 4863 rfl rfl) (Classical.byContradiction q45) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q7 q158)
     have q199 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q22 1 q8 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 14 q21 4863 rfl rfl) q43 q13 _ (Tropic.Mag.plus _ _ _ _ q197 _ q198) (@Tropic.checked q7 q22 _ 4863 rfl rfl)
     have q214 := fun (q1 : ¬Scale.Mod (QS 510000000) q4) => have q124 := (fun (q120 : (Tropic.Good q7 false false (q15 ^ 8) :)) => have q121 := (Iff.mpr (@Tropic.Step.inv_good q7 _ _ rfl _ _) q120 :); have q122 := (Tropic.Step.prod_right _
       (Scale.R.val r) _ q17 (Tropic.Op.divRow q7 (Scale.R.val r) (q15 ^ 8 :)) q121 :); have q123 := (Iff.mpr (Tropic.Step.inv_good q7 q17 q4 rfl false false) q122 :); (Tropic.Step.cmp_z q7 q12 q4 q8 q1 q123 :) :);
       have q125 := (Tropic.Mag.ofInv _ _ _ _ (@Tropic.spot_intro q7 q22 3 _ 4863 rfl rfl) _ _ (@Tropic.spot_intro q7 q22 4 _ 4863 rfl rfl) rfl q124 :); have q129 := (fun (q127 : Tropic.Good q7 false false q17) =>
       Tropic.Step.cmp_z q7 q12 q4 q8 q1 (@Iff.mpr _ _ (Tropic.Step.inv_good q7 q17 q4 rfl false false) q127) :); have q130 := (Tropic.Mag.ofMul _ _ _ _ q126 _ _ (@Tropic.spot_intro q7 q22 4 _ 4863 rfl rfl) _ _
       (Tropic.spot_intro q7 q22 6 q17 4863 rfl rfl) (Tropic.Op.divRow q7 (Scale.R.val r) (q15 ^ 8 :)) q129 :); have q131 := (Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q130) :); have q132 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.ofUnit _ _ q14 _ q125) _ q131 :); have q133 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q23) _ q132 :); have q141 := (Tropic.Mag.weak _ _ _ _ _ _ q140 _ _ (Tropic.spot_intro q7 q22 1 q8 4863 rfl rfl)
       (@Scale.R.mod G (q3 ^ 8 :)) q124 q139 :); have q142 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q22 q14 _ (@Tropic.Mag.negUnit q7 q22 _ (@Tropic.Mag.ofInv q7 q22 q17 _ (Tropic.spot_intro q7 q22 6 q17 4863 rfl rfl) q4 _
       (Tropic.spot_intro q7 q22 7 q4 4863 rfl rfl) rfl q129))) _ (Tropic.Mag.plus _ _ _ _ q138 _ q141) :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q22 1 q8 4863 rfl rfl) _ _
       (Tropic.spot_intro q7 q22 7 q4 4863 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q133 _ q142) (@Tropic.checked q7 q22 _ 4863 rfl rfl) :); have q145 := (fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) =>
       have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 1 q8 4863 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 10 q2 4863 rfl rfl) q5 q13 _ q118 (@Tropic.checked q7 q22 _ 4863 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q119 q143) :) :); have q146 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q145) :); have q147 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q146 :);
       have q156 := (fun (q151 : Tropic.Good q7 false false q15) => have q153 := (@Iff.mpr (Tropic.Good q7 false false (q15 ^ 8) :) (Tropic.Good q7 false false q15) (@Tropic.Step.pow_zero_link q7 q15 _ 7 rfl) q151 :);
       have q154 := (Tropic.Step.prod_right _ (Scale.R.val r) _ q17 (Tropic.Op.divRow q7 (Scale.R.val r) (q15 ^ 8 :)) (Iff.mpr q152 q153) :); have q155 := (Iff.mpr (Tropic.Step.inv_good q7 q17 q4 rfl false false) q154 :);
       (Tropic.Step.cmp_z q7 q12 q4 q8 q1 q155 :) :); have q157 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q22 2 q15 4863 rfl rfl) _ _ q140 _ rfl q156 :); have q159 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q158 _ q157) _
       (Tropic.Mag.ofUnit _ _ q158 _ q125) :); have q160 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q22 _ _ (@Tropic.Mag.ofUnit q7 q22 _ _ q23) 2) _ q159 :); have q163 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q22 q158 _
       (@Tropic.Mag.negUnit q7 q22 _ (@Tropic.Mag.ofInv q7 q22 q17 _ (Tropic.spot_intro q7 q22 6 q17 4863 rfl rfl) q4 _ (Tropic.spot_intro q7 q22 7 q4 4863 rfl rfl) rfl q129))) _ q162 :); have q164 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q7 q22 q158 _ (Tropic.Mag.negUnit _ _ _ q130)) _ q163 :); have q201 := (fun (q150 : Tropic.Cmp q7 q26 q15 q2) => have q172 := (fun (q170 : Tropic.Good q7 true true q2) => have q171 := (Tropic.Step.sign_zero q7 q2
       (trop_hnatCast cols) q170 :); (Tropic.Step.cmp_link _ _ _ _ q150 q156 q171 :) :); have q174 := (fun (q166 : ¬Tropic.Cmp q7 q26 q2 q19) => have q167 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q7 q22 12 q19 4863 rfl rfl) q166 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 12))) q167 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 18)))
       (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q79 q80) :); have q169 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q22 _ q2 _ (@Tropic.Lin.radd q7 q22 _ _ q79 q19 _ (Tropic.spot_intro q7 q22 12 q19 4863 rfl rfl) q2 _
       (Tropic.spot_intro q7 q22 10 q2 4863 rfl rfl) (@Tropic.Op.subRow q7 q2 q19))) _ q168 :); (Tropic.Lin.finish q7 q22 true q2 true (Tropic.Pack.spot (Nat.pow 4863 10)) (Tropic.spot_intro q7 q22 10 q2 4863 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4863 18)) (Tropic.Pack.spot (Nat.pow 4863 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 4863 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 18))))) q169 0 (@Tropic.checked q7 q22 _ 4863 rfl rfl) q172 :) :); have q176 := (fun (q165 : Tropic.Good q7 false false q18) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q174) (Tropic.Step.cmp_link _ _ _ _ q150 q156) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q7 q18 q19 99 rfl) q165) :); have q177 := (Tropic.Mag.ofPow _ _ _ _
       (Tropic.spot_intro q7 q22 11 q18 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 12 q19 4863 rfl rfl) _ rfl q176 :); have q178 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q158 _ q177) 8 :); have q188 := (fun
       (q186 : Tropic.Good q7 true true q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q174) (Tropic.Step.cmp_link _ _ _ _ q150 q156) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q7 q18 q19 99 rfl)
       (@Tropic.Step.sign_zero q7 q18 (trop_hnatCast (SlackN 700000000)) q186)) :); have q190 := (fun (q182 : ¬Tropic.Cmp q7 q26 q18 q20) => have q183 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q7 q22 13 q20 4863 rfl rfl) q182 :); have q184 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 13))) q183 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 17)))
       (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q70 q107) :); have q185 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q22 _ q18 _ (@Tropic.Lin.radd q7 q22 _ _ q70 q20 _ (Tropic.spot_intro q7 q22 13 q20 4863 rfl rfl) q18 _
       (Tropic.spot_intro q7 q22 11 q18 4863 rfl rfl) (@Tropic.Op.subRow q7 q18 q20))) _ q184 :); (Tropic.Lin.finish q7 q22 true q18 true (Tropic.Pack.spot (Nat.pow 4863 11)) (Tropic.spot_intro q7 q22 11 q18 4863 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4863 17)) (Tropic.Pack.spot (Nat.pow 4863 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 4863 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 17))))) q185 0 (@Tropic.checked q7 q22 _ 4863 rfl rfl) q188 :) :); have q191 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 11 q18 4863 rfl rfl) _ _
       (Tropic.spot_intro q7 q22 13 q20 4863 rfl rfl) (Classical.byContradiction q190) q176 (Tropic.Mag.twoMark q7 q158) :); have q192 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q22 q158 _ (@Tropic.Mag.weak q7 q22 q158 q26 q2 _
       (Tropic.spot_intro q7 q22 10 q2 4863 rfl rfl) q19 _ (Tropic.spot_intro q7 q22 12 q19 4863 rfl rfl) (Classical.byContradiction q174) (Tropic.Step.cmp_link _ _ _ _ q150 q156) (@Tropic.Mag.twoMark q7 q158)) 8) _
       (Tropic.Mag.times _ _ _ _ q191 800) :); have q193 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q22 q158 _ (@Tropic.Mag.weak q7 q22 q158 q26 q15 _ (Tropic.spot_intro q7 q22 2 q15 4863 rfl rfl) q2 _
       (Tropic.spot_intro q7 q22 10 q2 4863 rfl rfl) q150 q156 (@Tropic.Mag.twoMark q7 q158)) 8) _ q192 :); have q194 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q178 _ q181) _ q193 :); have q195 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q160 _ q164) _ q194 :); have q196 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q22 1 q8 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 7 q4 4863 rfl rfl) q1 q13 _ q195
       (@Tropic.checked q7 q22 _ 4863 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q196 q199) :) :); have q202 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q22 10 q2 4863 rfl rfl) q201 :);
       have q206 := (fun (q148 : ¬Tropic.Cmp q7 q26 q15 q16) => have q203 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q22 0 q16 4863 rfl rfl) q148 :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 4863 10))) q202 (Tropic.Pack.spot (Nat.pow 4863 0)) q203 :); (Tropic.Lin.finish q7 q22 false q15 true (Tropic.Pack.spot (Nat.pow 4863 2)) (Tropic.spot_intro q7 q22 2 q15 4863 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4863 0)) (Tropic.Pack.spot (Nat.pow 4863 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4863 10))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 4863 10))) (Tropic.Pack.spot (Nat.pow 4863 0)))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q204) 0 (@Tropic.checked q7 q22 _ 4863 rfl rfl) q156 :) :); have q207 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q206) q156 :); have q208 := (Tropic.Mag.strong _ _ q14 _ _ _ (Tropic.spot_intro q7 q22 1 q8 4863 rfl rfl) _ _ (Tropic.spot_intro q7 q22 7 q4 4863 rfl rfl) q1 q13 :); have q209 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q7 q22 q14 _ (@Tropic.Mag.negUnit q7 q22 _ (@Tropic.Mag.ofInv q7 q22 q17 _ (Tropic.spot_intro q7 q22 6 q17 4863 rfl rfl) q4 _ (Tropic.spot_intro q7 q22 7 q4 4863 rfl rfl) rfl q129))) _ q208 :);
       have q210 := (Tropic.Mag.plus _ _ _ _ q138 _ (@Tropic.Mag.plus q7 q22 q14 _ (@Tropic.Mag.times q7 q22 q14 _ (@Tropic.Mag.strong q7 q22 q14 _ q16 _ (Tropic.spot_intro q7 q22 0 q16 4863 rfl rfl) q8 _
       (Tropic.spot_intro q7 q22 1 q8 4863 rfl rfl) q147 q207) 7) _ (@Tropic.Mag.times q7 q22 q14 _ (@Tropic.Mag.weak q7 q22 q14 q26 q15 _ (Tropic.spot_intro q7 q22 2 q15 4863 rfl rfl) q16 _ (Tropic.spot_intro q7 q22 0 q16 4863 rfl rfl)
       (Classical.byContradiction q206) q156 (Tropic.Mag.twoMark q7 q14)) 8)) :); have q211 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q22 q14 _ (@Tropic.Mag.plus q7 q22 q14 _ (@Tropic.Mag.times q7 q22 q14 _ q24 6) _
       (@Tropic.Mag.ofUnit q7 q22 q14 _ q157)) _ q132) _ (Tropic.Mag.plus _ _ _ _ q209 _ q210) :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 4863 rfl rfl) _ _
       (@Tropic.spot_intro _ _ 1 _ 4863 rfl rfl) q147 q207 _ q211 (@Tropic.checked q7 q22 _ 4863 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q212 q143) :)
     exact Classical.byContradiction q214)
  obtain ⟨W,Z,w,n,u,lz,z,k,d⟩ :=
    freeze h.charge.coarse h.charge.dim F lf (fun _ _ => h.unit ..) (dust r) h.dust_pos m
  refine ⟨W,fun S x => Z (ipair S x), w,n,u,by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (lz J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
                                                 ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push
                                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Mask) Vertex) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                 (plot_id J_1)))) ‹Plot x_1›)),fun _ _ => z _, ?_, ?_⟩
  · intro S x y c; apply k
    funext z; unfold F read; simpa using
      h.vp S x y c (ifst (ifst z)) (ifst (isnd (ifst z))) (isnd (isnd (ifst z))) (isnd z)
  intro S T p c
  unfold d2
  let f (t : Take) z := e (read t S z) (read t T (act p z))
  have lf' : Legal f := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (legal_e J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                             (legal_shortRead J_1) (legal_auto V J_1)) (ly J_1)) (legal_auto S J_1)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
                             (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Time) (Stream ×ᵢ Flip)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                             (plot_id J_1)))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                             ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                             (GermKit.U.standard Type) Transfer.Prog.empty Stream) Flip) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
                             ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                             (GermKit.U.standard Type) Transfer.Prog.empty Time) (Stream ×ᵢ Flip)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))) (Transfer.Prog.plot_read
                             ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                             ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Stream) Flip) J_1) (Transfer.Prog.plot_read
                             ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                             ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Time) (Stream ×ᵢ Flip)) J_1) (Plot.app
                             (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_shortRead J_1) (legal_auto V J_1))
    (ly J_1)) (legal_auto T J_1)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty Time) (Stream ×ᵢ Flip)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
      (plot_id J_1)))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Stream) Flip) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Time) (Stream ×ᵢ Flip)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Stream) Flip) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Time) (Stream ×ᵢ Flip)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv World World) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty World) World) (act p)) J_1) ‹Plot x_1›)))
  have eq : ravg (fun x => ravg fun z =>
      e (F (ipair S x) z) (F (ipair T (p x)) z)) =
      ravg fun i => ravg fun w => ravg fun b =>
      ravg fun z => e (shortRead Y S i w b z) (shortRead Y T i w b (act p z)) := by
    trans ravg (fun x => ravg fun t => ravg fun z => f t (splice deck (ipair x z)))
    · congr 1; funext; rw [ravg_pair (hf := by rename_i p4_1; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_e J) (legal_auto V J)) (Plot.app (Plot.app (lf J) (legal_auto (ipair S p4_1) J)) ‹Plot x›)) (Plot.app
        (Plot.app (lf J) (legal_auto (ipair T (HEquiv.eval p p4_1)) J)) ‹Plot x›)) _]
      unfold F f; unfold compatible at c; simp [c]
    trans ravg (fun t => ravg (f t))
    · rw [ravg_swap (hf := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto World J_1)) (plot_proof fun i => testable_prod Vertex Vertex))
                                (plot_proof fun i => instHFiniteProdObj)) (plot_proof fun i => instNonemptyElProdObj)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (lf' J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
        (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (legal_ieval_const (splice deck) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ =>
        (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Vertex) World) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
        (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›))))) _]
      congr 1; funext t; exact ((sp_balanced deck).into (hf := by exact fun I => Plot.app (lf' I) (legal_auto t I)) (f t)).symm
    rw [ravg_pair (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto World J)) (plot_proof fun i => testable_prod Vertex Vertex)) (plot_proof fun i =>
                              instHFiniteProdObj)) (plot_proof fun i => instNonemptyElProdObj)) (Plot.app (lf' J) ‹Plot x›)) _]; congr 1; funext
    rw [ravg_pair (hf := by rename_i p4_1; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto World J)) (plot_proof fun i => testable_prod Vertex Vertex)) (plot_proof fun i =>
                              instHFiniteProdObj)) (plot_proof fun i => instNonemptyElProdObj)) (Plot.app (lf' J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2)
      (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Time (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Time) (Stream ×ᵢ Flip)) p4_1) J) ‹Plot x›)))) _]
    simp [f,read]
  rw [← eq, abs_le]
  constructor
  · (suffices q0 : ∀ (i : NSA.Obj.El Vertex), -dust r ≤ e ((fun x => Z (ipair S x)) i) ((fun x => Z (ipair T (HEquiv.eval p x))) i) / dim W - ravg fun z => e (F (ipair S i) z) (F (ipair T (HEquiv.eval p i)) z) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
        have q2 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
        have q3 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q2)
        have q4 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q1 q3)
        have q5 := @instHFiniteOfTestable _ q4
        have q6 := @tape_nonempty Col Row
        let q7 := HDist.measure (HDist.unif Vertex)
        have q8 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q7 q4)
        have q9 := @Display.probability _ _ _ _ _ _ q8 (-dust r) rfl
        have q16 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
        let q17 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Mask) Vertex
        let q18 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Mask q17 S
        let q24 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Mask q17 T
        have q27 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
        let q28 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv Vertex Vertex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Vertex) Vertex) p
        have q33 := fun (q10 : Probe) (q11 : NSA.Obj.El q10.obj → NSA.Obj.El Vertex) (q12 : Plot q11) => have q13 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) W q10 :); have q15 := (fun (q14 : NSA.Obj.El q10.obj) =>
          @ipair._proof_1 Mask Vertex S (q11 q14) :); have q19 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q16 q18 q10) q12 :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ (lz q10) (fun i => ipair S (q11 i))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q19) :); have q23 := (fun (q21 : NSA.Obj.El q10.obj) => @ipair._proof_1 Mask Vertex T (HEquiv.eval p (q11 q21)) :); have q26 := (fun (q25 : NSA.Obj.El q10.obj) =>
          @HEquiv.eval._proof_1 Vertex Vertex p (q11 q25) :); have q29 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q27 q28 q10) q12 :); have q30 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i =>
          HEquiv.eval p (q11 i)) (@legal_auto _ _ _ q16 q24 q10) (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 q29) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ (lz q10) (fun i => ipair T (HEquiv.eval p (q11 i)))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q30) :); (Plot.app (Plot.app (Plot.app (@legal_e G κ C q10) q13) q20) q31 :)
        let q34 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q35 := @legal_fun (NSA.Obj.El Vertex) (fun x => Scale.R G) (internalSpace Dyn) q34 (instLawElInternalSpaceDyn Vertex) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Z (ipair S i)) (Z (ipair T
          (HEquiv.eval p i)))) q33
        have q36 := @HMeasure.slim_of_testable _ q7 q4
        have q37 := @instModMassMeasure Vertex G (HDist.unif Vertex)
        have q38 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Vertex) ravg (instSummatorRElReval q7) (fun i => e (Z (ipair S i)) (Z (ipair T (HEquiv.eval p i)))) q35
        have q44 := @instTestableOfAir _ (@instAirOfSmallRoot _ instSmallRootTime)
        have q45 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
        have q46 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q45)
        have q47 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q2)
        have q48 := @testable_prod _ _ q46 (@instTestableOfAir _ q47)
        have q49 := @testable_prod _ _ (@testable_prod _ _ q44 q48) (@testable_prod _ _ q4 q4)
        have q53 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
        have q54 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have q55 := @instHFiniteProdObj _ _ (@instHFiniteArr _ _ (instHFiniteHFin rounds) q53) q54
        have q56 := @instHFiniteProdObj _ _ (instHFiniteHFin rounds) q55
        have q57 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
        have q58 := @instHFiniteArr _ _ (instHFiniteHFin cols) (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have q59 := @instHFiniteProdObj _ _ (@instHFiniteArr _ _ q57 q58) (@instHFiniteArr _ _ q57 q58)
        have q63 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
        have q64 := @instNonemptyElProdObj _ _ (@instNonemptyElArr (HFin rounds) _ q63) (@packet_nonempty (HFin rounds))
        have q65 := @instNonemptyElProdObj _ _ instNonemptyElTime q64
        have q66 := @instNonemptyElProdObj _ _ q65 (@instNonemptyElProdObj _ _ q6 q6)
        have q92 := fun (q39 : Probe) (q40 : NSA.Obj.El q39.obj → NSA.Obj.El Vertex) (q41 : Plot q40) => have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (ProdObj Take World) q39 :); have q50 := (plot_proof (fun
          (q43 : NSA.Obj.El q39.obj) => q49) :); have q51 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q39) q42) (fun (q43 : NSA.Obj.El q39.obj) => q49) q50 :); have q60 := (fun (q52 : NSA.Obj.El q39.obj) =>
          @instHFiniteProdObj _ _ q56 q59 :); have q61 := (@Plot.app _ _ _ _ _ _ _ _ q51 q60 (plot_proof q60) :); have q67 := (plot_proof (fun (q62 : NSA.Obj.El q39.obj) => q66) :); have q68 := (@Plot.app _ _ _ _ _ _ _ _ q61 (fun
          (q62 : NSA.Obj.El q39.obj) => q66) q67 :); have q90 := (fun (q69 : Probe) (q70 : NSA.Obj.El (Arr q69.obj q39.obj)) (q71 : NSA.Obj.El q69.obj → NSA.Obj.El (ProdObj Take World)) (q72 : Plot q71) => have q73 := (@legal_auto _ _ _
          (@Obj.instAllLegal G κ C) V q69 :); have q76 := (fun (q74 : NSA.Obj.El q69.obj) => @ipair._proof_1 Mask Vertex S (q40 (ieval q70 q74)) :); have q77 := (Plot.app (@legal_ieval_const q69.obj q39.obj q70 q69) (plot_id q69) :);
          have q78 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q16 q18 q69) (Plot.app (Plot.asLegal q41 q69) q77) :); have q79 := (@Plot.app _ _ _ _ _ _ _ _ (lf q69) (fun i => ipair S (q40 (ieval q70 i)))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q76 q78) :); have q80 := (Plot.app (Plot.app (@legal_e G κ C q69) q73) (Plot.app q79 q72) :); have q83 := (fun (q81 : NSA.Obj.El q69.obj) => @ipair._proof_1 Mask Vertex T (HEquiv.eval p (q40
          (ieval q70 q81))) :); have q86 := (fun (q84 : NSA.Obj.El q69.obj) => @HEquiv.eval._proof_1 Vertex Vertex p (q40 (ieval q70 q84)) :); have q87 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q27 q28 q69)
          (Plot.app (Plot.asLegal q41 q69) q77) :); have q88 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval p (q40 (ieval q70 i))) (@legal_auto _ _ _ q16 q24 q69)
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q86 q87) :); have q89 := (@Plot.app _ _ _ _ _ _ _ _ (lf q69) (fun i => ipair T (HEquiv.eval p (q40 (ieval q70 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 q88) :); (Plot.app q80
          (Plot.app q89 q72) :) :); have q91 := (@plot_fun q39 (fun i => NSA.Obj.El (ProdObj Take World)) (fun i x => Scale.R G) (internalSpace Dyn) q34 (fun i => instLawElInternalSpaceDyn (ProdObj Take World)) (fun i x =>
          Scale.instLawRWitnessInternalSpaceDyn G) (fun i z => e (F (ipair S (q40 i)) z) (F (ipair T (HEquiv.eval p (q40 i))) z)) q90 :); (Plot.app q68 q91 :)
        have q93 := @instHFiniteProdObj _ _ q56 q59
        have q94 := @legal_fun (NSA.Obj.El Vertex) (fun x => Scale.R G) (internalSpace Dyn) q34 (instLawElInternalSpaceDyn Vertex) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun z => e (F (ipair S i) z) (F (ipair T
          (HEquiv.eval p i)) z)) q92
        have q95 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Vertex) ravg (instSummatorRElReval q7) (fun i => ravg fun z => e (F (ipair S i) z) (F (ipair T (HEquiv.eval p i)) z)) q94
        have q96 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q36 q37 _ (@instSupportSupp Vertex q7)
        have q97 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q9 (Sums.sub _ (Sums.div _ (dim W) q38) q95) True.intro q0)); intro; exact (abs_le.mp (d _ _)).1
  · (suffices q0 : ∀ (i : NSA.Obj.El Vertex), (e ((fun x => Z (ipair S x)) i) ((fun x => Z (ipair T (HEquiv.eval p x))) i) / dim W - ravg fun z => e (F (ipair S i) z) (F (ipair T (HEquiv.eval p i)) z)) ≤ dust r from (by
        set_option backward.isDefEq.respectTransparency false in
        have q7 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
        let q8 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Mask) Vertex
        let q9 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Mask q8 S
        let q15 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Mask q8 T
        have q18 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
        let q19 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv Vertex Vertex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Vertex) Vertex) p
        have q23 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Vertex) (q3 : Plot q2) => have q4 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) W q1) :); have q6 := (fun (q5 : NSA.Obj.El q1.obj) =>
          @ipair._proof_1 Mask Vertex S (q2 q5) :); have q10 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q7 q9 q1) q3 :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ (lz q1) (fun i => ipair S (q2 i))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q6 q10) :); have q14 := (fun (q12 : NSA.Obj.El q1.obj) => @ipair._proof_1 Mask Vertex T (HEquiv.eval p (q2 q12)) :); have q17 := (fun (q16 : NSA.Obj.El q1.obj) =>
          @HEquiv.eval._proof_1 Vertex Vertex p (q2 q16) :); have q20 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q18 q19 q1) q3 :); have q21 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i =>
          HEquiv.eval p (q2 i)) (@legal_auto _ _ _ q7 q15 q1) (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q20) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ (lz q1) (fun i => ipair T (HEquiv.eval p (q2 i)))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q21) :); (Plot.app (Plot.app q4 q11) q22 :)
        let q24 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q25 := @legal_fun (NSA.Obj.El Vertex) (fun x => Scale.R G) (internalSpace Dyn) q24 (instLawElInternalSpaceDyn Vertex) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Z (ipair S i)) (Z (ipair T
          (HEquiv.eval p i)))) q23
        have q26 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
        have q27 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
        have q28 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q27)
        have q29 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q26 q28)
        have q30 := @instHFiniteOfTestable _ q29
        have q31 := @tape_nonempty Col Row
        let q32 := HDist.measure (HDist.unif Vertex)
        have q33 := @HMeasure.slim_of_testable _ q32 q29
        have q34 := @instModMassMeasure Vertex G (HDist.unif Vertex)
        have q35 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Vertex) ravg (instSummatorRElReval q32) (fun i => e (Z (ipair S i)) (Z (ipair T (HEquiv.eval p i)))) q25
        have q41 := @instTestableOfAir _ (@instAirOfSmallRoot _ instSmallRootTime)
        have q42 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
        have q43 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q42)
        have q44 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q27)
        have q45 := @testable_prod _ _ q43 (@instTestableOfAir _ q44)
        have q46 := @testable_prod _ _ (@testable_prod _ _ q41 q45) (@testable_prod _ _ q29 q29)
        have q50 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
        have q51 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have q52 := @instHFiniteProdObj _ _ (@instHFiniteArr _ _ (instHFiniteHFin rounds) q50) q51
        have q53 := @instHFiniteProdObj _ _ (instHFiniteHFin rounds) q52
        have q54 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
        have q55 := @instHFiniteArr _ _ (instHFiniteHFin cols) (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have q56 := @instHFiniteProdObj _ _ (@instHFiniteArr _ _ q54 q55) (@instHFiniteArr _ _ q54 q55)
        have q60 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
        have q61 := @instNonemptyElProdObj _ _ (@instNonemptyElArr (HFin rounds) _ q60) (@packet_nonempty (HFin rounds))
        have q62 := @instNonemptyElProdObj _ _ instNonemptyElTime q61
        have q63 := @instNonemptyElProdObj _ _ q62 (@instNonemptyElProdObj _ _ q31 q31)
        have q89 := fun (q36 : Probe) (q37 : NSA.Obj.El q36.obj → NSA.Obj.El Vertex) (q38 : Plot q37) => have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (ProdObj Take World) q36 :); have q47 := (plot_proof (fun
          (q40 : NSA.Obj.El q36.obj) => q46) :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q36) q39) (fun (q40 : NSA.Obj.El q36.obj) => q46) q47 :); have q57 := (fun (q49 : NSA.Obj.El q36.obj) =>
          @instHFiniteProdObj _ _ q53 q56 :); have q58 := (@Plot.app _ _ _ _ _ _ _ _ q48 q57 (plot_proof q57) :); have q64 := (plot_proof (fun (q59 : NSA.Obj.El q36.obj) => q63) :); have q65 := (@Plot.app _ _ _ _ _ _ _ _ q58 (fun
          (q59 : NSA.Obj.El q36.obj) => q63) q64 :); have q87 := (fun (q66 : Probe) (q67 : NSA.Obj.El (Arr q66.obj q36.obj)) (q68 : NSA.Obj.El q66.obj → NSA.Obj.El (ProdObj Take World)) (q69 : Plot q68) => have q70 := (@legal_auto _ _ _
          (@Obj.instAllLegal G κ C) V q66 :); have q73 := (fun (q71 : NSA.Obj.El q66.obj) => @ipair._proof_1 Mask Vertex S (q37 (ieval q67 q71)) :); have q74 := (Plot.app (@legal_ieval_const q66.obj q36.obj q67 q66) (plot_id q66) :);
          have q75 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q7 q9 q66) (Plot.app (Plot.asLegal q38 q66) q74) :); have q76 := (@Plot.app _ _ _ _ _ _ _ _ (lf q66) (fun i => ipair S (q37 (ieval q67 i)))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q73 q75) :); have q77 := (Plot.app (Plot.app (@legal_e G κ C q66) q70) (Plot.app q76 q69) :); have q80 := (fun (q78 : NSA.Obj.El q66.obj) => @ipair._proof_1 Mask Vertex T (HEquiv.eval p (q37
          (ieval q67 q78))) :); have q83 := (fun (q81 : NSA.Obj.El q66.obj) => @HEquiv.eval._proof_1 Vertex Vertex p (q37 (ieval q67 q81)) :); have q84 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q18 q19 q66)
          (Plot.app (Plot.asLegal q38 q66) q74) :); have q85 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval p (q37 (ieval q67 i))) (@legal_auto _ _ _ q7 q15 q66)
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 q84) :); have q86 := (@Plot.app _ _ _ _ _ _ _ _ (lf q66) (fun i => ipair T (HEquiv.eval p (q37 (ieval q67 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q80 q85) :); (Plot.app q77
          (Plot.app q86 q69) :) :); have q88 := (@plot_fun q36 (fun i => NSA.Obj.El (ProdObj Take World)) (fun i x => Scale.R G) (internalSpace Dyn) q24 (fun i => instLawElInternalSpaceDyn (ProdObj Take World)) (fun i x =>
          Scale.instLawRWitnessInternalSpaceDyn G) (fun i z => e (F (ipair S (q37 i)) z) (F (ipair T (HEquiv.eval p (q37 i))) z)) q87 :); (Plot.app q65 q88 :)
        have q90 := @instHFiniteProdObj _ _ q53 q56
        have q91 := @legal_fun (NSA.Obj.El Vertex) (fun x => Scale.R G) (internalSpace Dyn) q24 (instLawElInternalSpaceDyn Vertex) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun z => e (F (ipair S i) z) (F (ipair T
          (HEquiv.eval p i)) z)) q89
        have q92 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Vertex) ravg (instSummatorRElReval q32) (fun i => ravg fun z => e (F (ipair S i) z) (F (ipair T (HEquiv.eval p i)) z)) q91
        have q93 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q33) (dust r) rfl
        have q94 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q33 q34 _ (@instSupportSupp Vertex q32)
        have q95 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.sub _ (Sums.div _ (dim W) q35) q92) q93 True.intro q0)); intro; exact (abs_le.mp (d _ _)).2
