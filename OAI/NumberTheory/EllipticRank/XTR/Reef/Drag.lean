-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Grid

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

def Reads {A I : NSA.Obj.{0}} (X : HFinset A → Tape A I → V.Flag) :=
  ∀ S x y, (∀ r i, i ∈ S → x r i = y r i) → X S x = X S y

theorem gate_of_focus {A I : NSA.Obj.{0}} [Testable (Tape A I)]
    {X : HFinset A → Tape A I → V.Flag} (h : Reads X) {S g T} {m : G.R} (p : Pure g S)
    (a : Focus g S → Small T m (cost (X S) (align g))) :
    Small T m (cost (X S) (align g)) := by
  rcases p with ⟨p,u | u⟩
  · have e x : X S (align g x) = X S x := by
      apply h; (suffices q0 : ∀ {A : Type} {S : Finset A} {g : (A → Bool) ≃ (A → Bool)}, (∀ (x : A → Bool), ∀ u ∈ S, DFunLike.coe g x u = x u) → ∀ {I : Type} (x : I → A → Bool) (r : I), ∀ i ∈ S, DFunLike.coe (Equiv.arrowCongr
                  (Equiv.refl I) g) x r i = x r i from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q4 := GermKit.U.standard Type
                   let q11 := Packet A
                   have q82 := @HEquiv.eval._proof_1 (Tape A I) (Tape A I) (align g) x
                   have q122 := fun (q1 : ShelfModel.Stage) => have q120 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q118 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Finset (q2 (q5.run i)))
                     (q7 : Rep q5.stage S q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _
                     (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q8 (@Transfer.tr_std q5.stage Type Bool) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                     Type) q4 _ q11 _ (fun i => q2 (q5.run i) → Bool) (@Transfer.Prog.models_empty q5.stage) q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q5.run i) → Bool) q12 q10 :);
                     have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q117 := (fun (q15 : Reidx q5.stage) (q16 : (i : ShelfModel.Sample) → (q2 (q5.run (q15.run i)) → Bool) ≃ (q2 (q5.run (q15.run i)) → Bool))
                     (q17 : Rep q15.stage g q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q5) q15) :);
                     have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q18 (@Transfer.tr_std q15.stage Type Bool) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
                     have q49 := (fun (q21 : NSA.Obj.El q11) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2 (q5.run (q15.run (q22.run i))) → Bool) (q24 : Rep q22.stage q21 q23) => have q47 := (fun (q25 : NSA.Obj.El A)
                     (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q2 (q5.run (q15.run (q22.run (q26.run i))))) (q28 : Rep q26.stage q25 q27) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q22) q26 :);
                     have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run (q22.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                     Finset ρ.2) (HFinset A) _ S _ (fun i => q6 (q15.run (q22.run (q26.run i)))) q30 (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q22) q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q25 _ q27 q31 q28 :);
                     have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q5.run (q15.run (q22.run (q26.run i)))) → Bool)
                     (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q30 (@Transfer.tr_std _ Type Bool))) :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                     Type) q4 _ q11 _ (fun i => q2 (q5.run (q15.run (q22.run (q26.run i)))) → Bool) q34 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q30 (@Transfer.tr_std _ Type Bool))) :);
                     have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q11 q11) _ g _ (fun i => q16 (q22.run (q26.run i))) q35 (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q16 q17 q22) q26) :);
                     have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q11 _ q21 _ (fun i => q23 (q26.run i)) q36 (@Rep.reidx _ q11 _ q21 q23 q24 q26) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@HEquiv.eval._proof_1 q11 q11 g q21) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q30 (@Transfer.tr_std q26.stage Type Bool) :);
                     have q40 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) Bit) (HEquiv.eval g q21) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q15.run (q22.run (q26.run i))))⟩, Bool⟩) (fun i => DFunLike.coe (q16 (q22.run
                     (q26.run i))) (q23 (q26.run i))) q39 q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q25 _ q27 q40 q28 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A Bit
                     (HEquiv.eval g q21) q25) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A Bit) _ q21 _ (fun i => q23 (q26.run i)) q39 (@Rep.reidx _ q11 _ q21 q23 q24 q26) :);
                     have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q25 _ q27 q43 q28 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A Bit q21 q25) _ q44 :); have q46 := (Transfer.tr_eq _ _ (ieval
                     (HEquiv.eval g q21) q25) (ieval q21 q25) _ _ q42 q45 :); (Transfer.tr_arrow _ _ _ _ q33 q46 :) :); (Transfer.tr_all _ _ (fun u => u ∈ S → ieval (HEquiv.eval g q21) u = ieval q21 u) (fun i u => u ∈ q6 (q15.run
                     (q22.run i)) → DFunLike.coe (q16 (q22.run i)) (q23 i) u = q23 i u) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q22) q47 :) :); have q50 := (Transfer.tr_all q11 _ (fun x => ∀ u ∈ S, ieval
                     (HEquiv.eval g x) u = ieval x u) (fun i x => ∀ u ∈ q6 (q15.run i), DFunLike.coe (q16 i) x u = x u) q20 q49 :); have q116 := (fun (q51 : Reidx q15.stage) (q52 : ∀ (i : ShelfModel.Sample) (x : q2 (q5.run (q15.run
                     (q51.run i))) → Bool), ∀ u ∈ q6 (q15.run (q51.run i)), DFunLike.coe (q16 (q51.run i)) x u = x u) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run (q51.run i))))
                     (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q51) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q56
                     (@Transfer.tr_std q51.stage Type Bool) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :); have q114 := (fun (q53 : ShelfModel.Sample → Type) (q54 : Rep q51.stage I q53) =>
                     have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q53 (@Transfer.Prog.models_empty q51.stage) q54 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q5.run (q15.run
                     (q51.run i))) → Bool) q55 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q113 := (fun (q61 : Reidx q51.stage) (q62 : (i : ShelfModel.Sample) → q53 (q61.run i) → q2 (q5.run
                     (q15.run (q51.run (q61.run i)))) → Bool) (q63 : Rep q61.stage x q62) =>
                     have q107 : (∀ (q64 : NSA.Obj.El I) (q65 : Reidx q61.stage) (q66 : (i : ShelfModel.Sample) → q53 (q61.run (q65.run i))), Rep q65.stage q64 q66 → Transfer.Tr q65.stage (∀ x_1 ∈ S, ieval (ieval (HEquiv.eval
                       (align g) x) q64) x_1 = ieval (ieval x q64) x_1) fun i => ∀ y ∈ q6 (q15.run (q51.run (q61.run (q65.run i)))), DFunLike.coe (Equiv.arrowCongr (Equiv.refl (q53 (q61.run (q65.run i)))) (q16 (q51.run (q61.run
                       (q65.run i))))) (q62 (q65.run i)) (q66 i) y = q62 (q65.run i) (q66 i) y) := (fun (q64 : NSA.Obj.El I) (q65 : Reidx q61.stage) (q66 : (i : ShelfModel.Sample) → q53 (q61.run (q65.run i)))
                     (q67 : Rep q65.stage q64 q66) => let q77 := (ieval (HEquiv.eval (align g) x) q64 :); have q78 := (@ieval._proof_1 I q11 (HEquiv.eval (align g) x) q64 :); have q105 := (fun (q68 : NSA.Obj.El A) (q69 : Reidx q65.stage)
                     (q70 : (i : ShelfModel.Sample) → q2 (q5.run (q15.run (q51.run (q61.run (q65.run (q69.run i))))))) (q71 : Rep q69.stage q68 q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run
                     (q15.run (q51.run (q61.run (q65.run (q69.run i))))))) (@Transfer.Prog.models_empty q69.stage) (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (Rep.reidx (Rep.reidx
                     (Rep.reidx q3 q5) q15) q51) q61) q65) q69) :); have q73 := (Rep.reidx (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (Rep.reidx q7 q15) q51) q61) q65) q69 :); have q74 := (Transfer.Prog.models_push _
                     (fun ρ => Finset ρ.2) (HFinset A) _ S _ (fun i => q6 (q15.run (q51.run (q61.run (q65.run (q69.run i)))))) q72 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q68 _ q70 q74 q71 :);
                     have q76 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q75 :); have q79 := (Rep.reidx (Rep.reidx (Rep.reidx q54 q61) q65) q69 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i =>
                     q53 (q61.run (q65.run (q69.run i)))) (@Transfer.Prog.models_empty q69.stage) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q5.run (q15.run (q51.run (q61.run (q65.run
                     (q69.run i)))))) → Bool) q80 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q72 (@Transfer.tr_std _ Type Bool))) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _
                     (fun i => q2 (q5.run (q15.run (q51.run (q61.run (q65.run (q69.run i))))))) q80 (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q51) q61) q65) q69) :);
                     have q84 := (Rep.reidx (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q16 q17 q51) q61) q65) q69 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm q11) _ g _
                     (fun i => q16 (q51.run (q61.run (q65.run (q69.run i))))) q83 q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@align._proof_1 A I g) _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                     (Tape A I) _ (fun i => q53 (q61.run (q65.run (q69.run i))) → q2 (q5.run (q15.run (q51.run (q61.run (q65.run (q69.run i)))))) → Bool) (@Transfer.Prog.models_empty q69.stage)
                     (@Transfer.Prog.rep_readType _ _ _ _ _ q81) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q81 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Tape A I) _ (fun i => q53
                     (q61.run (q65.run (q69.run i))) → q2 (q5.run (q15.run (q51.run (q61.run (q65.run (q69.run i)))))) → Bool) q87 q88 :); have q90 := (@Transfer.Prog.models_push q69.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                     ρ.1.2 ≃ ρ.2) (HEquiv (Tape A I) (Tape A I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Tape A I)) (Tape A I)) (align g)
                     (fun i => ⟨⟨PUnit.unit, q53 (q61.run (q65.run (q69.run i))) → q2 (q5.run (q15.run (q51.run (q61.run (q65.run (q69.run i)))))) → Bool⟩, q53 (q61.run (q65.run (q69.run i))) → q2 (q5.run (q15.run (q51.run (q61.run (q65.run
                     (q69.run i)))))) → Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl (q53 (q61.run (q65.run (q69.run i))))) (q16 (q51.run (q61.run (q65.run (q69.run i)))))) q89 q86 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
                     ρ.1.1.2) (Tape A I) _ x _ (fun i => q62 (q65.run (q69.run i))) q90 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q62 q63 q65) q69) :); have q92 := (@Transfer.Prog.models_push q69.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                     (fun ρ => ρ.1.2 → ρ.2) (Arr I q11) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) q11) (HEquiv.eval (align g) x) (fun i =>
                     ⟨⟨PUnit.unit, q53 (q61.run (q65.run (q69.run i)))⟩, q2 (q5.run (q15.run (q51.run (q61.run (q65.run (q69.run i)))))) → Bool⟩) (fun i => DFunLike.coe (Equiv.arrowCongr (Equiv.refl (q53 (q61.run (q65.run (q69.run i)))))
                     (q16 (q51.run (q61.run (q65.run (q69.run i)))))) (q62 (q65.run (q69.run i)))) q81 (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q91) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q64 _ (fun i => q66
                     (q69.run i)) q92 (Rep.reidx q67 q69) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q72 (@Transfer.tr_std q69.stage Type Bool) :);
                     have q95 := (@Transfer.Prog.models_push q69.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) Bit) q77 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q15.run (q51.run (q61.run (q65.run (q69.run i))))))⟩, Bool⟩) (fun i => DFunLike.coe (Equiv.arrowCongr
                     (Equiv.refl (q53 (q61.run (q65.run (q69.run i))))) (q16 (q51.run (q61.run (q65.run (q69.run i)))))) (q62 (q65.run (q69.run i))) (q66 (q69.run i))) q94 (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q93) :);
                     have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q68 _ q70 q95 q71 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A Bit q77 q68) _ q96 :); have q98 := (Transfer.Prog.models_push _
                     (fun ρ => ρ.1.2 → ρ.2) (Arr I q11) _ x _ (fun i => q62 (q65.run (q69.run i))) q81 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q62 q63 q65) q69) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q64 _
                     (fun i => q66 (q69.run i)) q98 (Rep.reidx q67 q69) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q11 x q64) _ q99 :); have q101 := (@Transfer.Prog.models_push q69.stage
                     ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) Bit)
                     (ieval x q64) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q15.run (q51.run (q61.run (q65.run (q69.run i))))))⟩, Bool⟩) (fun i => q62 (q65.run (q69.run i)) (q66 (q69.run i))) q94 q100 :);
                     have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q68 _ q70 q101 q71 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A Bit (ieval x q64) q68) _ q102 :);
                     have q104 := (Transfer.tr_eq _ _ (ieval q77 q68) (ieval (ieval x q64) q68) _ _ q97 q103 :); (Transfer.tr_arrow _ _ _ _ q76 q104 :) :); (Transfer.tr_all _ _ (fun i => i ∈ S → ieval q77 i = ieval (ieval x q64) i)
                     (fun i i_1 => i_1 ∈ q6 (q15.run (q51.run (q61.run (q65.run i)))) → DFunLike.coe (Equiv.arrowCongr (Equiv.refl (q53 (q61.run (q65.run i)))) (q16 (q51.run (q61.run (q65.run i))))) (q62 (q65.run i)) (q66 i) i_1 = q62
                     (q65.run i) (q66 i) i_1) (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q51) q61) q65) q105 :) :); have q108 := (Transfer.tr_all _ _ (fun r => ∀ i ∈ S, ieval (ieval
                     (HEquiv.eval (align g) x) r) i = ieval (ieval x r) i) (fun i r => ∀ i_1 ∈ q6 (q15.run (q51.run (q61.run i))), DFunLike.coe (Equiv.arrowCongr (Equiv.refl (q53 (q61.run i))) (q16 (q51.run (q61.run i))))
                     (q62 i) r i_1 = q62 i r i_1) (Rep.reidx q54 q61) q107 :); have q111 := (fun (q109 : ShelfModel.Sample) => @q0 _ _ _ (q52 (q61.run q109)) (q53 (q61.run q109)) (q62 q109) :); (Transfer.doneBase q61.stage _
                     (Transfer.finish _ _ q108 q111) :) :); (Transfer.discharge _ _ (Tape A I) _ _ q60 q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51.stage (Type 1) Type) q114 :) :);
                     (Transfer.dischargeProof _ _ _ u _ q50 q116 :) :); (Transfer.discharge _ _ (HPerm q11) _ _ q14 q117 :) :); (Transfer.discharge _ _ (HFinset A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                     (PUnit.{1}) _ q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q120 :)
                   exact Transfer.doneClose _ _ q122); rename_i qc0; clear A I qc0 X h S g a p u x; intro A S g u I x); simp +contextual [Equiv.arrowCongr_apply,u]
    rw [show cost (X S) (align g) = 0 from by simp [cost,e]]
    unfold Small; rw [zero_div]; simp; (set_option backward.isDefEq.respectTransparency false in
                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                        let q5 := Tropic.Step.one q4
                                        have q9 := fun (q7 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                        have q11 := fun (q1 : ¬Scale.Tiny T 0) => have q6 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v T) q5 (Tropic.Step.zero q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :);
                                          (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q6) q9 rfl :)
                                        exact Classical.byContradiction q11)
  · exact a ⟨p,u⟩

namespace Grid
variable {A K B R I : NSA.Obj.{0}} (w : Grid A K B R I)
variable (X : HFinset B → Tape B R → V.Flag)

/-- Form bundle cube by replacing each label with its block, and routing
inputs accordingly. -/
def drag (S) (x) := X (block w S) (write w x)

theorem legal_drag : Legal (@drag G κ C) := by unfold drag; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                 fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => plot_fun fun J_8 r_7 x_8 a => plot_fun fun J_9 r_8 x_9 a => Plot.app (Plot.app (Plot.app
  (Plot.asLegal ‹Plot x_7› J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Type) × Type) × Geo ρ.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) × Finset ρ.1.1.1.1.2) (fun ρ => Finset ρ.1.1.1.1.2) (fun ρ => Finset.map ρ.1.2.s (ρ.1.2.c ×ˢ ρ.2))
  (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Type) × Type) × Geo ρ.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ => Finset ρ.1.1.1.1.2) (Transfer.Prog.plot_push
  ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Type) × Type) (fun ρ => Geo ρ.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Type) (fun ρ => Type)
  (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Type) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_9) (Plot.app (Plot.asLegal ‹Plot x_2› J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app
  (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))))) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app
  (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app
  (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))) (Plot.app
  (Plot.asLegal ‹Plot x_4› J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9)
  (plot_id J_9)))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9)
                                                          (plot_id J_9))))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))) (Plot.app (Plot.asLegal ‹Plot x_8› J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Type) × Type) × Geo ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) × (ρ.1.2 → ρ.1.1.1.1.1.2 → Bool)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.1.1.1.2 → Bool) (fun ρ => Wire.write ρ.1.2.s ρ.1.2.e ρ.2 fun x x_10 => false) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Type) × Type) × Geo ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) (fun ρ => ρ.1.2 → ρ.1.1.1.1.1.2 → Bool) (Transfer.Prog.plot_push ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Type) × Type) (fun ρ => Geo ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Type) (fun ρ => Type) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Type) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_9) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9)
  (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))) ‹Plot x_9›))

variable {X} (h : Reads X)
include h

theorem drag_reads : Reads (drag w X) := by
  intro S x y a; apply h
  intro r j m; obtain ⟨k,_,i,n,rfl⟩ := (mem w ..).mp m
  simpa using a (row w r k) i n

theorem drag_read (S x) : drag w X S (read w x) = X (block w S) x := by
  apply h; intro r j m; obtain ⟨k,_,i,_,rfl⟩ := (mem w ..).mp m; simp

variable [Testable (Tape B R)] [Testable (Tape A I)] (lx : Legal X)
include lx

theorem drag_ex (S r) :
    ex (drag w X S) (drag w X ∅) r = ex (X (block w S)) (X ∅) r := by
  unfold ex; rw [← (balanced w).reindex (hf := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_excess J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                                    (Plot.app (Plot.app (Plot.app (Plot.app (legal_drag J) (legal_auto V J)) (legal_auto A J)) (legal_auto K J)) (legal_auto B J)) (legal_auto R J)) (legal_auto I J)) (legal_auto w J)) (lx J))
                                                    (legal_auto S J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_drag J) (legal_auto V J)) (legal_auto A J))
                                                    (legal_auto K J)) (legal_auto B J)) (legal_auto R J)) (legal_auto I J)) (legal_auto w J)) (lx J)) (legal_auto ∅ J)) ‹Plot x›)) (legal_auto r J)) _]; simp [drag_read w h]

theorem drag_d (S T) :
    d2 (drag w X S) (drag w X T) = d2 (X (block w S)) (X (block w T)) := by
  unfold d2; rw [← (balanced w).reindex (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_e J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                                    (Plot.app (legal_drag J) (legal_auto V J)) (legal_auto A J)) (legal_auto K J)) (legal_auto B J)) (legal_auto R J)) (legal_auto I J)) (legal_auto w J)) (lx J)) (legal_auto S J)) ‹Plot x›))
                                                    (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_drag J) (legal_auto V J)) (legal_auto A J)) (legal_auto K J)) (legal_auto B J))
    (legal_auto R J)) (legal_auto I J)) (legal_auto w J)) (lx J)) (legal_auto T J)) ‹Plot x›)) _]; simp [drag_read w h]

theorem drag_gap (a b c d) :
    gap (drag w X a) (drag w X b) (drag w X c) (drag w X d) =
    gap (X (block w a)) (X (block w b)) (X (block w c)) (X (block w d)) := by
  simp [gap,drag_d w h lx]

theorem drag_perm (S p) :
    d2 (drag w X S) (fun x => drag w X (himage p S) (align (sew p) x)) =
    d2 (X (block w S)) (fun x => X (himage (move w p) (block w S))
      (align (sew (move w p)) x)) := by
  unfold d2; rw [← (balanced w).reindex (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_e J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                                    (Plot.app (legal_drag J) (legal_auto V J)) (legal_auto A J)) (legal_auto K J)) (legal_auto B J)) (legal_auto R J)) (legal_auto I J)) (legal_auto w J)) (lx J)) (legal_auto S J)) ‹Plot x›))
                                                    (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_drag J) (legal_auto V J)) (legal_auto A J)) (legal_auto K J)) (legal_auto B J))
    (legal_auto R J)) (legal_auto I J)) (legal_auto w J)) (lx J)) (legal_auto (himage p S) J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2)
    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tape A I) (Tape A I))
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tape A I)) (Tape A I)) (align
    (sew p))) J) ‹Plot x›)))) _]
  simp [← route_move,drag_read w h,move_block]

theorem drag_gate (S g) :
    cost (drag w X S) (align g) = cost (X (block w S)) (align (push w g)) := by
  unfold cost; rw [← (balanced w).reindex (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_e J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                                      (Plot.app (Plot.app (legal_drag J) (legal_auto V J)) (legal_auto A J)) (legal_auto K J)) (legal_auto B J)) (legal_auto R J)) (legal_auto I J)) (legal_auto w J)) (lx J))
                                                      (legal_auto S J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_drag J) (legal_auto V J)) (legal_auto A J))
    (legal_auto K J)) (legal_auto B J)) (legal_auto R J)) (legal_auto I J)) (legal_auto w J)) (lx J)) (legal_auto S J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2)
    (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tape A I)
    (Tape A I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tape A I)) (Tape A I))
    (align g)) J) ‹Plot x›)))) _]
  have d x : drag w X S (align g (read w x)) =
      X (block w S) (align (push w g) x) := by
    apply h
    intro r j m; obtain ⟨k,u,i,_,rfl⟩ := (mem w ..).mp m
    simpa using (route_gate w g x r k i u).symm
  simp [d,drag_read w h]
