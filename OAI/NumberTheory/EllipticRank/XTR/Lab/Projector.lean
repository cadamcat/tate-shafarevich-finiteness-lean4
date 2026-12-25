-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Tray
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Glass
public import OAI.NumberTheory.EllipticRank.XTR.Dither.Codec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

open Dither

def every (J : NSA.Obj.{0}) {I : NSA.Obj.{0}} (g : HPerm I) :
    HPerm (J ⟶ᵢ I) :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) ≃ (delta% ρ.2))) (fun ρ => ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) ≃ ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)))
    (fun ρ => Equiv.arrowCongr (Equiv.refl (delta% (delta% (delta% ρ.1).1).2)) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% ρ.2) ≃ (delta% ρ.2)) (HPerm I) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) I) g) (HPerm (Arr J I)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q5 :);
         have q21 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) ≃ q2 (q7.run i)) (q9 : Rep q7.stage g q8) => have q19 := (fun (q10 : ShelfModel.Sample → Type) (q11 : Rep q7.stage J q10) =>
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q10 (@Transfer.Prog.models_empty q7.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
         (fun i => q2 (q7.run i)) q12 (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm I) _ g _ q8 q13 q9 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (Arr J I) _ (fun i => q10 i → q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q13) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Arr J I) _
         (fun i => q10 i → q2 (q7.run i)) q15 (@Transfer.Prog.rep_readType _ _ _ _ _ q13) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q16 :); have q18 := (@Transfer.Prog.fits q7.stage
         ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => (ρ.1.1.2 → ρ.1.2) ≃ (ρ.1.1.2 → ρ.1.2)) (fun ρ => Equiv.arrowCongr (Equiv.refl ρ.1.1.2) ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
         ρ.2 ≃ ρ.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) I) g) (HPerm (Arr J I))
         (fun i => ⟨⟨⟨PUnit.unit, q10 i⟩, q2 (q7.run i)⟩, q8 i⟩) q14 q17 :); (Transfer.doneBase q7.stage _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) Type) q19 :) :); (Transfer.discharge _ _
         (HPerm I) _ _ q6 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
       exact Transfer.doneClose _ _ q24))

@[simp] theorem every_apply {J I : NSA.Obj.{0}} (g : HPerm I) (x) (j) :
    every J g x j = g (x j) := by (suffices q0 : ∀ {I J : Type} (g : I ≃ I) (x : J → I) (j : J), DFunLike.coe (Equiv.arrowCongr (Equiv.refl J) g) x j = DFunLike.coe g (x j) from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      let q4 := GermKit.U.standard Type
                                      let q19 := Arr J I
                                      have q23 := @ieval._proof_1 J I (HEquiv.eval (every J g) x) j
                                      let q46 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) I
                                      have q53 := fun (q29 : ShelfModel.Stage) => have q51 := (fun (q30 : ShelfModel.Sample → Type) (q31 : Rep q29 I q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q30
                                        (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q30 q32 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q33 :);
                                        have q50 := (fun (q35 : Reidx q29) (q36 : (i : ShelfModel.Sample) → q30 (q35.run i) ≃ q30 (q35.run i)) (q37 : Rep q35.stage g q36) => have q48 := (fun (q38 : ShelfModel.Sample → Type)
                                        (q39 : Rep q35.stage J q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q38 (@Transfer.Prog.models_empty q35.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type) q4 _ I _ (fun i => q30 (q35.run i)) q40 (Rep.reidx q31 q35) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm I) _ g _ q36 q41 q37 :);
                                        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => q38 i → q30 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q41) :);
                                        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => q38 i → q30 (q35.run i)) q43 (@Transfer.Prog.rep_readType _ _ _ _ _ q41) :); have q45 := (Transfer.Prog.rep_readType _
                                        (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q44 :); have q47 := (@Transfer.Prog.fits q35.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => (ρ.1.1.2 → ρ.1.2) ≃ (ρ.1.1.2 → ρ.1.2)) (fun ρ =>
                                        Equiv.arrowCongr (Equiv.refl ρ.1.1.2) ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm I) q46 g) (HPerm q19) (fun i => ⟨⟨⟨PUnit.unit, q38 i⟩, q30
                                        (q35.run i)⟩, q36 i⟩) q42 q45 :); (Transfer.doneBase q35.stage _ q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35.stage (Type 1) Type) q48 :) :); (Transfer.discharge _ _
                                        (HPerm I) _ _ q34 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 1) Type) q51 :)
                                      have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2
                                        (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 q7 q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q8 :);
                                        have q77 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) => have q76 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) ≃ q2 (q10.run i))
                                        (q12 : Rep q10.stage g q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q6 q10) :);
                                        have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run i)) q13 (Rep.reidx q3 q10) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :);
                                        have q75 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → q5 (q10.run (q16.run i)) → q2 (q10.run (q16.run i))) (q18 : Rep q16.stage x q17) => have q73 := (fun (q20 : Reidx q16.stage)
                                        (q21 : (i : ShelfModel.Sample) → q5 (q10.run (q16.run (q20.run i)))) (q22 : Rep q20.stage j q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run (q16.run
                                        (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q16) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run
                                        (q16.run (q20.run i)))) q24 (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q16) q20) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _
                                        (fun ρ => Type) q4 _ q19 _ (fun i => q5 (q10.run (q16.run (q20.run i))) → q2 (q10.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) q26 :); have q28 := (Transfer.Prog.models_push _
                                        (fun ρ => Type) q4 _ q19 _ (fun i => q5 (q10.run (q16.run (q20.run i))) → q2 (q10.run (q16.run (q20.run i)))) q27 q26 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _
                                        (@Transfer.Prog.models_push _ _ _ _ q46 g _ _ q25 (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q11 q12 q16) q20)) :); have q55 := (@Transfer.Prog.models_push q20.stage
                                        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q19 q19) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                        Type) q4 Transfer.Prog.empty q19) q19) (every J g) (fun i => ⟨⟨PUnit.unit, q5 (q10.run (q16.run (q20.run i))) → q2 (q10.run (q16.run (q20.run i)))⟩, q5 (q10.run (q16.run (q20.run i))) → q2 (q10.run
                                        (q16.run (q20.run i)))⟩) (fun i => Equiv.arrowCongr (Equiv.refl (q5 (q10.run (q16.run (q20.run i))))) (q11 (q16.run (q20.run i)))) q28 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
                                        ρ.1.1.2) q19 _ x _ (fun i => q17 (q20.run i)) q55 (@Rep.reidx _ q19 _ x q17 q18 q20) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q19 q19 (every J g) x) _ q56 :);
                                        have q58 := (@Transfer.Prog.models_push q20.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q19 q46 (HEquiv.eval (every J g) x) (fun i => ⟨⟨PUnit.unit, q5 (q10.run (q16.run
                                        (q20.run i)))⟩, q2 (q10.run (q16.run (q20.run i)))⟩) (fun i => DFunLike.coe (Equiv.arrowCongr (Equiv.refl (q5 (q10.run (q16.run (q20.run i))))) (q11 (q16.run (q20.run i)))) (q17
                                        (q20.run i))) q25 q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ q21 q58 q22 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q19 _ x _ (fun i => q17
                                        (q20.run i)) q25 (@Rep.reidx _ q19 _ x q17 q18 q20) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ q21 q60 q22 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
                                        (@ieval._proof_1 J I x j) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx
                                        (Rep.reidx (Rep.reidx q3 q10) q16) q20) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run (q16.run (q20.run i)))) q63 (Rep.reidx (Rep.reidx
                                        (Rep.reidx q3 q10) q16) q20) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) _ g _ (fun i => q11 (q16.run (q20.run i))) q64 (Rep.reidx (Rep.reidx q12 q16) q20) :);
                                        have q66 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                        ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) I) g) (ieval x j) (fun i =>
                                        ⟨⟨⟨PUnit.unit, q2 (q10.run (q16.run (q20.run i)))⟩, q2 (q10.run (q16.run (q20.run i)))⟩, q11 (q16.run (q20.run i))⟩) (fun i => q17 (q20.run i) (q21 i)) q65 q62 :);
                                        have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 I I g (ieval x j)) _ q66 :); have q68 := (Transfer.tr_eq _ _ (ieval (HEquiv.eval (every J g) x) j) (HEquiv.eval g (ieval x j)) _ _
                                        (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q59) q67 :); have q71 := (fun (q69 : ShelfModel.Sample) => @q0 (q2 (q10.run (q16.run (q20.run q69)))) (q5 (q10.run (q16.run (q20.run q69)))) (q11 (q16.run
                                        (q20.run q69))) (q17 (q20.run q69)) (q21 q69) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q68 q71) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q10) q16) q73 :) :);
                                        (Transfer.discharge _ _ q19 _ _ q15 q75 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q9 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q77 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q79 :)
                                      exact Transfer.doneClose _ _ q81); clear J I g x j; intro I J g x j); rfl

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {p : G.R} {t : Tilt G} {s : Tray (room Ω pos)}

structure Projector (p : G.R) (s : Tray (room Ω pos)) (t : Tilt G) where
  δ : G.R
  codec : Codec t s.box δ
  tiny : δ ≺ₐ[p] t.M * s.lab.mass

namespace Projector
variable (P : Projector p s t)

/-- Fixed sector, independent of output sample. -/
abbrev screen := P.codec.out

theorem error :
    |P.screen.obj.dim - P.codec.n * s.lab.mass| ≺ₐ[p] P.codec.n * s.lab.mass := by
  have e : |P.screen.obj.dim - P.codec.n * s.lab.mass| ≤ P.δ := P.codec.size
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := P.codec.n
   let q3 := mass (Tray.lab s)
   let q4 := q2 * q3
   let q5 := dim (Sector.obj (screen P)) - q4
   let q6 := |q5|
   have q8 := @Scale.instIsStrictOrderedRingR G
   let q9 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q8 }
   let q10 := Tropic.Op.sub q9 q6 P.δ
   let q11 := Tropic.Step.zero q9
   let q12 := Tropic.Op.sub q9 (Tilt.M t) q2
   let q13 : (Tropic.Basis q9) := { base := 23, env := Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => P.δ) (Tropic.fork q9 1 (fun h => Tilt.M t * q3) fun h => q2)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q3) fun h =>
                                      q4) (Tropic.fork q9 5 (fun h => q6) fun h => Tilt.M t))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => q10) (Tropic.fork q9 8 (fun h => Tropic.Op.neg q9 q5) fun h => q5)) (Tropic.fork q9 11
     (Tropic.fork q9 10 (fun h => q11) fun h => Tropic.Op.sub q9 q6 q5) (Tropic.fork q9 12 (fun h => Tropic.Op.sub q9 q6 (Tropic.Op.neg q9 q5)) fun h => q12))) }
   have q14 := Tropic.spot_intro q9 q13 8 (Tropic.Op.neg q9 q5) 23 rfl rfl
   have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q9 q13 9 q5 23 rfl rfl) _ _ (Tropic.spot_intro q9 q13 10 q11 23 rfl rfl) (Tropic.Op.negRow q9 q5)
   have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 11 _ 23 rfl rfl) q5 _ (Tropic.spot_intro q9 q13 9 q5 23 rfl rfl) q6 _ (@Tropic.spot_intro q9 q13 5 q6 23 rfl rfl) (@Tropic.Op.subRow q9 q6 q5))
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 12 _ 23 rfl rfl) _ _ q14 q6 _ (@Tropic.spot_intro q9 q13 5 q6 23 rfl rfl) (@Tropic.Op.subRow q9 q6 _))) _
     (@Tropic.Lin.rzTimes q9 q13 _ (@Tropic.Lin.radd q9 q13 q10 _ (@Tropic.spot_intro q9 q13 7 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 0 _ 23 rfl rfl) q6 _ (@Tropic.spot_intro q9 q13 5 q6 23 rfl rfl) (@Tropic.Op.subRow q9 q6 _)) 2)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16) _ q17
   have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q11)
   have q20 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q9 q13 10 q11 23 rfl rfl) q19
   have q21 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q18) (Tropic.Pack.spot (Nat.pow 23 10)) q20
   have q24 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q9 q13 12 _ 23 rfl rfl) (@Tropic.Op.maxY q9 q5 _)
   have q26 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q9 q13 11 _ 23 rfl rfl) (@Tropic.Op.maxX q9 q5 _)
   let q30 := Tropic.Step.two q9
   have q31 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 q10 _ (@Tropic.spot_intro q9 q13 7 q10 23 rfl rfl) _ _ (Tropic.spot_intro q9 q13 0 P.δ 23 rfl rfl) q6 _
     (Tropic.spot_intro q9 q13 5 q6 23 rfl rfl) (@Tropic.Op.subRow q9 q6 _)))
   have q33 := Tropic.spot_intro q9 q13 1 (Tilt.M t * q3) 23 rfl rfl
   have q38 := @Codec.many G κ C V _ t qi1 qi3 s.box P.δ P.codec
   have q39 := @Iff.mp _ (Tropic.Good q9 true true q12) (Tropic.Op.leSub q9 (Tilt.M t) q2) q38
   have q40 := Tropic.Lin.ofGood _ _ _ (Tilt.M t) _ _ _ (Tropic.spot_intro q9 q13 13 q12 23 rfl rfl) q39
   have q44 := fun (q36 : ¬Tropic.Promo q9 true (Tilt.M t) q2) => have q37 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q13 2 q2 23 rfl rfl) q36 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 2))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q13 _ _ _ (@Tropic.Lin.radd q9 q13 q12 _
     (@Tropic.spot_intro q9 q13 13 q12 23 rfl rfl) q2 _ (@Tropic.spot_intro q9 q13 2 q2 23 rfl rfl) _ _ (Tropic.spot_intro q9 q13 6 (Tilt.M t) 23 rfl rfl) (@Tropic.Op.subRow q9 _ q2))) _ q41 :);
     (Tropic.Lin.finish q9 q13 true (Tilt.M t) true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q9 q13 6 (Tilt.M t) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
        (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) q42 0
        (@Tropic.checked q9 q13 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 q11 _) (@Tilt.M_pos G t)) :)
   have q45 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q44)
   have q48 := fun (q46 : Tropic.Good q9 false false (Tilt.M t)) => @Iff.mp (0 < Tilt.M t) (¬Tropic.Good q9 true true (Tilt.M t)) (Tropic.Op.ltNot q9 q11 (Tilt.M t)) (@Tilt.M_pos G t) (Tropic.Step.of_zero q9 (Tilt.M t) true q46)
   have q51 := fun (q49 : Tropic.Good q9 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q9 true true q3) (Tropic.Op.ltNot q9 q11 q3) (@mass_pos G κ C (Tray.lab s)) (Tropic.Step.of_zero q9 q3 true q49)
   have q52 := Tropic.Step.prod_nz q9 q2 q3 q4 rfl (Tropic.Step.cmp_link _ q30 _ _ q45 q48) q51
   have q54 := Tropic.Mag.ofUnit _ _ p _ (@Tropic.Mag.negUnit q9 q13 _ (@Tropic.Mag.ofMul q9 q13 q2 _ (Tropic.spot_intro q9 q13 2 q2 23 rfl rfl) q3 _ (@Tropic.spot_intro q9 q13 3 q3 23 rfl rfl) q4 _
     (@Tropic.spot_intro q9 q13 4 q4 23 rfl rfl) rfl q52))
   have q73 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q9 q13 6 (Tilt.M t) 23 rfl rfl) _ _ (Tropic.spot_intro q9 q13 2 q2 23 rfl rfl) q45 q48 (Tropic.Mag.twoMark q9 p)
   have q76 := @Iff.mp _ (¬Tropic.Cmp q9 p (Tilt.M t * q3) P.δ) (@Iff.refl _) (@tiny _ _ _ _ qi1 qi2 qi3 _ pos p s t P)
   have q77 := Tropic.checked q9 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))))) 23 rfl rfl
   have q79 := fun (q1 : ¬Much p q6 q4) => have q35 := (fun (q34 : ¬Tropic.Cmp q9 p q4 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q52 :);
     have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q13 4 q4 23 rfl rfl) _ _ (Tropic.spot_intro q9 q13 5 q6 23 rfl rfl) (Classical.byContradiction q35) q52 (Tropic.Mag.rootMark q9 p) :); have q59 := (fun
     (q32 : Tropic.Cmp q9 q30 q6 P.δ) => have q56 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q13 p _ (@Tropic.Mag.ofMul q9 q13 _ _ (Tropic.spot_intro q9 q13 6 (Tilt.M t) 23 rfl rfl) q3 _
     (@Tropic.spot_intro q9 q13 3 q3 23 rfl rfl) _ _ q33 rfl (@Tropic.Step.prod_nz q9 _ q3 _ rfl q48 q51))) _ (@Tropic.Mag.plus q9 q13 p _ (@Tropic.Mag.weak q9 q13 p q30 _ _ (Tropic.spot_intro q9 q13 6 (Tilt.M t) 23 rfl rfl) q2 _
     (Tropic.spot_intro q9 q13 2 q2 23 rfl rfl) q45 q48 (@Tropic.Mag.twoMark q9 p)) _ (@Tropic.Mag.weak q9 q13 p q30 q6 _ (Tropic.spot_intro q9 q13 5 q6 23 rfl rfl) _ _ (Tropic.spot_intro q9 q13 0 P.δ 23 rfl rfl) q32 q53
     (@Tropic.Mag.twoMark q9 p))) :); have q57 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q55) _ q56 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q13 0 P.δ 23 rfl rfl) _ _ q33 (@Iff.mp _ _
     (@Iff.refl _) (@tiny G κ C Ω qi1 qi2 qi3 V pos p s t P)) (Tropic.Step.cmp_link _ _ _ _ q32 q53) _ q57 (@Tropic.checked q9 q13 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q9 q13 0 P.δ 23 rfl rfl) q59 :); have q64 := (fun (q29 : ¬Tropic.Cmp q9 q30 q6 q10) => have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q13 7 q10 23 rfl rfl) q29 :);
     have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q60 (Tropic.Pack.spot (Nat.pow 23 7)) q61 :); (Tropic.Lin.finish q9 q13 false q6 false (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q9 q13 5 q6 23 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q62) 0 (@Tropic.checked q9 q13 _ 23 rfl rfl) q53 :) :); have q67 := (fun (q28 : Tropic.Good q9 true false q10) =>
     have q65 := (Tropic.Step.sign_zero _ _ q28 (@Iff.mp _ _ (@Tropic.Op.leSub q9 q6 _) e) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q53 q65 :) :); have q69 := (fun (q7 : ¬Tropic.Promo q9 true q10 P.δ) =>
     have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q13 0 P.δ 23 rfl rfl) q7 :); have q23 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q22 2 :); have q25 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 23 12)) q24 _ q23 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q26 _ q25 :); (Tropic.Lin.finish q9 q13 true q10 false (Tropic.Pack.spot (Nat.pow 23 7))
     (@Tropic.spot_intro q9 _ 7 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) 2))) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q27) 1 (@Tropic.checked q9 q13 _ 23 rfl rfl) q67 :) :);
     have q70 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69) :); have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q53 :); have q72 := (Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.ofUnit q9 q13 p _
     (@Tropic.Mag.ofMul q9 q13 _ _ (Tropic.spot_intro q9 q13 6 (Tilt.M t) 23 rfl rfl) q3 _ (@Tropic.spot_intro q9 q13 3 q3 23 rfl rfl) _ _ q33 rfl (@Tropic.Step.prod_nz q9 _ q3 _ rfl q48 q51))) :); have q74 := (Tropic.Mag.plus _ _ _ _ q73 _
     (@Tropic.Mag.plus q9 q13 p _ (@Tropic.Mag.weak q9 q13 p q30 q6 _ (Tropic.spot_intro q9 q13 5 q6 23 rfl rfl) q10 _ (Tropic.spot_intro q9 q13 7 q10 23 rfl rfl) (Classical.byContradiction q64) q53 (Tropic.Mag.twoMark q9 p)) _
     (@Tropic.Mag.weak q9 q13 p q30 q10 _ (Tropic.spot_intro q9 q13 7 q10 23 rfl rfl) _ _ (Tropic.spot_intro q9 q13 0 P.δ 23 rfl rfl) q70 q71 (Tropic.Mag.twoMark q9 p))) :); have q75 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q54 _ q72) _ q74 :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q13 0 P.δ 23 rfl rfl) _ _ q33 q76 (Tropic.Step.cmp_link _ q30 _ _ q70 q71) _ q75 q77 :); (Tropic.Mag.finish _ _ q78 :)
   exact Classical.byContradiction q79)

theorem positive : 0 < P.screen.obj.dim := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := dim (Sector.obj (screen P))
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := P.codec.n
   let q7 := mass (Tray.lab s)
   let q8 := q6 * q7
   let q9 := q2 - q8
   let q10 := |q9|
   let q11 := Tropic.Step.zero q5
   let q12 := Tropic.Op.sub q5 (Tilt.M t) q6
   let q13 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q8) (Tropic.fork q5 2 (fun h => q9) (Tropic.fork q5 3 (fun h => q2) fun h => Tropic.Op.neg q5 q9)))
                                      (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q11) fun h => Tropic.Op.sub q5 q10 (Tropic.Op.neg q5 q9)) (Tropic.fork q5 7 (fun h => q12) (Tropic.fork q5 8 (fun h => q6) fun h => Tilt.M t))) }
   have q14 := Tropic.spot_intro q5 q13 4 (Tropic.Op.neg q5 q9) 15 rfl rfl
   have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 2 q9 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q11 15 rfl rfl) (Tropic.Op.negRow q5 q9)
   have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 15 rfl rfl) _ _ q14 q10 _ (@Tropic.spot_intro q5 q13 0 q10 15 rfl rfl) (@Tropic.Op.subRow q5 q10 _))
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q9 _ (@Tropic.spot_intro q5 _ 2 q9 15 rfl rfl) q8 _ (@Tropic.spot_intro q5 _ 1 q8 15 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 3 q2 15 rfl rfl)
     (@Tropic.Op.subRow q5 q2 q8))) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
   have q18 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q11)
   have q19 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q13 5 q11 15 rfl rfl) q18
   have q20 := Tropic.Lin.ofZero _ _ true q8 _ q17
   have q21 := Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.spot (Nat.pow 15 5)) q19
   have q27 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q13 6 _ 15 rfl rfl) (@Tropic.Op.maxY q5 q9 _)
   have q34 := fun (q32 : ¬Tropic.Good q5 true false (Tilt.M t)) => @Iff.mp (0 < Tilt.M t) (¬Tropic.Good q5 true true (Tilt.M t)) (Tropic.Op.ltNot q5 q11 (Tilt.M t)) (@Tilt.M_pos G t) (Tropic.Step.sign_cover _ _ q32)
   have q35 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q13 9 (Tilt.M t) 15 rfl rfl) (Classical.byContradiction q34)
   have q36 := @Codec.many G κ C V _ t qi1 qi3 s.box P.δ P.codec
   have q37 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 (Tilt.M t) q6) q36
   have q38 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q13 7 q12 15 rfl rfl) q37
   have q39 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 9)) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q38
   have q40 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q6 _ (@Tropic.Lin.radd q5 q13 q12 _ (@Tropic.spot_intro q5 q13 7 q12 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 8 q6 15 rfl rfl) _ _
     (@Tropic.spot_intro q5 q13 9 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q6))) _ q39
   have q42 := fun (q31 : ¬Tropic.Good q5 true false q6) => Tropic.Lin.finish q5 q13 true q6 false (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q5 q13 8 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) q40 0
     (@Tropic.checked q5 q13 _ 15 rfl rfl) q31
   have q45 := fun (q43 : ¬Tropic.Good q5 true false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q11 q7) (@mass_pos G κ C (Tray.lab s)) (Tropic.Step.sign_cover _ _ q43)
   have q46 := Tropic.Step.prod_sign q5 q6 q7 q8 rfl false false (Classical.byContradiction q42) (Classical.byContradiction q45)
   have q47 := @Iff.mp _ (¬Tropic.Cmp q5 p q8 q10) (@Iff.refl _) (@error _ _ _ _ qi1 qi2 qi3 _ pos p t s P)
   have q49 := fun (q30 : Tropic.Good q5 true true q8) => Tropic.Step.cmp_z _ _ _ _ q47 (Tropic.Step.sign_zero _ _ q46 q30)
   let q53 := Tropic.Step.two q5
   have q56 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
   have q58 := fun (q1 : ¬0 < q2) => have q24 := (fun (q22 : ¬Tropic.Good q5 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 q11 q2) q22) :); have q25 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q13 3 q2 15 rfl rfl)
     (Classical.byContradiction q24) :); have q51 := (fun (q3 : ¬Tropic.Promo q5 true q8 q10) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q10 15 rfl rfl) q3 :); have q28 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q26 (Tropic.Pack.spot (Nat.pow 15 6)) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q25 _ q28 :);
     (Tropic.Lin.finish q5 q13 true q8 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q5 _ 1 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot
     (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 0))))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.spot (Nat.pow 15 6)))))
     (Tropic.Lin.plus _ _ _ _ _ q21 _ q29) 0 (@Tropic.checked q5 q13 _ 15 rfl rfl) q49 :) :); have q52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51) :); have q54 := (Tropic.Step.cmp_link _ q53 _ _ q52
     (Tropic.Step.cmp_z _ _ _ _ q47) :); have q55 := (Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q5 q13 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q10 15 rfl rfl) q52 (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q5 p) :);
     have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q10 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q8 15 rfl rfl) q47 q54 _ q55 q56 :); (Tropic.Mag.finish _ _ q57 :)
   exact Classical.byContradiction q58)

variable [Testable (t.Hand Ω)]

abbrev lab := room (t.Hand Ω) P.positive


def throwCut (a : (room Ω pos).Cut) : P.lab.Cut :=
  ⟨P.codec.push a,by exact fun I => Plot.app (P.codec.legal_push I) (Plot.app (Cut.legal_val I) (legal_auto a I))⟩

theorem legal_throw : Legal P.throwCut := by unfold throwCut; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → Cut (room Ω pos)) (a : Plot x) => Plot.app (Plot.app (Cut.legal_mk J) (Plot.app
                                               (P.codec.legal_push J) (Plot.app (Cut.legal_val J) ‹Plot x›))) (plot_proof fun (i : NSA.Obj.El ↑J) => (fun {G : Scale} {κ : Sig G} {C : HX G κ} {Ω : Obj} [HFinite Ω] [Testable Ω] [Nonempty
  (NSA.Obj.El Ω)] {V : HX.Obj C} {pos : 0 < dim V} {p : Scale.R G} {t : Tilt G} {s : Tray (room Ω pos)} (P : Projector p s t) [Testable (Tilt.Hand t Ω)] (a : Cut (room Ω pos)) (I : Probe) => Plot.app (P.codec.legal_push I) (Plot.app
  (Cut.legal_val I) (legal_auto a I))) P (x i))

theorem throw_pull (a) (g : HPerm Ω) :
    P.throwCut (a.pull g) = (P.throwCut a).pull (every _ g) := by
  (suffices q0 : ∀ (w : NSA.Obj.El (Tilt.Hand t Ω)), (throwCut P (Cut.pull g a)).val w = (throwCut P a).val (HEquiv.eval (every (Tilt.Col t) g) w) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      have q1 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
      have q2 := @instNonemptyElArr (Tilt.Col t) _ qi3
      have q3 := @positive _ _ _ _ qi1 qi2 qi3 _ pos p t s P
      have q4 := @id (∀ (w : NSA.Obj.El (lab P).Ω), (throwCut P (Cut.pull g a)).val w = (Cut.pull (every (Tilt.Col t) g) (throwCut P a)).val w) q0
      exact Cut.pilot_eq _ _ q4)); exact fun x => P.codec.natural a g x _ (fun i => (every_apply ..).symm)

private theorem leak_mass (D : Lab C) (a b : D.Cut) :
    D.mass * a.leak b = ravg (fun w => (a w).leak (b w)) := by
  unfold Cut.leak mean; field_simp [D.mass_pos.ne']

theorem upper (a b) :
    P.lab.mass * (P.throwCut a).leak (P.throwCut b) ≤
      P.codec.n * ((room Ω pos).mass * a.leak b) := by
  rw [leak_mass, leak_mass]; exact P.codec.upper a.legal b.legal

theorem lower (a b : s.lab.Cut) :
    P.codec.n * ((room Ω pos).mass * (s.up a).leak (s.up b)) ≤
      P.lab.mass * (P.throwCut (s.up a)).leak (P.throwCut (s.up b)) + P.δ := by
  rw [leak_mass,leak_mass]
  exact P.codec.lower (s.up a).legal (s.up b).legal
    (fun w => ⟨(s.box w).lo_le _,(s.box w).le_hi _⟩)
    (fun w => ⟨(s.box w).lo_le _,(s.box w).le_hi _⟩)

set_option maxHeartbeats 4000000 in
theorem leak (a b : s.lab.Cut) :
    (P.throwCut (s.up a)).leak (P.throwCut (s.up b)) =ₐ[p] a.leak b := by
  have k : a.leak b ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 qi2 qi3 _
                               have q2 := @Scale.instIsStrictOrderedRingR G
                               let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
                               let q4 := Tropic.Step.one q3
                               let q5 := Tropic.Op.sub q3 (Cut.leak a b) q4
                               let q6 := Tropic.Op.sub q3 (Cut.dim a) q4
                               let q7 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h => Cut.leak a b) fun h => Cut.dim a - Cut.dim
                                                                 (a ⊓ b))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Cut.dim (a ⊓ b)) fun h => Cut.dim a) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (Cut.leak a b) (Cut.dim a - Cut.dim
                                 (a ⊓ b))) fun h => q6)) }
                               have q8 := Tropic.spot_intro q3 q7 2 (Cut.leak a b) 17 rfl rfl
                               have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 0 q5 17 rfl rfl) _ _ (Tropic.spot_intro q3 q7 1 q4 17 rfl rfl) _ _ q8 (Tropic.Op.subRow q3 (Cut.leak a b) q4)
                               have q10 := Tropic.spot_intro q3 q7 3 (Cut.dim a - Cut.dim (a ⊓ b)) 17 rfl rfl
                               have q11 := Tropic.spot_intro q3 q7 4 (Cut.dim (a ⊓ b)) 17 rfl rfl
                               have q12 := Tropic.Op.subRow q3 (Cut.dim a) (Cut.dim (a ⊓ b))
                               have q13 := Tropic.Lin.radd q3 q7 (Cut.dim a - Cut.dim (a ⊓ b)) (Tropic.Pack.spot (Nat.pow 17 3)) q10 (Cut.dim (a ⊓ b)) (Tropic.Pack.spot (Nat.pow 17 4)) q11 (Cut.dim a) (Tropic.Pack.spot (Nat.pow 17 5))
                                 (Tropic.spot_intro q3 q7 5 (Cut.dim a) 17 rfl rfl) q12
                               have q14 := Tropic.Lin.rzNeg q3 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) q13
                               have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q14
                               have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzPlus q3 q7 _ (@Tropic.Lin.radd q3 q7 _ _ (@Tropic.spot_intro q3 q7 6 _ 17 rfl rfl) _ _ q10 _ _ q8 (@Tropic.Op.subRow q3 _ _)) _
                                 (@Tropic.Lin.radd q3 q7 q6 _ (@Tropic.spot_intro q3 q7 7 q6 17 rfl rfl) q4 _ (Tropic.spot_intro q3 q7 1 q4 17 rfl rfl) _ _ (Tropic.spot_intro q3 q7 5 (Cut.dim a) 17 rfl rfl) (@Tropic.Op.subRow q3 _ q4)))
                               have q17 := Tropic.Lin.ofGood _ _ true q5 false _ _ q11 (@Cut.dim_nonneg G κ C (Tray.lab s) (a ⊓ b))
                               have q18 := Tropic.Lin.plus q3 q7 true q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))
                                 (Tropic.Lin.ofZero _ _ true q5 _ q16) (Tropic.Pack.spot (Nat.pow 17 4)) q17
                               have q19 := Tropic.spot_intro q3 q7 6 (Tropic.Op.sub q3 (Cut.leak a b) (Cut.dim a - Cut.dim (a ⊓ b))) 17 rfl rfl
                               have q20 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ _) (@Cut.leak_def G κ C _ a b))
                               have q21 := @Iff.mp (Cut.dim a ≤ 1) (Tropic.Good q3 true true q6) (Tropic.Op.leSub q3 (Cut.dim a) q4) (@Cut.unit G κ C (Tray.lab s) a)
                               have q22 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q3 q7 7 q6 17 rfl rfl) q21
                               have q23 := Tropic.Lin.plus q3 q7 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q19 q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q22
                               have q27 := fun (q1 : ¬Cut.leak a b ≤ 1) => have q25 := (fun (q24 : Tropic.Good q3 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ q4) q24) :);
                                 (Tropic.Lin.finish q3 q7 true q5 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7))
                                    (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q23) 0 (@Tropic.checked q3 q7 _ 17 rfl rfl) q25 :)
                               exact Classical.byContradiction q27)
  have l := P.lower a b; have u := P.upper (s.up a) (s.up b)
  rw [room_mass (pos := P.positive),s.leak_up] at l u
  unfold Tray.share at l u
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := Cut.leak (throwCut P (Tray.up s a)) (throwCut P (Tray.up s b))
   let q3 := Cut.leak a b
   have q5 := @Scale.instIsStrictOrderedRingR G
   let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
   let q7 := mass (Tray.lab s)
   let q8 := Tilt.M t * q7
   let q9 := dim (Sector.obj (screen P))
   let q10 := P.δ
   let q11 := P.codec.n
   let q12 := q11 * q7
   let q13 := q9 - q12
   let q14 := |q13|
   let q16 := Tropic.Step.zero q6
   have q18 := fun (q15 : Tropic.Good q6 false false (Tilt.M t)) => @Iff.mp (0 < Tilt.M t) (¬Tropic.Good q6 true true (Tilt.M t)) (Tropic.Op.ltNot q6 q16 (Tilt.M t)) (@Tilt.M_pos G t) (Tropic.Step.of_zero q6 (Tilt.M t) true q15)
   have q20 := @Iff.mp _ (¬Tropic.Cmp q6 p q12 q14) (@Iff.refl _) (@error _ _ _ _ qi1 qi2 qi3 _ pos p t s P)
   have q22 := fun (q19 : Tropic.Good q6 false false q7) => Tropic.Step.cmp_z _ _ _ _ q20 (Tropic.Step.prod_right q6 q11 q7 q12 rfl q19)
   have q25 := fun (q23 : ¬Tropic.Good q6 true false (Tilt.M t)) => @Iff.mp (0 < Tilt.M t) (¬Tropic.Good q6 true true (Tilt.M t)) (Tropic.Op.ltNot q6 q16 (Tilt.M t)) (@Tilt.M_pos G t) (Tropic.Step.sign_cover _ _ q23)
   have q28 := fun (q26 : ¬Tropic.Good q6 true false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q16 q7) (@mass_pos G κ C (Tray.lab s)) (Tropic.Step.sign_cover _ _ q26)
   have q29 := Tropic.Step.prod_sign q6 (Tilt.M t) q7 q8 rfl false false (Classical.byContradiction q25) (Classical.byContradiction q28)
   let q32 := Tropic.Step.two q6
   let q33 := q2 - q3
   let q34 := Tropic.Op.mul q6 q33 q9
   let q35 := Tropic.Op.mul q6 q3 q14
   let q37 := Tropic.Step.one q6
   have q41 := fun (q39 : Tropic.Good q6 false false q37) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q39)
   have q43 := Tropic.Step.prod_nz q6 (Tilt.M t) q7 q8 rfl q18 q22
   let q47 := Tropic.Op.sub q6 (Tilt.M t) q11
   let q48 := Tropic.Op.mul q6 q7 q47
   let q49 := mass (room Ω pos)
   let q50 := q7 / q49
   let q51 := q50 * q3
   let q52 := q49 * q51
   let q53 := q11 * q52
   let q54 := q9 * q2
   let q55 := q54 + q10
   let q56 := Tropic.Op.sub q6 q53 q55
   let q57 := Tropic.Op.sub q6 q14 q13
   let q58 := Tropic.Op.mul q6 q3 q57
   let q59 : (Tropic.Basis q6) := { base := 27, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q14) fun h => q12) (Tropic.fork q6 2 (fun h => q11) fun h => q7)) (Tropic.fork q6 5 (Tropic.fork q6 4
                                      (fun h => q47) fun h => q48) (Tropic.fork q6 6 (fun h => q9) (Tropic.fork q6 7 (fun h => q8) fun h => q10)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q37) fun h => q33)
     (Tropic.fork q6 11 (fun h => q34) fun h => q56)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tilt.M t) fun h => q3) (Tropic.fork q6 15 (fun h => q35) (Tropic.fork q6 16 (fun h => q57) fun h => q58)))) }
   have q60 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q59 9 q37 27 rfl rfl)
   have q62 := Tropic.Mag.ofUnit q6 q59 p (Tropic.Pack.spot (Nat.pow 27 9)) q60
   let q72 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q10 1 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q6))
   let q73 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q72
   have q75 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q76 := Tropic.Op.inv q6 q49
   let q77 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q76 1 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q6))
   have q78 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q6) q77
   have q79 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q7 _ _ _ 1 q78
   have q80 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 (@Eq.refl Bool true)
   have q81 := Tropic.X.NF.mul _ q7 _ q50 _ _ _ (Tropic.Op.divRow q6 q7 q49) (Tropic.X.NF.atom q6 q7) (Tropic.X.NF.atom q6 q76) q80
   let q82 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q7 1 q77
   have q83 := @Cash.Proof.epsR (Scale.R G) (Tropic.X.NF.setup q6) q82
   have q84 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q3 _ _ _ 1 q83
   have q85 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 (@Eq.refl Bool true)
   let q86 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q3 1 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q6))
   let q87 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q3 1 q82)
   have q88 := Tropic.X.NF.mul q6 q50 q3 q51 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q82) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q86) q87 (@Eq.refl (Scale.R G) q51) q81
     (Tropic.X.NF.atom q6 q3) q85
   have q89 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q6) q82
   have q90 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q49 _ _ _ 1 q89
   have q91 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q3 _ _ _ 1 q90
   have q92 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 (@Eq.refl Bool true)
   let q93 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q49 1 q82
   let q94 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q3 1 q93)
   have q95 := Tropic.X.NF.mul q6 q49 q51 q52 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q49 1 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q6)))) q87 q94 rfl
     (Tropic.X.NF.atom q6 q49) q88 q92
   have q96 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q6) q93
   have q97 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q11 _ _ _ 1 q96
   have q98 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q3 _ _ _ 1 q97
   have q99 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 (@Eq.refl Bool true)
   let q100 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q11 1 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q6))
   let q101 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q100
   let q102 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q3 1 (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q11 1 q93)
   let q103 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q102
   have q104 := Tropic.X.NF.mul q6 q11 q52 q53 q101 q94 q103 rfl (Tropic.X.NF.atom q6 q11) q95 q99
   let q105 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q9 1 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q6))
   have q106 := @Cash.Proof.epsR (Scale.R G) (Tropic.X.NF.setup q6) q105
   have q107 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q2 _ _ _ 1 q106
   have q108 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 (@Eq.refl Bool true)
   let q109 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q105
   let q110 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q2 1 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q6)))
   let q111 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q2 1 q105
   let q112 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q111
   have q113 := Tropic.X.NF.mul q6 q9 q2 q54 q109 q110 q112 (@Eq.refl (Scale.R G) q54) (Tropic.X.NF.atom q6 q9) (Tropic.X.NF.atom q6 q2) q108
   have q114 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q6) q112 q73
   have q115 := Tropic.X.NF.add q6 q54 q10 q55 q112 q73 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q73 q112) rfl q113 (Tropic.X.NF.atom q6 q10) q114
   have q116 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q117 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q6) q103
   let q118 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q72
   have q119 := @Cash.Proof.left1 (Scale.R G) (Tropic.X.NF.setup q6) q103 q118 q73 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) q103 q116 q117
   have q120 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q111 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q121 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q103 q118
   let q122 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q111
   have q123 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q6) q121 q122 q73 q112 q103 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) q103 q119 q120 q117
   have q124 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q53 q55) q104 q115 q123
   have q131 := fun (q127 : Tropic.Good q6 false false q49) => have q128 := (Iff.mpr (Tropic.Step.inv_good q6 q49 q76 rfl false false) q127 :); have q129 := (Iff.mp (Tropic.Step.inv_good q6 q49 q76 rfl true true)
     (Tropic.Step.of_zero _ _ true q128) :); (@Iff.mp (0 < q49) (¬Tropic.Good q6 true true q49) (Tropic.Op.ltNot q6 q16 q49) (@mass_pos G κ C (room Ω pos)) q129 :)
   have q135 := fun (q133 : ¬Tropic.Good q6 true false q76) => @Iff.mp (0 < q49) (¬Tropic.Good q6 true true q49) (Tropic.Op.ltNot q6 q16 q49) (@mass_pos G κ C (room Ω pos)) (@Iff.mp _ _ (Tropic.Step.inv_good q6 q49 q76 rfl true true)
     (@Tropic.Step.sign_cover q6 q76 q133))
   have q136 := Iff.mp (Tropic.Step.inv_good q6 q49 q76 rfl true false) (Classical.byContradiction q135)
   have q138 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q139 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q6) q112
   let q140 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q102
   have q141 := @Cash.Proof.left0 (Scale.R G) (Tropic.X.NF.setup q6) q140 q112 q103 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) q112 q138 q139
   have q142 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q54 q53) q113 q104 q141
   have q143 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q54 q53)) (Tropic.Op.leSub q6 q54 q53) u
   have q144 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q145 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6))
   have q146 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q6) q140 q112 q103 q122 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Scale.R G)
     (Tropic.X.NF.setup q6)) q138 q144 q145
   let q147 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q140 q112
   have q148 := Tropic.X.D.negate q6 true q56 q147 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q103 q122) (Tropic.X.D.good _ _ q56 _ _ _ q142 q143) q146
   have q149 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q6) q118 q103
   have q150 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q6) q121 q122
   have q151 := @Cash.Proof.right0 (Scale.R G) (Tropic.X.NF.setup q6) q103 q122 q118 q121 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q121 q122) q149 q150
   let q153 := Tropic.Op.mul q6 q49 q56
   have q155 := @Iff.mp _ (Tropic.Good q6 true true q56) (Tropic.Op.leSub q6 q53 q55) l
   have q156 := Tropic.Step.prod_sign _ _ _ q153 (@Eq.refl (Scale.R G) q153) _ _ q136 q155
   have q162 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q163 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q6) q103 q118 q140 q73 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Scale.R G)
     (Tropic.X.NF.setup q6)) q162 q116 q145
   let q164 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q140 q73
   have q165 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q6) q121 q122 q164 q112 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Scale.R G)
     (Tropic.X.NF.setup q6)) q163 q120 q145
   have q167 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q6) q140
   have q168 := @Cash.Proof.right1 (Scale.R G) (Tropic.X.NF.setup q6) q140 q73 q118 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) q140 q116 q167
   have q169 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q6) q140 q112
   have q170 := @Cash.Proof.right0 (Scale.R G) (Tropic.X.NF.setup q6) q164 q112 q118 q140 q147 q168 q169
   let q172 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q7 1 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q6))
   have q173 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q6) q172
   have q174 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q11 _ _ _ 1 q173
   have q175 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q174 rfl
   let q176 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q172
   let q177 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q11 1 q172
   let q178 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q177
   have q179 := Tropic.X.NF.mul q6 q11 q7 q12 q101 q176 q178 (@Eq.refl (Scale.R G) q12) (Tropic.X.NF.atom q6 q11) (Tropic.X.NF.atom q6 q7) q175
   have q180 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q177 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q181 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q6) q109
   let q182 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q177
   have q183 := @Cash.Proof.left0 (Scale.R G) (Tropic.X.NF.setup q6) q182 q109 q178 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) q109 q180 q181
   have q184 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q9 q12) (Tropic.X.NF.atom q6 q9) q179 q183
   have q185 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q186 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q177 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q187 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q14 1 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q6))
   let q188 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q187
   have q189 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q6) q188
   have q190 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q186 q189
   have q191 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q6) q188
   have q192 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q190 q185 q191
   have q193 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q14 q13) (Tropic.X.NF.atom q6 q14) q184 q192
   have q194 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q6) q177
   have q195 := @Cash.Proof.preL (Scale.R G) (Tropic.X.NF.setup q6) q3 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q6)) q177 q177 1 q194
   have q196 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q195 (@Eq.refl Bool true)
   have q197 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q6) q187
   have q198 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q3 _ _ _ 1 q197
   have q199 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q198 rfl
   let q200 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q3 1 q177
   let q201 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q200
   let q202 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q3 1 q187
   let q203 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q202
   have q204 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q6) q201 q203
   have q205 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q196 q199 q204
   have q206 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q6) q105
   have q207 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q3 _ _ _ 1 q206
   have q208 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q207 rfl
   let q209 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q3 1 q105)
   have q210 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q201 q203) q209
   have q211 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q205 q208 q210
   have q212 := Tropic.X.NF.mul _ q3 _ q58 _ _ _ rfl (Tropic.X.NF.atom q6 q3) q193 q211
   have q217 := Tropic.X.NF.mul _ q3 q14 q35 _ _ _ rfl (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.atom q6 q14) q199
   have q225 := Tropic.spot_intro q6 q59 13 (Tilt.M t) 27 rfl rfl
   have q226 := Tropic.Mag.ofMul _ _ _ _ q225 _ _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 7 q8 27 rfl rfl) (@Eq.refl (Scale.R G) q8) q43
   have q227 := Tropic.Mag.negUnit q6 q59 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) q226
   have q228 := Tropic.Mag.ofUnit q6 q59 p (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) q227
   have q236 := fun (q234 : Tropic.Good q6 false false q76) => @Iff.mp (0 < q49) (¬Tropic.Good q6 true true q49) (Tropic.Op.ltNot q6 q16 q49) (@mass_pos G κ C (room Ω pos)) (@Iff.mp _ _ (Tropic.Step.inv_good q6 q49 q76 rfl true true)
     (@Tropic.Step.of_zero q6 q76 _ q234))
   have q237 := Tropic.Step.prod_nz q6 q7 q76 q50 (Tropic.Op.divRow q6 q7 q49) q22 q236
   have q238 := Tropic.Step.prod_sign q6 q7 q76 q50 (Tropic.Op.divRow q6 q7 q49) false false (Classical.byContradiction q28) (Classical.byContradiction q135)
   have q239 := Tropic.Step.prod_sign q6 q50 q3 q51 rfl false false q238 (@Cut.nonneg G κ C (Tray.lab s) a b)
   have q240 := Tropic.Step.prod_sign q6 q49 q51 q52 rfl false false q136 q239
   have q242 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q6)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q243 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q6)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q244 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q86)
   have q245 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q243 q244
   have q246 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 q37) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.one q6) q245
   have q247 := @Iff.mp (q3 ≤ 1) (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 q37)) (Tropic.Op.leSub q6 q3 q37) k
   have q248 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q249 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q243 q248 q145
   have q250 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q3 _ _ _ q246 q247) q249
   have q251 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q86)
   have q252 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q243 q251
   have q254 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q263 := fun (q261 : Tropic.Good q6 false false q11) => Tropic.Step.cmp_z _ _ _ _ q20 (Tropic.Step.prod_left q6 q11 q7 q12 rfl q261)
   let q269 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) (Tilt.M t) 1 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q6))
   let q270 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q269
   have q272 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q100 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q273 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q6) q270
   have q274 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q272 q273
   have q275 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Tilt.M t) q11) (Tropic.X.NF.atom q6 (Tilt.M t)) (Tropic.X.NF.atom q6 q11) q274
   have q276 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q269 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q277 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q276 q272 q145
   have q279 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q6) q101
   have q280 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q276 q279
   have q292 := @Cash.Proof.epsR (Scale.R G) (Tropic.X.NF.setup q6) q269
   have q293 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q7 _ _ _ 1 q292
   have q294 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q293 rfl
   let q295 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q7 1 q269
   let q296 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q295
   have q297 := Tropic.X.NF.mul q6 (Tilt.M t) q7 q8 q270 q176 q296 (@Eq.refl (Scale.R G) q8) (Tropic.X.NF.atom q6 (Tilt.M t)) (Tropic.X.NF.atom q6 q7) q294
   have q299 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q300 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q105
   have q301 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q6) q300 q296
   have q309 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q187 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q310 := Tropic.Op.neg q6 q13
   have q311 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q186 q185 q145
   have q312 := Tropic.X.NF.sub _ q16 _ _ (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) _ _ (Tropic.Op.negRow q6 q13) (@Eq.refl (Scale.R G) q16) q184 q311
   have q313 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q180 q189
   let q314 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q182 q188
   have q315 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q6) q314 q109 q178 q300 q188 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) q188 q313 q299 q191
   have q316 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q14 q310) (Tropic.X.NF.atom q6 q14) q312 q315
   have q317 := Tropic.X.D.good _ true q48 false _ _ q316 (Tropic.Op.maxY q6 q13 q310)
   have q318 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q6) q182 q109
   have q319 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q187 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q320 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q6) q182
   let q321 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q187
   have q322 := @Cash.Proof.right1 (Scale.R G) (Tropic.X.NF.setup q6) q182 q188 q321 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) q182 q319 q320
   have q323 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q322 q318
   have q325 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q6) q296 q182
   let q326 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q296 q182
   have q327 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q6) q326
   have q328 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q325 q185 q327
   have q329 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q6) q269
   have q330 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q7 _ _ _ 1 q329
   have q331 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q330 rfl
   have q332 := @Cash.Proof.epsR (Scale.R G) (Tropic.X.NF.setup q6) q172
   have q333 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q11 _ _ _ 1 q332
   have q334 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q333 rfl
   have q335 := @Cash.Proof.mulR (Scale.R G) (Tropic.X.NF.setup q6) q270 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q100) q176 q296 q182 q326 q331 q334 q325
   have q336 := Tropic.X.NF.mul _ q7 _ q48 _ _ _ rfl (Tropic.X.NF.atom q6 q7) q275 q335
   have q338 := @Codec.many G κ C V _ t qi1 qi3 s.box q10 P.codec
   have q339 := @Iff.mp _ (Tropic.Good q6 true true q47) (Tropic.Op.leSub q6 (Tilt.M t) q11) q338
   have q340 := Tropic.Step.prod_sign _ _ _ q48 (@Eq.refl (Scale.R G) q48) _ _ (Classical.byContradiction q28) q339
   have q348 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q202 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q349 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q202
   let q351 := Tropic.Op.mul q6 q49 q76
   have q352 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q49 _ _ _ 1 q78
   have q353 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q352 (@Eq.refl Bool true)
   have q354 := Tropic.X.NF.mul _ q49 _ q351 _ _ _ (@Eq.refl (Scale.R G) q351) (Tropic.X.NF.atom q6 q49) (Tropic.X.NF.atom q6 q76) q353
   let q355 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q6) q49 1 q77
   have q356 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q355)
   have q357 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q243 q356
   have q358 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q351 q37) q354 (Tropic.X.NF.one q6) q357
   have q359 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q6) q200
   have q360 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q359 (@Eq.refl Bool true)
   have q361 := @Cash.Proof.epsR (Scale.R G) (Tropic.X.NF.setup q6) q77
   have q362 := @Cash.Proof.preR (Scale.R G) (Tropic.X.NF.setup q6) q7 q77 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q6)) q77 1 q361
   have q363 := @Cash.Proof.preL (Scale.R G) (Tropic.X.NF.setup q6) q49 q77 q172 q82 1 q362
   have q364 := @Cash.Proof.preR (Scale.R G) (Tropic.X.NF.setup q6) q11 q355 q172 q93 1 q363
   have q365 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q3 _ _ _ 1 q364
   have q366 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q365 rfl
   let q367 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q200
   have q368 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q6) q367 q103
   have q369 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q360 q366 q368
   have q370 := Tropic.X.D.good _ _ q34 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q358 rfl q369) (Tropic.X.clearEq _ _ q76 q201 rfl q131)
   have q371 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q6) q349 q367
   have q372 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q6) q103 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q367 q349)
   have q373 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q371 q372
   have q374 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q6) q209 q103
   have q375 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q200 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q376 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q6) q201 q203 q367 q349 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Scale.R G)
     (Tropic.X.NF.setup q6)) q375 q348 q145
   let q377 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q103 q209
   have q378 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q6) q377
   have q379 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q374 q376 q378
   have q381 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q6) q209
   have q382 := @Cash.Proof.right0 (Scale.R G) (Tropic.X.NF.setup q6) q103 q209 q140 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) q209 q138 q381
   have q383 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q6) q209 q112
   let q384 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q209 q112
   have q385 := @Cash.Proof.left0 (Scale.R G) (Tropic.X.NF.setup q6) q140 q112 q377 q209 q384 q382 q383
   have q386 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q6) q112 q209
   have q387 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q2 _ _ _ 1 q206
   have q388 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q387 rfl
   have q389 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q207 rfl
   have q390 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q388 q389 q386
   have q391 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q6) q110
   have q392 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q254 q391
   have q393 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q3) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q3) q392
   have q394 := Tropic.X.NF.mul q6 q33 q9 q34 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q110 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q86)) q109 q384 (@Eq.refl (Scale.R G) q34) q393
     (Tropic.X.NF.atom q6 q9) q390
   have q399 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q197 rfl
   have q400 := Tropic.X.D.good _ true q57 false _ _ q316 (Tropic.Op.maxY q6 q13 q310)
   have q401 := @Cash.Proof.aLeaf (Scale.R G) (Tropic.X.NF.setup q6) q187 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q402 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q6) q182 q321
   let q403 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q182 q321
   have q404 := @Cash.Proof.right1 (Scale.R G) (Tropic.X.NF.setup q6) q182 q188 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q187) q321 q403 q401 q402
   have q405 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q6) q403 q109
   have q406 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q404 q405
   have q408 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q180 q319 q145
   have q409 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q6) q403 q109 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q178 q188) q300 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Scale.R G)
     (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) q408 q299 q145
   have q465 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q6) q300 q321
   let q466 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q321 q300
   have q468 := Tropic.X.D.good _ true q8 false _ _ q316 (Tropic.Op.maxY q6 q13 q310)
   have q469 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q295 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q470 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q295
   have q471 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q6) q296 q182 q470 q178 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Scale.R G)
     (Tropic.X.NF.setup q6)) q469 q180 q145
   have q472 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q8 true _ _ q336 q340) q471
   have q473 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q6) q470 q188
   let q474 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q470 q188
   have q475 := @Cash.Proof.right1 (Scale.R G) (Tropic.X.NF.setup q6) q470 q178 q314 q188 q474 q313 q473
   have q476 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q6) q474 q109
   have q477 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q475 q476
   have q478 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q6) q470
   have q479 := @Cash.Proof.right1 (Scale.R G) (Tropic.X.NF.setup q6) q470 q188 q321 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) q470 q319 q478
   have q480 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q6) q321 q300 q474 q109 q470 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q6)) q470 q479 q185 q478
   have q482 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q6) q295 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q489 := Tropic.Mag.plus _ _ _ _ q228 _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q11 _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) q7 _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) q12 _
     (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) (@Eq.refl (Scale.R G) q12) (@Tropic.Step.cmp_z q6 p q12 q14 q20)))
   have q654 := Tropic.checked q6 q59 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))))) 27 rfl rfl
   have q656 := fun (q1 : ¬AlmostEq p q2 q3) => have q38 := (fun (q36 : ¬Tropic.Cmp q6 p q37 q33) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q41 :);
     have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q59 9 q37 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 10 q33 27 rfl rfl) (Classical.byContradiction q38) q41 (Tropic.Mag.rootMark q6 p) :);
     have q222 := (Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q11 _ (@Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) q7 _ (@Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) q12 _
     (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) (@Eq.refl (Scale.R G) q12) (@Tropic.Step.cmp_z q6 p q12 q14 q20))) :); have q462 := (fun (q30 : Tropic.Promo q6 true q8 q9) => have q44 := (Tropic.Step.cmp_link _ q32 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q30) q43 :); have q63 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q59 10 q33 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 6 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) (@Eq.refl
     (Scale.R G) q34) (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44) :); have q64 := (Tropic.Mag.negUnit q6 q59 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 11)))) q63 :); have q65 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q6 q59 7 q8 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 6 q9 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q30) q43
     (Tropic.Mag.twoMark q6 p) :); have q67 := (Tropic.Mag.ofUnit q6 q59 p (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 11))))) q64 :); have q71 := (fun (q45 : Tropic.Cmp q6 q32 q34 q10) => have q46 := (Tropic.Step.cmp_link _ _ _ _ q45 (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 8 q10 27 rfl rfl) q45 (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44) (Tropic.Mag.twoMark q6 p) :); have q68 := (Tropic.Mag.plus _ _ _ _ q65 _ q66 :);
     have q69 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q62 _ q61) _ (Tropic.Mag.plus _ _ _ _ q67 _ q68) :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 8 q10 27 rfl rfl) _ _
     (@Tropic.spot_intro q6 _ 7 q8 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@tiny G κ C Ω qi1 qi2 qi3 V pos p s t P)) q46 _ q69 (@Tropic.checked q6 q59 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q70 :) :);
     have q74 := (Tropic.X.D.small q6 false q34 true q10 q73 (Tropic.X.NF.atom q6 q10) q71 :); have q161 := (fun (q125 : Tropic.Cmp q6 q32 q34 q56) => have q132 := (Tropic.Step.cmp_link _ _ _ _ q125
     (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44) :); have q158 := (fun (q126 : ¬Tropic.Promo q6 true q56 q10) => have q137 := (Tropic.X.D.lack q6 q56 true q10 q73 (Tropic.X.NF.atom q6 q10) q126 :);
     have q152 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q137 q75) q148 q151 :); have q154 := (Tropic.Step.prod_sign _ _ _ q153 rfl _ _ q136 (Tropic.X.D.donePos _ _ _ _ q152 q124) :); (Tropic.Step.prod_nz q6 q49 q56 q153
     (@Eq.refl (Scale.R G) q153) q131 q132 (Tropic.Step.sign_zero _ _ q154 q156) :) :); have q159 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q158) :); have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q59 8 q10 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) q71 (Tropic.Step.cmp_link _ q32 _ _ q159 q132) _ (@Tropic.Mag.plus q6 q59 q32 _ (@Tropic.Mag.weak q6 q59 q32 q32 q34 _
     (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) q56 _ (@Tropic.spot_intro q6 q59 12 q56 27 rfl rfl) q125 (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44) (@Tropic.Mag.rootMark q6 q32)) _ (@Tropic.Mag.weak q6 q59 q32 q32 q56 _
     (@Tropic.spot_intro q6 q59 12 q56 27 rfl rfl) q10 _ (Tropic.spot_intro q6 q59 8 q10 27 rfl rfl) q159 q132 (@Tropic.Mag.rootMark q6 q32))) (@Tropic.checked q6 q59 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q160 :) :);
     have q166 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q124 q161) q165 :); have q171 := (Tropic.X.D.plus q6 false q34 q118 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q164 q112) q147
     (Tropic.X.D.negate _ _ _ _ _ q74 q75) q166 q170 :); have q229 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q11 _ (@Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) q7 _
     (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) q12 _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) (@Eq.refl (Scale.R G) q12) (@Tropic.Step.cmp_z q6 p q12 q14 q20))) _ q67 :); have q230 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q61 _ q228) _ q229 :); have q452 := (fun (q214 : ¬Tropic.Good q6 false false q3) => have q259 := (fun (q233 : ¬Tropic.Cmp q6 q32 q3 q37) => have q241 := (Tropic.X.D.small _ true _ true q37 _
     (Tropic.X.NF.one q6) q233 :); have q253 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q241 q242) q250 q252 :); have q255 := (Tropic.X.D.doneNeg _ _ _ _ _ q253 (Tropic.X.NF.atom q6 q3) q254 :);
     have q256 := (Tropic.Step.prod_sign q6 q50 q3 q51 rfl false true q238 q255 :); have q257 := (Tropic.Step.prod_sign q6 q49 q51 q52 rfl false true q136 q256 :); (Tropic.Step.prod_nz q6 q49 q51 q52 rfl q131
     (Tropic.Step.prod_nz q6 q50 q3 q51 rfl q237 q214) (Tropic.Step.sign_zero _ _ q240 q257) :) :); have q260 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q59 14 q3 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 9 q37 27 rfl rfl)
     (Classical.byContradiction q259) q214 (Tropic.Mag.twoMark q6 p) :); have q347 := (fun (q218 : Tropic.Cmp q6 q32 q34 q35) => have q221 := (fun (q219 : Tropic.Good q6 false false q14) => Tropic.Step.cmp_link _ _ _ _ q218
     (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44) (Tropic.Step.prod_right q6 q3 q14 q35 rfl q219) :); have q231 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q3 _
     (@Tropic.spot_intro q6 q59 14 q3 27 rfl rfl) q14 _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) q35 _ (@Tropic.spot_intro q6 q59 15 q35 27 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q32 q34 q35 q218
     (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44)))) _ q65 :); have q232 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 15 q35 27 rfl rfl) q218
     (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44) (Tropic.Mag.twoMark q6 p) :); have q268 := (fun (q224 : Tropic.Cmp q6 q32 q11 (Tilt.M t)) => have q264 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) _ _ q225 q224 q263 (Tropic.Mag.twoMark q6 p) :); have q265 := (Tropic.Mag.plus _ _ _ _ q232 _ (Tropic.Mag.plus _ _ _ _ q260 _ q264) :); have q266 := (Tropic.Mag.plus _ _ _ _ q230 _
     (Tropic.Mag.plus _ _ _ _ q231 _ q265) :); have q267 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) q20 q221 _ q266 (@Tropic.checked q6 q59 _ 27 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q267 :) :); have q271 := (Tropic.X.D.small q6 false q11 false (Tilt.M t) q270 (Tropic.X.NF.atom q6 (Tilt.M t)) q268 :); have q283 := (fun (q223 : ¬Tropic.Cmp q6 q32 q11 q47) =>
     have q278 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q275 q223) q277 :); have q281 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q271 q278 q280) (Tropic.X.NF.atom q6 q11) :);
     (Tropic.Step.cmp_z _ _ _ _ q20 (Tropic.Step.prod_left q6 q11 q7 q12 rfl q281) :) :); have q284 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q283) q263 :); have q285 := (Tropic.Step.prod_nz q6 q7 q47 q48 (@Eq.refl
     (Scale.R G) q48) q22 q284 :); have q286 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 4 q47 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 5 q48 27 rfl rfl) (@Eq.refl
     (Scale.R G) q48) q285 :); have q287 := (Tropic.Mag.ofUnit _ _ p _ (Tropic.Mag.negUnit _ _ _ q286) :); have q288 := (Tropic.Mag.plus _ _ _ _ q222 _ (Tropic.Mag.plus _ _ _ _ q67 _ q287) :); have q289 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q3 _ (Tropic.spot_intro q6 q59 14 q3 27 rfl rfl) q14 _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) q35 _ (Tropic.spot_intro q6 q59 15 q35 27 rfl rfl) rfl
     (@Tropic.Step.cmp_link q6 q32 q34 q35 q218 (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44)))) _ q232 :); have q290 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) _ _
     (Tropic.spot_intro q6 q59 4 q47 27 rfl rfl) (Classical.byContradiction q283) q263 (Tropic.Mag.twoMark q6 p) :); have q304 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q11 _
     (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) q7 _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) q12 _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) (@Eq.refl (Scale.R G) q12) (@Tropic.Step.cmp_z q6 p q12 q14 q20))) _ q287 :);
     have q307 := (fun (q303 : Tropic.Cmp q6 q32 q48 q14) => have q305 := (Tropic.Mag.plus _ _ _ _ q304 _ (@Tropic.Mag.plus q6 q59 p _ q290 _ (@Tropic.Mag.weak q6 q59 p q32 q48 _ (Tropic.spot_intro q6 q59 5 q48 27 rfl rfl) q14 _
     (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) q303 q285 (Tropic.Mag.twoMark q6 p))) :); have q306 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) _ _
     (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) q20 q221 _ q305 (@Tropic.checked q6 q59 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q306 :) :); have q308 := (Tropic.X.D.small q6 true q48 true q14 q188
     (Tropic.X.NF.atom q6 q14) q307 :); have q324 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q308 q309) q317 q323 :); have q342 := (fun (q291 : ¬Tropic.Cmp q6 q32 q48 q9) =>
     have q298 := (Tropic.X.D.small q6 true q48 true q9 q109 (Tropic.X.NF.atom q6 q9) q291 :); have q302 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q298 q299) (Tropic.X.D.good _ _ q48 false _ q296 q297 q29) q301 :);
     have q337 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q302 q324 q328) q336 :); (Tropic.Step.prod_nz q6 q7 q47 q48 (@Eq.refl (Scale.R G) q48) q22 q284 (Tropic.Step.sign_zero _ _ q337 q340) :) :);
     have q343 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q59 5 q48 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 6 q9 27 rfl rfl) (Classical.byContradiction q342) q285 (Tropic.Mag.twoMark q6 p) :);
     have q344 := (Tropic.Mag.plus _ _ _ _ q260 _ (Tropic.Mag.plus _ _ _ _ q290 _ q343) :); have q345 := (Tropic.Mag.plus _ _ _ _ q288 _ (Tropic.Mag.plus _ _ _ _ q289 _ q344) :); have q346 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) q20 q221 _ q345 (@Tropic.checked q6 q59 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q346 :) :);
     have q350 := (Tropic.X.D.negate q6 false q34 q203 q349 (Tropic.X.D.small _ false _ true _ _ q217 q347) q348 :); have q397 := (fun (q216 : ¬Tropic.Cmp q6 q32 q34 q58) => have q380 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.small _ false _ false _ _ q212 q216) (Tropic.X.D.plus _ _ _ _ _ _ q350 q370 q373) q379 :); have q395 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q171 q380 q385) q394 :); (Tropic.Step.prod_nz _ q33 q9 _
     (@Eq.refl (Scale.R G) q34) q42 q44 q395 :) :); have q412 := (fun (q215 : ¬Tropic.Promo q6 true q57 q14) => have q398 := (Tropic.X.D.lack q6 q57 true q14 q188 (Tropic.X.NF.atom q6 q14) q215 :); have q407 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q398 q399) q400 q406 :); have q410 := (Tropic.Step.sign_zero _ q57 (Tropic.Op.maxX q6 q13 q310) (Tropic.X.D.doneNeg _ _ _ _ _ q407 q193 q409) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q397) (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44) (Tropic.Step.prod_right _ q3 _ q58 rfl q410) :) :); have q413 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q412) :); have q416 := (fun
     (q414 : Tropic.Good q6 false false q57) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q397) (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44) (Tropic.Step.prod_right _ q3 _ q58 rfl q414) :);
     have q419 := (Tropic.Mag.plus _ _ _ _ q67 _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q3 _ (Tropic.spot_intro q6 q59 14 q3 27 rfl rfl) q57 _ (@Tropic.spot_intro q6 q59 16 q57 27 rfl rfl) q58 _
     (@Tropic.spot_intro q6 q59 17 q58 27 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q32 q34 q58 (Classical.byContradiction q397) (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44)))) :); have q420 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q11 _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) q7 _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) q12 _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) (@Eq.refl (Scale.R G) q12)
     (@Tropic.Step.cmp_z q6 p q12 q14 q20))) _ q419 :); have q421 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q61 _ q228) _ q420 :); have q424 := (fun (q418 : Tropic.Cmp q6 q32 q11 (Tilt.M t)) =>
     have q422 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q59 p _ q65 _ (@Tropic.Mag.weak q6 q59 p q32 q34 _ (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) q58 _ (@Tropic.spot_intro q6 q59 17 q58 27 rfl rfl)
     (Classical.byContradiction q397) (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44) (Tropic.Mag.twoMark q6 p))) _ (@Tropic.Mag.plus q6 q59 p _ (@Tropic.Mag.weak q6 q59 p q32 q57 _ (@Tropic.spot_intro q6 q59 16 q57 27 rfl rfl) q14 _
     (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) q413 q416 (Tropic.Mag.twoMark q6 p)) _ (@Tropic.Mag.plus q6 q59 p _ q260 _ (@Tropic.Mag.weak q6 q59 p q32 q11 _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) _ _ q225 q418 q263
     (Tropic.Mag.twoMark q6 p)))) :); have q423 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) q20 (Tropic.Step.cmp_link _ q32 _ _ q413 q416) _
     (Tropic.Mag.plus _ _ _ _ q421 _ q422) (@Tropic.checked q6 q59 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q423 :) :); have q425 := (Tropic.X.D.small q6 false q11 false (Tilt.M t) q270 (Tropic.X.NF.atom q6
     (Tilt.M t)) q424 :); have q429 := (fun (q417 : ¬Tropic.Cmp q6 q32 q11 q47) => have q426 := (Tropic.X.D.plus _ _ _ _ _ _ q425 (@Tropic.X.D.negate q6 _ q11 _ _ (@Tropic.X.D.small q6 _ q11 _ q47 _ q275 q417) q277) q280 :);
     have q427 := (Tropic.X.D.donePos _ _ _ _ q426 (Tropic.X.NF.atom q6 q11) :); (Tropic.Step.cmp_z _ _ _ _ q20 (Tropic.Step.prod_left q6 q11 q7 q12 rfl q427) :) :); have q430 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q429) q263 :); have q431 := (Tropic.Step.prod_nz q6 q7 q47 q48 (@Eq.refl (Scale.R G) q48) q22 q430 :); have q432 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) _ _
     (Tropic.spot_intro q6 q59 4 q47 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 5 q48 27 rfl rfl) rfl q431 :); have q433 := (Tropic.Mag.ofUnit _ _ p _ (Tropic.Mag.negUnit _ _ _ q432) :); have q434 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q11 _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) q7 _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) q12 _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) (@Eq.refl (Scale.R G) q12)
     (@Tropic.Step.cmp_z q6 p q12 q14 q20))) _ q433 :); have q435 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 4 q47 27 rfl rfl) (Classical.byContradiction q429) q263
     (Tropic.Mag.twoMark q6 p) :); have q438 := (Tropic.Mag.plus _ _ _ _ q433 _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q3 _ (Tropic.spot_intro q6 q59 14 q3 27 rfl rfl) q57 _
     (@Tropic.spot_intro q6 q59 16 q57 27 rfl rfl) q58 _ (@Tropic.spot_intro q6 q59 17 q58 27 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q32 q34 q58 (Classical.byContradiction q397) (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44)))) :);
     have q439 := (Tropic.Mag.plus _ _ _ _ q222 _ (Tropic.Mag.plus _ _ _ _ q67 _ q438) :); have q442 := (fun (q437 : Tropic.Cmp q6 q32 q48 q9) => have q440 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q59 p _
     (@Tropic.Mag.weak q6 q59 p q32 q34 _ (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) q58 _ (@Tropic.spot_intro q6 q59 17 q58 27 rfl rfl) (Classical.byContradiction q397) (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44)
     (Tropic.Mag.twoMark q6 p)) _ (@Tropic.Mag.weak q6 q59 p q32 q57 _ (@Tropic.spot_intro q6 q59 16 q57 27 rfl rfl) q14 _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) q413 q416 (Tropic.Mag.twoMark q6 p))) _
     (@Tropic.Mag.plus q6 q59 p _ q260 _ (@Tropic.Mag.plus q6 q59 p _ q435 _ (@Tropic.Mag.weak q6 q59 p q32 q48 _ (Tropic.spot_intro q6 q59 5 q48 27 rfl rfl) q9 _ (Tropic.spot_intro q6 q59 6 q9 27 rfl rfl) q437 q431
     (Tropic.Mag.twoMark q6 p)))) :); have q441 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) q20 (Tropic.Step.cmp_link _ q32 _ _ q413 q416) _
     (Tropic.Mag.plus _ _ _ _ q439 _ q440) (@Tropic.checked q6 q59 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q441 :) :); have q443 := (Tropic.X.D.small q6 true q48 true q9 q109 (Tropic.X.NF.atom q6 q9) q442 :);
     have q444 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q443 q299) (Tropic.X.D.good _ _ q48 false _ q296 q297 q29) q301 :); have q448 := (fun (q436 : ¬Tropic.Cmp q6 q32 q48 q14) =>
     have q445 := (Tropic.X.D.plus _ _ _ _ _ _ q444 (@Tropic.X.D.plus q6 _ q48 q321 _ _ (@Tropic.X.D.negate q6 _ q48 q188 q321 (@Tropic.X.D.small q6 _ q48 _ q14 q188 (Tropic.X.NF.atom q6 q14) q436) q309) q317 q323) q328 :);
     have q446 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q445 q336) q340 :); (Tropic.Step.prod_nz q6 q7 q47 q48 (@Eq.refl (Scale.R G) q48) q22 q430 q446 :) :); have q449 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q59 5 q48 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) (Classical.byContradiction q448) q431 (Tropic.Mag.twoMark q6 p) :); have q450 := (Tropic.Mag.plus _ _ _ _ q434 _
     (Tropic.Mag.plus _ _ _ _ q435 _ q449) :); have q451 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) q20 (Tropic.Step.cmp_link _ q32 _ _ q413 q416) _ q450
     (@Tropic.checked q6 q59 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q451 :) :); have q453 := (Tropic.Step.prod_left q6 q3 q57 q58 rfl (Classical.byContradiction q452) :); have q455 := (fun
     (q213 : Tropic.Cmp q6 q32 q34 q58) => Tropic.Step.cmp_link _ _ _ _ q213 (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44) q453 :); have q459 := (fun (q31 : ¬Tropic.Cmp q6 q32 q34 q35) => have q456 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.small _ false _ false _ _ q212 q455) (@Tropic.X.D.plus q6 _ q34 q349 _ _ (@Tropic.X.D.negate q6 _ q34 q203 q349 (@Tropic.X.D.small q6 _ q34 _ q35 q203 q217 q31) q348) q370 q373) q379 :);
     have q457 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q171 q456 q385) q394 :); (Tropic.Step.prod_nz _ q33 q9 _ (@Eq.refl (Scale.R G) q34) q42 q44 q457 :) :); have q460 := (Tropic.Step.prod_left q6 q3 q14 q35 rfl
     (Classical.byContradiction q452) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q459) (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 q44) q460 :) :); have q463 := (Tropic.X.D.lack q6 q8 true q9 q109
     (Tropic.X.NF.atom q6 q9) q462 :); have q485 := (fun (q4 : ¬Tropic.Promo q6 true q8 q14) => have q464 := (Tropic.X.D.lack q6 q8 true q14 q188 (Tropic.X.NF.atom q6 q14) q4 :); have q467 := (Tropic.X.D.plus q6 true q8 q300 q321 q466
     (Tropic.X.D.negate _ _ _ _ _ q463 q299) (Tropic.X.D.negate _ _ _ _ _ q464 q309) q465 :); have q481 := (Tropic.X.D.plus q6 true q8 q466 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q6) q474 q109) q470 q467
     (Tropic.X.D.plus _ _ _ _ _ _ q468 q472 q477) q480 :); have q483 := (Tropic.X.D.doneNeg q6 true q8 q470 q296 q481 q297 q482 :); (Tropic.Step.prod_nz q6 (Tilt.M t) q7 q8 rfl q18 q22 (Tropic.Step.sign_zero _ _ q29 q483) :) :);
     have q486 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q485) :); have q492 := (fun (q488 : Tropic.Cmp q6 q32 q11 (Tilt.M t)) => have q490 := (Tropic.Mag.plus _ _ _ _ q489 _ (@Tropic.Mag.plus q6 q59 p _
     (@Tropic.Mag.weak q6 q59 p q32 q8 _ (Tropic.spot_intro q6 q59 7 q8 27 rfl rfl) q14 _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) q486 q43 (Tropic.Mag.twoMark q6 p)) _ (@Tropic.Mag.weak q6 q59 p q32 q11 _
     (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) _ _ q225 q488 q263 (Tropic.Mag.twoMark q6 p))) :); have q491 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) _ _
     (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) q20 (Tropic.Step.cmp_link _ q32 _ _ q486 q43) _ q490 (@Tropic.checked q6 q59 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q491 :) :);
     have q493 := (Tropic.X.D.small q6 false q11 false (Tilt.M t) q270 (Tropic.X.NF.atom q6 (Tilt.M t)) q492 :); have q497 := (fun (q487 : ¬Tropic.Cmp q6 q32 q11 q47) => have q494 := (Tropic.X.D.plus _ _ _ _ _ _ q493
     (@Tropic.X.D.negate q6 _ q11 _ _ (@Tropic.X.D.small q6 _ q11 _ q47 _ q275 q487) q277) q280 :); have q495 := (Tropic.X.D.donePos _ _ _ _ q494 (Tropic.X.NF.atom q6 q11) :); (Tropic.Step.cmp_z _ _ _ _ q20
     (Tropic.Step.prod_left q6 q11 q7 q12 rfl q495) :) :); have q498 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q497) q263 :); have q499 := (Tropic.Step.prod_nz q6 q7 q47 q48 (@Eq.refl (Scale.R G) q48) q22 q498 :);
     have q500 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 4 q47 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 5 q48 27 rfl rfl) rfl q499 :); have q501 := (Tropic.Mag.ofUnit _ _ p _
     (Tropic.Mag.negUnit _ _ _ q500) :); have q637 := (fun (q502 : Tropic.Cmp q6 q32 q8 q9) => have q505 := (Tropic.Step.prod_nz q6 q33 q9 q34 rfl q42 (Tropic.Step.cmp_link _ _ _ _ q502 q43) :); have q509 := (fun
     (q504 : Tropic.Cmp q6 q32 q34 q10) => have q506 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.negUnit q6 q59 _ (@Tropic.Mag.ofMul q6 q59 q33 _ (Tropic.spot_intro q6 q59 10 q33 27 rfl rfl) q9 _
     (Tropic.spot_intro q6 q59 6 q9 27 rfl rfl) q34 _ (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) (@Eq.refl (Scale.R G) q34) q505))) _ (@Tropic.Mag.plus q6 q59 p _ (@Tropic.Mag.weak q6 q59 p q32 q8 _
     (Tropic.spot_intro q6 q59 7 q8 27 rfl rfl) q9 _ (Tropic.spot_intro q6 q59 6 q9 27 rfl rfl) q502 q43 (Tropic.Mag.twoMark q6 p)) _ (@Tropic.Mag.weak q6 q59 p q32 q34 _ (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) q10 _
     (Tropic.spot_intro q6 q59 8 q10 27 rfl rfl) q504 q505 (Tropic.Mag.twoMark q6 p))) :); have q507 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q62 _ q61) _ q506 :); have q508 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q59 8 q10 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 7 q8 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@tiny G κ C Ω qi1 qi2 qi3 V pos p s t P)) (Tropic.Step.cmp_link _ _ _ _ q504 q505) _ q507
     (@Tropic.checked q6 q59 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q508 :) :); have q510 := (Tropic.X.D.small q6 false q34 true q10 q73 (Tropic.X.NF.atom q6 q10) q509 :); have q520 := (fun
     (q511 : Tropic.Cmp q6 q32 q34 q56) => have q516 := (fun (q512 : ¬Tropic.Promo q6 true q56 q10) => have q513 := (Tropic.X.D.donePos _ _ _ _ (@Tropic.X.D.plus q6 _ q56 q118 _ _ (@Tropic.X.D.negate q6 _ q56 q73 q118
     (@Tropic.X.D.lack q6 q56 _ q10 q73 (Tropic.X.NF.atom q6 q10) q512) q75) q148 q151) q124 :); have q514 := (Tropic.Step.prod_sign _ _ _ q153 rfl _ _ q136 q513 :); (Tropic.Step.prod_nz q6 q49 q56 q153 (@Eq.refl (Scale.R G) q153) q131
     (Tropic.Step.cmp_link _ _ _ _ q511 q505) (Tropic.Step.sign_zero _ _ q514 q156) :) :); have q517 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q516) :); have q518 := (Tropic.Step.cmp_link _ q32 _ _ q517
     (Tropic.Step.cmp_link _ _ _ _ q511 q505) :); have q519 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q59 8 q10 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) q509 q518 _ (@Tropic.Mag.plus q6 q59 q32 _
     (@Tropic.Mag.weak q6 q59 q32 q32 q34 _ (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) q56 _ (@Tropic.spot_intro q6 q59 12 q56 27 rfl rfl) q511 q505 (@Tropic.Mag.rootMark q6 q32)) _ (@Tropic.Mag.weak q6 q59 q32 q32 q56 _
     (@Tropic.spot_intro q6 q59 12 q56 27 rfl rfl) q10 _ (Tropic.spot_intro q6 q59 8 q10 27 rfl rfl) q517 (Tropic.Step.cmp_link _ _ _ _ q511 q505) (@Tropic.Mag.rootMark q6 q32))) (@Tropic.checked q6 q59 _ 27 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q519 :) :); have q521 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q124 q520) q165 :); have q522 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q510 q75) q521 q170 :);
     have q533 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q11 _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) q7 _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) q12 _
     (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) (@Eq.refl (Scale.R G) q12) (@Tropic.Step.cmp_z q6 p q12 q14 q20))) _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.negUnit q6 q59 _ (@Tropic.Mag.ofMul q6 q59 q33 _
     (Tropic.spot_intro q6 q59 10 q33 27 rfl rfl) q9 _ (Tropic.spot_intro q6 q59 6 q9 27 rfl rfl) q34 _ (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) (@Eq.refl (Scale.R G) q34) q505))) :); have q534 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q61 _ q228) _ q533 :); have q535 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q59 7 q8 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 6 q9 27 rfl rfl) q502 q43 (Tropic.Mag.twoMark q6 p) :);
     have q628 := (fun (q524 : ¬Tropic.Good q6 false false q3) => have q543 := (fun (q538 : ¬Tropic.Cmp q6 q32 q3 q37) => have q539 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q6 _ q3 _ _ _ (@Tropic.X.D.negate q6 _ q3 _ _
     (@Tropic.X.D.small q6 _ q3 _ q37 _ (Tropic.X.NF.one q6) q538) q242) q250 q252) (Tropic.X.NF.atom q6 q3) q254 :); have q540 := (Tropic.Step.prod_sign q6 q50 q3 q51 rfl false true q238 q539 :);
     have q541 := (Tropic.Step.prod_sign q6 q49 q51 q52 rfl false true q136 q540 :); (Tropic.Step.prod_nz q6 q49 q51 q52 rfl q131 (Tropic.Step.prod_nz q6 q50 q3 q51 rfl q237 q524) (Tropic.Step.sign_zero _ _ q240 q541) :) :);
     have q544 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q59 14 q3 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 9 q37 27 rfl rfl) (Classical.byContradiction q543) q524 (Tropic.Mag.twoMark q6 p) :); have q578 := (fun
     (q527 : Tropic.Cmp q6 q32 q34 q35) => have q530 := (fun (q528 : Tropic.Good q6 false false q14) => Tropic.Step.cmp_link _ _ _ _ q527 q505 (Tropic.Step.prod_right q6 q3 q14 q35 rfl q528) :); have q536 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q3 _ (Tropic.spot_intro q6 q59 14 q3 27 rfl rfl) q14 _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) q35 _ (Tropic.spot_intro q6 q59 15 q35 27 rfl rfl) rfl
     (@Tropic.Step.cmp_link q6 q32 q34 q35 q527 q505))) _ q535 :); have q537 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 15 q35 27 rfl rfl) q527 q505
     (Tropic.Mag.twoMark q6 p) :); have q549 := (fun (q532 : Tropic.Cmp q6 q32 q11 (Tilt.M t)) => have q545 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) _ _ q225 q532 q263 (Tropic.Mag.twoMark q6 p) :);
     have q546 := (Tropic.Mag.plus _ _ _ _ q537 _ (Tropic.Mag.plus _ _ _ _ q544 _ q545) :); have q547 := (Tropic.Mag.plus _ _ _ _ q534 _ (Tropic.Mag.plus _ _ _ _ q536 _ q546) :); have q548 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) q20 q530 _ q547 (@Tropic.checked q6 q59 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q548 :) :);
     have q550 := (Tropic.X.D.small q6 false q11 false (Tilt.M t) q270 (Tropic.X.NF.atom q6 (Tilt.M t)) q549 :); have q554 := (fun (q531 : ¬Tropic.Cmp q6 q32 q11 q47) => have q551 := (Tropic.X.D.plus _ _ _ _ _ _ q550
     (@Tropic.X.D.negate q6 _ q11 _ _ (@Tropic.X.D.small q6 _ q11 _ q47 _ q275 q531) q277) q280 :); have q552 := (Tropic.X.D.donePos _ _ _ _ q551 (Tropic.X.NF.atom q6 q11) :); (Tropic.Step.cmp_z _ _ _ _ q20
     (Tropic.Step.prod_left q6 q11 q7 q12 rfl q552) :) :); have q555 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q554) q263 :); have q556 := (Tropic.Step.prod_nz q6 q7 q47 q48 (@Eq.refl (Scale.R G) q48) q22 q555 :);
     have q557 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 4 q47 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 5 q48 27 rfl rfl) rfl q556 :); have q558 := (Tropic.Mag.ofUnit _ _ p _
     (Tropic.Mag.negUnit _ _ _ q557) :); have q559 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.negUnit q6 q59 _ (@Tropic.Mag.ofMul q6 q59 q33 _ (Tropic.spot_intro q6 q59 10 q33 27 rfl rfl) q9 _
     (Tropic.spot_intro q6 q59 6 q9 27 rfl rfl) q34 _ (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) (@Eq.refl (Scale.R G) q34) q505))) _ q558 :); have q560 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q59 p _
     (@Tropic.Mag.ofMul q6 q59 q3 _ (Tropic.spot_intro q6 q59 14 q3 27 rfl rfl) q14 _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) q35 _ (Tropic.spot_intro q6 q59 15 q35 27 rfl rfl) rfl
     (@Tropic.Step.cmp_link q6 q32 q34 q35 q527 q505))) _ q537 :); have q561 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 4 q47 27 rfl rfl) (Classical.byContradiction q554) q263
     (Tropic.Mag.twoMark q6 p) :); have q564 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q11 _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) q7 _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) q12 _
     (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) (@Eq.refl (Scale.R G) q12) (@Tropic.Step.cmp_z q6 p q12 q14 q20))) _ q558 :); have q567 := (fun (q563 : Tropic.Cmp q6 q32 q48 q14) => have q565 := (Tropic.Mag.plus _ _ _ _ q564 _
     (@Tropic.Mag.plus q6 q59 p _ q561 _ (@Tropic.Mag.weak q6 q59 p q32 q48 _ (Tropic.spot_intro q6 q59 5 q48 27 rfl rfl) q14 _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) q563 q556 (Tropic.Mag.twoMark q6 p))) :);
     have q566 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) q20 q530 _ q565 (@Tropic.checked q6 q59 _ 27 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q566 :) :); have q568 := (Tropic.X.D.small q6 true q48 true q14 q188 (Tropic.X.NF.atom q6 q14) q567 :); have q569 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q568 q309) q317 q323 :);
     have q573 := (fun (q562 : ¬Tropic.Cmp q6 q32 q48 q9) => have q570 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.plus q6 _ q48 q300 q296 _ (@Tropic.X.D.negate q6 _ q48 q109 q300 (@Tropic.X.D.small q6 _ q48 _ q9 q109
     (Tropic.X.NF.atom q6 q9) q562) q299) (Tropic.X.D.good _ _ q48 false _ q296 q297 q29) q301) q569 q328 :); have q571 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q570 q336) q340 :); (Tropic.Step.prod_nz q6 q7 q47 q48
     (@Eq.refl (Scale.R G) q48) q22 q555 q571 :) :); have q574 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q59 5 q48 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 6 q9 27 rfl rfl) (Classical.byContradiction q573) q556
     (Tropic.Mag.twoMark q6 p) :); have q575 := (Tropic.Mag.plus _ _ _ _ q544 _ (Tropic.Mag.plus _ _ _ _ q561 _ q574) :); have q576 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q222 _ q559) _
     (Tropic.Mag.plus _ _ _ _ q560 _ q575) :); have q577 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) q20 q530 _ q576 (@Tropic.checked q6 q59 _ 27 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q577 :) :); have q579 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q217 q578) q348 :); have q583 := (fun (q526 : ¬Tropic.Cmp q6 q32 q34 q58) =>
     have q580 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.small q6 _ q34 _ q58 _ q212 q526) (Tropic.X.D.plus _ _ _ _ _ _ q579 q370 q373) q379 :); have q581 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q522 q580 q385) q394 :); (Tropic.Step.prod_nz _ q33 q9 _ (@Eq.refl (Scale.R G) q34) q42 (Tropic.Step.cmp_link _ _ _ _ q502 q43) q581 :) :); have q587 := (fun (q525 : ¬Tropic.Promo q6 true q57 q14) =>
     have q584 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q6 _ q57 _ _ _ (@Tropic.X.D.scale q6 _ q57 _ 2 0 q188 _ (@Tropic.X.D.lack q6 q57 _ q14 q188 (Tropic.X.NF.atom q6 q14) q525) q399) q400 q406) q193 q409 :);
     have q585 := (Tropic.Step.sign_zero _ q57 (Tropic.Op.maxX q6 q13 q310) q584 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q583) q505 (Tropic.Step.prod_right _ q3 _ q58 rfl q585) :) :);
     have q588 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q587) :); have q591 := (fun (q589 : Tropic.Good q6 false false q57) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q583) q505
     (Tropic.Step.prod_right _ q3 _ q58 rfl q589) :); have q594 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.negUnit q6 q59 _ (@Tropic.Mag.ofMul q6 q59 q33 _ (Tropic.spot_intro q6 q59 10 q33 27 rfl rfl) q9 _
     (Tropic.spot_intro q6 q59 6 q9 27 rfl rfl) q34 _ (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) (@Eq.refl (Scale.R G) q34) q505))) _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q3 _
     (Tropic.spot_intro q6 q59 14 q3 27 rfl rfl) q57 _ (@Tropic.spot_intro q6 q59 16 q57 27 rfl rfl) q58 _ (@Tropic.spot_intro q6 q59 17 q58 27 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q32 q34 q58 (Classical.byContradiction q583) q505))) :);
     have q595 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q11 _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) q7 _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) q12 _
     (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) (@Eq.refl (Scale.R G) q12) (@Tropic.Step.cmp_z q6 p q12 q14 q20))) _ q594 :); have q596 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q61 _ q228) _ q595 :); have q599 := (fun
     (q593 : Tropic.Cmp q6 q32 q11 (Tilt.M t)) => have q597 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q59 p _ q535 _ (@Tropic.Mag.weak q6 q59 p q32 q34 _ (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) q58 _
     (@Tropic.spot_intro q6 q59 17 q58 27 rfl rfl) (Classical.byContradiction q583) q505 (Tropic.Mag.twoMark q6 p))) _ (@Tropic.Mag.plus q6 q59 p _ (@Tropic.Mag.weak q6 q59 p q32 q57 _ (@Tropic.spot_intro q6 q59 16 q57 27 rfl rfl) q14 _
     (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) q588 q591 (Tropic.Mag.twoMark q6 p)) _ (@Tropic.Mag.plus q6 q59 p _ q544 _ (@Tropic.Mag.weak q6 q59 p q32 q11 _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) _ _ q225 q593 q263
     (Tropic.Mag.twoMark q6 p)))) :); have q598 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) q20 (Tropic.Step.cmp_link _ q32 _ _ q588 q591) _
     (Tropic.Mag.plus _ _ _ _ q596 _ q597) (@Tropic.checked q6 q59 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q598 :) :); have q600 := (Tropic.X.D.small q6 false q11 false (Tilt.M t) q270 (Tropic.X.NF.atom q6
     (Tilt.M t)) q599 :); have q604 := (fun (q592 : ¬Tropic.Cmp q6 q32 q11 q47) => have q601 := (Tropic.X.D.plus _ _ _ _ _ _ q600 (@Tropic.X.D.negate q6 _ q11 _ _ (@Tropic.X.D.small q6 _ q11 _ q47 _ q275 q592) q277) q280 :);
     have q602 := (Tropic.X.D.donePos _ _ _ _ q601 (Tropic.X.NF.atom q6 q11) :); (Tropic.Step.cmp_z _ _ _ _ q20 (Tropic.Step.prod_left q6 q11 q7 q12 rfl q602) :) :); have q605 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q604) q263 :); have q606 := (Tropic.Step.prod_nz q6 q7 q47 q48 (@Eq.refl (Scale.R G) q48) q22 q605 :); have q607 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) _ _
     (Tropic.spot_intro q6 q59 4 q47 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 5 q48 27 rfl rfl) rfl q606 :); have q608 := (Tropic.Mag.ofUnit _ _ p _ (Tropic.Mag.negUnit _ _ _ q607) :); have q609 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q11 _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) q7 _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) q12 _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) (@Eq.refl (Scale.R G) q12)
     (@Tropic.Step.cmp_z q6 p q12 q14 q20))) _ q608 :); have q610 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 4 q47 27 rfl rfl) (Classical.byContradiction q604) q263
     (Tropic.Mag.twoMark q6 p) :); have q613 := (Tropic.Mag.plus _ _ _ _ q608 _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q3 _ (Tropic.spot_intro q6 q59 14 q3 27 rfl rfl) q57 _
     (@Tropic.spot_intro q6 q59 16 q57 27 rfl rfl) q58 _ (@Tropic.spot_intro q6 q59 17 q58 27 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q32 q34 q58 (Classical.byContradiction q583) q505))) :); have q614 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.negUnit q6 q59 _ (@Tropic.Mag.ofMul q6 q59 q33 _ (Tropic.spot_intro q6 q59 10 q33 27 rfl rfl) q9 _ (Tropic.spot_intro q6 q59 6 q9 27 rfl rfl) q34 _
     (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) (@Eq.refl (Scale.R G) q34) q505))) _ q613 :); have q618 := (fun (q612 : Tropic.Cmp q6 q32 q48 q9) => have q615 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q59 p _
     (@Tropic.Mag.weak q6 q59 p q32 q34 _ (Tropic.spot_intro q6 q59 11 q34 27 rfl rfl) q58 _ (@Tropic.spot_intro q6 q59 17 q58 27 rfl rfl) (Classical.byContradiction q583) q505 (Tropic.Mag.twoMark q6 p)) _
     (@Tropic.Mag.weak q6 q59 p q32 q57 _ (@Tropic.spot_intro q6 q59 16 q57 27 rfl rfl) q14 _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) q588 q591 (Tropic.Mag.twoMark q6 p))) _ (@Tropic.Mag.plus q6 q59 p _ q544 _
     (@Tropic.Mag.plus q6 q59 p _ q610 _ (@Tropic.Mag.weak q6 q59 p q32 q48 _ (Tropic.spot_intro q6 q59 5 q48 27 rfl rfl) q9 _ (Tropic.spot_intro q6 q59 6 q9 27 rfl rfl) q612 q606 (Tropic.Mag.twoMark q6 p)))) :);
     have q616 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q222 _ q614) _ q615 :); have q617 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) q20
     (Tropic.Step.cmp_link _ q32 _ _ q588 q591) _ q616 (@Tropic.checked q6 q59 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q617 :) :); have q619 := (Tropic.X.D.small q6 true q48 true q9 q109 (Tropic.X.NF.atom q6 q9) q618 :);
     have q620 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q619 q299) (Tropic.X.D.good _ _ q48 false _ q296 q297 q29) q301 :); have q624 := (fun (q611 : ¬Tropic.Cmp q6 q32 q48 q14) =>
     have q621 := (Tropic.X.D.plus _ _ _ _ _ _ q620 (@Tropic.X.D.plus q6 _ q48 q321 _ _ (@Tropic.X.D.negate q6 _ q48 q188 q321 (@Tropic.X.D.small q6 _ q48 _ q14 q188 (Tropic.X.NF.atom q6 q14) q611) q309) q317 q323) q328 :);
     have q622 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q621 q336) q340 :); (Tropic.Step.prod_nz q6 q7 q47 q48 (@Eq.refl (Scale.R G) q48) q22 q605 q622 :) :); have q625 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q59 5 q48 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) (Classical.byContradiction q624) q606 (Tropic.Mag.twoMark q6 p) :); have q626 := (Tropic.Mag.plus _ _ _ _ q609 _
     (Tropic.Mag.plus _ _ _ _ q610 _ q625) :); have q627 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) q20 (Tropic.Step.cmp_link _ q32 _ _ q588 q591) _ q626
     (@Tropic.checked q6 q59 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q627 :) :); have q629 := (Tropic.Step.prod_left q6 q3 q57 q58 rfl (Classical.byContradiction q628) :); have q630 := (fun
     (q523 : Tropic.Cmp q6 q32 q34 q58) => Tropic.Step.cmp_link _ _ _ _ q523 q505 q629 :); have q634 := (fun (q503 : ¬Tropic.Cmp q6 q32 q34 q35) => have q631 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q212 q630)
     (@Tropic.X.D.plus q6 _ q34 q349 _ _ (@Tropic.X.D.negate q6 _ q34 q203 q349 (@Tropic.X.D.small q6 _ q34 _ q35 q203 q217 q503) q348) q370 q373) q379 :); have q632 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q522 q631 q385) q394 :); (Tropic.Step.prod_nz _ q33 q9 _ (@Eq.refl (Scale.R G) q34) q42 (Tropic.Step.cmp_link _ _ _ _ q502 q43) q632 :) :); have q635 := (Tropic.Step.prod_left q6 q3 q14 q35 rfl
     (Classical.byContradiction q628) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q634) q505 q635 :) :); have q640 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q59 p _ (@Tropic.Mag.ofMul q6 q59 q11 _
     (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) q7 _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) q12 _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) (@Eq.refl (Scale.R G) q12) (@Tropic.Step.cmp_z q6 p q12 q14 q20))) _ q501 :);
     have q643 := (fun (q639 : Tropic.Cmp q6 q32 q48 q14) => have q641 := (Tropic.Mag.plus _ _ _ _ q640 _ (@Tropic.Mag.plus q6 q59 p _ (@Tropic.Mag.weak q6 q59 p q32 q11 _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) q47 _
     (Tropic.spot_intro q6 q59 4 q47 27 rfl rfl) (Classical.byContradiction q497) q263 (Tropic.Mag.twoMark q6 p)) _ (@Tropic.Mag.weak q6 q59 p q32 q48 _ (Tropic.spot_intro q6 q59 5 q48 27 rfl rfl) q14 _
     (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) q639 q499 (Tropic.Mag.twoMark q6 p))) :); have q642 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) q20
     (Tropic.Step.cmp_link _ q32 _ _ q486 q43) _ q641 (@Tropic.checked q6 q59 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q642 :) :); have q644 := (Tropic.X.D.small q6 true q48 true q14 q188 (Tropic.X.NF.atom q6 q14) q643 :);
     have q645 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q644 q309) q317 q323 :); have q649 := (fun (q638 : ¬Tropic.Cmp q6 q32 q48 q9) => have q646 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.plus q6 _ q48 q300 q296 _
     (@Tropic.X.D.negate q6 _ q48 q109 q300 (@Tropic.X.D.small q6 _ q48 _ q9 q109 (Tropic.X.NF.atom q6 q9) q638) q299) (Tropic.X.D.good _ _ q48 false _ q296 q297 q29) q301) q645 q328 :); have q647 := (Tropic.Step.sign_zero _ _
     (Tropic.X.D.donePos _ _ _ _ q646 q336) q340 :); (Tropic.Step.prod_nz q6 q7 q47 q48 (@Eq.refl (Scale.R G) q48) q22 q498 q647 :) :); have q650 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q649) q499 :);
     have q651 := (Tropic.Mag.strong _ _ p _ _ _ (Tropic.spot_intro q6 q59 6 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 7 q8 27 rfl rfl) q637 q650 :); have q652 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q59 p _
     (@Tropic.Mag.ofMul q6 q59 q11 _ (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) q7 _ (Tropic.spot_intro q6 q59 3 q7 27 rfl rfl) q12 _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) (@Eq.refl (Scale.R G) q12)
     (@Tropic.Step.cmp_z q6 p q12 q14 q20))) _ (Tropic.Mag.plus _ _ _ _ q501 _ q651) :); have q653 := (Tropic.Mag.plus _ _ _ _ q652 _ (@Tropic.Mag.plus q6 q59 p _ (@Tropic.Mag.weak q6 q59 p q32 q8 _
     (Tropic.spot_intro q6 q59 7 q8 27 rfl rfl) q14 _ (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) q486 q43 (Tropic.Mag.twoMark q6 p)) _ (@Tropic.Mag.plus q6 q59 p _ (@Tropic.Mag.weak q6 q59 p q32 q11 _
     (Tropic.spot_intro q6 q59 2 q11 27 rfl rfl) q47 _ (Tropic.spot_intro q6 q59 4 q47 27 rfl rfl) (Classical.byContradiction q497) q263 (Tropic.Mag.twoMark q6 p)) _ (@Tropic.Mag.weak q6 q59 p q32 q48 _
     (Tropic.spot_intro q6 q59 5 q48 27 rfl rfl) q9 _ (Tropic.spot_intro q6 q59 6 q9 27 rfl rfl) (Classical.byContradiction q649) q499 (Tropic.Mag.twoMark q6 p)))) :); have q655 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q59 0 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q59 1 q12 27 rfl rfl) q20 (Tropic.Step.cmp_link _ q32 _ _ q486 q43) _ q653 q654 :); (Tropic.Mag.finish _ _ q655 :)
   exact Classical.byContradiction q656)

def glass : Glass s.lab P.lab p where
  showCut a := P.throwCut (s.up a)
  legal := by exact fun I => plot_fun fun J r x a => Plot.app (legal_throw P J) (Plot.app (Tray.legal_up s J) ‹Plot x›)
  mono := by
    intro a b e
    exact P.codec.mono (s.up a).legal (s.up b).legal (fun w => (s.box w).up_le_up.mpr (e w))
  leak := P.leak

theorem throw_mono {a b : (room Ω pos).Cut} (e : a.leak b ≺ₐ[p] s.share) :
    wall p (P.throwCut a) ≤ wall p (P.throwCut b) := by
  rw [wall_le]
  have u := P.upper a b; rw [room_mass (pos := P.positive)] at u
  unfold Tray.share at e
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := P.codec.n
   let q6 := mass (Tray.lab s)
   let q7 := q5 * q6
   let q8 := dim (Sector.obj (screen P))
   let q9 := q8 - q7
   let q10 := |q9|
   let q11 := Tropic.Step.zero q4
   let q12 := mass (room Ω pos)
   let q13 := Tropic.Step.one q4
   let q14 := Cut.leak (throwCut P a) (throwCut P b)
   let q15 := q8 * q14
   let q16 := q12 * Cut.leak a b
   let q17 := q5 * q16
   let q18 := Tropic.Op.inv q4 q12
   let q19 := Tropic.Op.sub q4 q15 q17
   let q20 := Tropic.Op.sub q4 (Tilt.M t) q5
   let q21 : (Tropic.Basis q4) := { base := 27, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q7) (Tropic.fork q4 2 (fun h => q9) (Tropic.fork q4 3 (fun h => q8) fun h =>
                                      Tropic.Op.neg q4 q9))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q11) fun h => Tropic.Op.sub q4 q10 (Tropic.Op.neg q4 q9)) (Tropic.fork q4 7 (fun h => Cut.leak a b) (Tropic.fork q4 8 (fun h =>
                                      q6 / q12) fun h => q13)))) (Tropic.fork q4 14 (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q14) fun h => q15) (Tropic.fork q4 12 (fun h => q12) (Tropic.fork q4 13 (fun h => q16) fun h => q5)))
     (Tropic.fork q4 17 (Tropic.fork q4 15 (fun h => q17) (Tropic.fork q4 16 (fun h => q18) fun h => q6)) (Tropic.fork q4 18 (fun h => q19) (Tropic.fork q4 19 (fun h => q20) fun h => Tilt.M t)))) }
   have q22 := Tropic.spot_intro q4 q21 4 (Tropic.Op.neg q4 q9) 27 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q4 q21 2 q9 27 rfl rfl) _ _ (Tropic.spot_intro q4 q21 5 q11 27 rfl rfl) (Tropic.Op.negRow q4 q9)
   have q24 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 6 _ 27 rfl rfl) _ _ q22 q10 _ (@Tropic.spot_intro q4 q21 0 q10 27 rfl rfl) (@Tropic.Op.subRow q4 q10 _))
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q9 _ (@Tropic.spot_intro q4 _ 2 q9 27 rfl rfl) q7 _ (@Tropic.spot_intro q4 _ 1 q7 27 rfl rfl) q8 _ (@Tropic.spot_intro q4 _ 3 q8 27 rfl rfl)
     (@Tropic.Op.subRow q4 q8 q7))) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
   have q26 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q11)
   have q27 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q21 5 q11 27 rfl rfl) q26
   have q28 := Tropic.Lin.ofZero _ _ true q7 _ q25
   have q29 := Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.spot (Nat.pow 27 5)) q27
   have q32 := @Iff.mp _ (¬Tropic.Cmp q4 p q7 q10) (@Iff.refl _) (@error _ _ _ _ qi1 qi2 qi3 _ pos p t s P)
   let q33 := Tropic.Step.two q4
   have q39 := fun (q37 : Tropic.Good q4 false false q13) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q37)
   have q41 := @Cut.nonneg G κ C (lab P) (throwCut P a) (throwCut P b)
   have q45 := Tropic.spot_intro q4 q21 7 (Cut.leak a b) 27 rfl rfl
   have q50 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q21 9 q13 27 rfl rfl)
   have q52 := Tropic.Mag.ofUnit _ _ p _ q50
   have q67 := fun (q63 : Tropic.Good q4 false false q12) => have q64 := (Iff.mpr (Tropic.Step.inv_good q4 q12 q18 rfl false false) q63 :); have q65 := (Iff.mp (Tropic.Step.inv_good q4 q12 q18 rfl true true)
     (Tropic.Step.of_zero _ _ true q64) :); (@Iff.mp (0 < q12) (¬Tropic.Good q4 true true q12) (Tropic.Op.ltNot q4 q11 q12) (@mass_pos G κ C (room Ω pos)) q65 :)
   have q68 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q21 12 q12 27 rfl rfl) _ _ (Tropic.spot_intro q4 q21 16 q18 27 rfl rfl) rfl q67
   have q69 := Tropic.Mag.ofUnit _ _ p _ (Tropic.Mag.negUnit _ _ _ q68)
   have q72 := fun (q70 : Tropic.Good q4 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 q11 q6) (@mass_pos G κ C (Tray.lab s)) (Tropic.Step.of_zero q4 q6 true q70)
   have q75 := fun (q73 : Tropic.Good q4 false false q18) => @Iff.mp (0 < q12) (¬Tropic.Good q4 true true q12) (Tropic.Op.ltNot q4 q11 q12) (@mass_pos G κ C (room Ω pos)) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q12 q18 rfl true true)
     (@Tropic.Step.of_zero q4 q18 _ q73))
   have q76 := Tropic.Step.prod_nz q4 q6 q18 (q6 / q12) (Tropic.Op.divRow q4 q6 q12) q72 q75
   have q77 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q21 17 q6 27 rfl rfl) _ _ (Tropic.spot_intro q4 q21 16 q18 27 rfl rfl) _ _ (Tropic.spot_intro q4 q21 8 (q6 / q12) 27 rfl rfl) (Tropic.Op.divRow q4 q6 q12) q76
   have q78 := Tropic.Mag.ofUnit _ _ p _ q77
   have q79 := Tropic.Mag.ofUnit _ _ p _ (@Tropic.Mag.negUnit q4 q21 _ (@Tropic.Mag.ofMul q4 q21 q5 _ (Tropic.spot_intro q4 q21 14 q5 27 rfl rfl) q6 _ (Tropic.spot_intro q4 q21 17 q6 27 rfl rfl) q7 _
     (@Tropic.spot_intro q4 q21 1 q7 27 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q32)))
   have q85 := @Iff.mp _ (Tropic.Good q4 true true q19) (Tropic.Op.leSub q4 q15 q17) u
   have q86 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q21 18 q19 27 rfl rfl) q85
   have q98 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q4 q21 6 _ 27 rfl rfl) (@Tropic.Op.maxY q4 q9 _)
   have q103 := Tropic.spot_intro q4 q21 20 (Tilt.M t) 27 rfl rfl
   have q106 := fun (q104 : ¬Tropic.Good q4 true false (Tilt.M t)) => @Iff.mp (0 < Tilt.M t) (¬Tropic.Good q4 true true (Tilt.M t)) (Tropic.Op.ltNot q4 q11 (Tilt.M t)) (@Tilt.M_pos G t) (Tropic.Step.sign_cover _ _ q104)
   have q107 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q103 (Classical.byContradiction q106)
   have q108 := @Codec.many G κ C V _ t qi1 qi3 s.box P.δ P.codec
   have q109 := @Iff.mp _ (Tropic.Good q4 true true q20) (Tropic.Op.leSub q4 (Tilt.M t) q5) q108
   have q110 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q21 19 q20 27 rfl rfl) q109
   have q111 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 20)) q107 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) q110
   have q112 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q5 _ (@Tropic.Lin.radd q4 q21 q20 _ (@Tropic.spot_intro q4 q21 19 q20 27 rfl rfl) q5 _ (Tropic.spot_intro q4 q21 14 q5 27 rfl rfl) _ _
     (@Tropic.spot_intro q4 q21 20 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ q5))) _ q111
   have q114 := fun (q102 : ¬Tropic.Good q4 true false q5) => Tropic.Lin.finish q4 q21 true q5 false (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.spot_intro q4 q21 14 q5 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 19))))) q112 0 (@Tropic.checked q4 q21 _ 27 rfl rfl) q102
   have q117 := fun (q115 : ¬Tropic.Good q4 true false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 q11 q6) (@mass_pos G κ C (Tray.lab s)) (Tropic.Step.sign_cover _ _ q115)
   have q118 := Tropic.Step.prod_sign q4 q5 q6 q7 rfl false false (Classical.byContradiction q114) (Classical.byContradiction q117)
   have q120 := fun (q101 : Tropic.Good q4 true true q7) => Tropic.Step.cmp_z q4 p q7 q10 q32 (Tropic.Step.sign_zero _ _ q118 q101)
   have q126 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 1))))) 27 rfl rfl
   have q128 := fun (q1 : ¬Cut.Below p (throwCut P a) (throwCut P b)) => have q36 := (fun (q35 : ¬Tropic.Cmp q4 p q13 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q40 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q36) q39 :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 9 q13 27 rfl rfl) _ _ (Tropic.spot_intro q4 q21 10 q14 27 rfl rfl) (Classical.byContradiction q36) q39
     (Tropic.Mag.rootMark q4 p) :); have q95 := (fun (q30 : Tropic.Promo q4 true q7 q8) => have q34 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q30) (Tropic.Step.cmp_z _ _ _ _ q32) :); have q83 := (fun
     (q44 : Tropic.Promo q4 true q15 q17) => have q49 := (fun (q46 : Tropic.Good q4 false false (Cut.leak a b)) => have q47 := (Tropic.Step.prod_right q4 q12 (Cut.leak a b) q16 rfl q46 :); (Tropic.Step.cmp_link _ q33 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q44) (Tropic.Step.prod_nz q4 q8 q14 q15 rfl q34 q40) (Tropic.Step.prod_right q4 q5 q16 q17 rfl q47) :) :); have q55 := (fun (q53 : Tropic.Good q4 false false q16) => Tropic.Step.cmp_link _ q33 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q44) (Tropic.Step.prod_nz q4 q8 q14 q15 rfl q34 q40) (Tropic.Step.prod_right q4 q5 q16 q17 rfl q53) :); have q56 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q21 12 q12 27 rfl rfl) _ _ q45 _ _
     (Tropic.spot_intro q4 q21 13 q16 27 rfl rfl) rfl q55 :); have q57 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q44) (Tropic.Step.prod_nz q4 q8 q14 q15 rfl q34 q40) :); have q58 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q4 q21 14 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q21 13 q16 27 rfl rfl) _ _ (Tropic.spot_intro q4 q21 15 q17 27 rfl rfl) rfl q57 :); have q59 := (Tropic.Mag.ofUnit _ _ p _ q56 :);
     have q60 := (Tropic.Mag.ofUnit _ _ p _ q58 :); have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q21 p _ (@Tropic.Mag.negUnit q4 q21 _ (@Tropic.Mag.ofMul q4 q21 q8 _ (Tropic.spot_intro q4 q21 3 q8 27 rfl rfl) q14 _
     (Tropic.spot_intro q4 q21 10 q14 27 rfl rfl) q15 _ (Tropic.spot_intro q4 q21 11 q15 27 rfl rfl) rfl (Tropic.Step.prod_nz q4 q8 q14 q15 rfl q34 q40)))) _ (Tropic.Mag.plus _ _ _ _ q59 _ q60) :); have q62 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q52 _ q51) _ q61 :); have q80 := (Tropic.Mag.plus _ _ _ _ q79 _ (@Tropic.Mag.plus q4 q21 p _ (@Tropic.Mag.weak q4 q21 p q33 q7 _ (@Tropic.spot_intro q4 q21 1 q7 27 rfl rfl) q8 _
     (Tropic.spot_intro q4 q21 3 q8 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q30) (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q21 p q33 q15 _ (Tropic.spot_intro q4 q21 11 q15 27 rfl rfl) q17 _
     (Tropic.spot_intro q4 q21 15 q17 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q44) (Tropic.Step.prod_nz q4 q8 q14 q15 rfl q34 q40) (@Tropic.Mag.twoMark q4 p))) :); have q81 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q69 _ q78) _ q80 :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q4 q21 8 (q6 / q12) 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) q49 _ (Tropic.Mag.plus _ _ _ _ q62 _ q81)
     (@Tropic.checked q4 q21 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q82 :) :); have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 15 q17 27 rfl rfl) q83 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 15))) q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q15 _ (@Tropic.Lin.radd q4 q21 q19 _
     (@Tropic.spot_intro q4 q21 18 q19 27 rfl rfl) q17 _ (@Tropic.spot_intro q4 q21 15 q17 27 rfl rfl) q15 _ (Tropic.spot_intro q4 q21 11 q15 27 rfl rfl) (@Tropic.Op.subRow q4 q15 q17))) _ q87 :); have q90 := (fun
     (q43 : ¬Tropic.Good q4 true true q15) => Tropic.Lin.finish q4 q21 true q15 true (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.spot_intro q4 q21 11 q15 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 18))))) q88 0 (@Tropic.checked q4 q21 _ 27 rfl rfl) q43 :); have q93 := (fun (q31 : Tropic.Good q4 true false q8) => have q42 := (Tropic.Step.prod_sign q4 q8 q14 q15 rfl false false q31 q41 :);
     have q91 := (Tropic.Step.sign_zero _ _ q42 (Classical.byContradiction q90) :); (Tropic.Step.prod_nz q4 q8 q14 q15 rfl q34 q40 q91 :) :); (Tropic.Step.promo_sign _ _ _ _ q30 (Tropic.Step.sign_cover _ _ q93) :) :);
     have q96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q8 27 rfl rfl) q95 :); have q122 := (fun (q2 : ¬Tropic.Promo q4 true q7 q10) => have q97 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q21 0 q10 27 rfl rfl) q2 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q97 (Tropic.Pack.spot (Nat.pow 27 6)) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q96 _ q99 :); (Tropic.Lin.finish q4 q21 true q7 true (Tropic.Pack.spot (Nat.pow 27 1)) (@Tropic.spot_intro q4 _ 1 q7 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot
     (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))))) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 0))) (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q100) 0 (@Tropic.checked q4 q21 _ 27 rfl rfl) q120 :) :); have q123 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q122) :);
     have q124 := (Tropic.Step.cmp_link _ q33 _ _ q123 (Tropic.Step.cmp_z _ _ _ _ q32) :); have q125 := (Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q21 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro q4 q21 0 q10 27 rfl rfl) q123
     (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q4 p) :); have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q7 27 rfl rfl) q32 q124 _ q125 q126 :);
     (Tropic.Mag.finish _ _ q127 :)
   exact Classical.byContradiction q128)

end Projector

namespace Cut

def gap (a b : E.Cut) := a.leak b + b.leak a

theorem gap_nonneg (a b : E.Cut) : 0 ≤ a.gap b := by unfold gap; (set_option backward.isDefEq.respectTransparency false in
                                                                  have q2 := @Scale.instIsStrictOrderedRingR G
                                                                  have q3 := Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 })
                                                                    ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 0 (fun h => leak a b)
                                                                         (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 1 (fun h => leak b a) fun h => leak a b + leak b a) }) 0
                                                                    (leak a b) 7 rfl rfl
                                                                  have q4 := Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 })
                                                                    ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 0 (fun h => leak a b)
                                                                         (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 1 (fun h => leak b a) fun h => leak a b + leak b a) }) 1
                                                                    (leak b a) 7 rfl rfl
                                                                  have q5 := Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 })
                                                                    ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 0 (fun h => leak a b)
                                                                         (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 1 (fun h => leak b a) fun h => leak a b + leak b a) }) 2
                                                                    (leak a b + leak b a) 7 rfl rfl
                                                                  have q6 := Tropic.Lin.radd _ _ _ _ q3 _ _ q4 _ _ q5 (@Eq.refl (Scale.R G) (leak a b + leak b a))
                                                                  have q7 := Tropic.Lin.ofZero _ _ true (leak a b + leak b a) _ (Tropic.Lin.rzNeg _ _ _ q6)
                                                                  have q8 := Tropic.Lin.ofGood _ _ true (leak a b + leak b a) false _ _ q3 (@nonneg G κ C E a b)
                                                                  have q9 := Tropic.Lin.ofGood _ _ true (leak a b + leak b a) false _ _ q4 (@nonneg G κ C E b a)
                                                                  have q10 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0)) q8 (Tropic.Pack.spot (Nat.pow 7 1)) q9
                                                                  have q12 := fun (q1 : ¬0 ≤ leak a b + leak b a) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q7 _ q10) 0
                                                                    (@Tropic.checked _ _ _ 7 rfl rfl) q1
                                                                  exact Classical.byContradiction q12)

theorem gap_inf (a b c d : E.Cut) :
    (a ⊓ b).gap (c ⊓ d) ≤ a.gap c + b.gap d := by
  unfold gap; (set_option backward.isDefEq.respectTransparency false in
               let q2 := leak (a ⊓ b) (c ⊓ d)
               let q3 := leak (c ⊓ d) (a ⊓ b)
               let q4 := q2 + q3
               let q5 := leak a c + leak c a
               let q6 := q5 + (leak b d + leak d b)
               have q7 := @Scale.instIsStrictOrderedRingR G
               let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
               let q9 := Tropic.Op.sub q8 q4 q6
               let q10 := Tropic.Op.sub q8 q2 (leak a c + leak b d)
               let q11 := Tropic.Op.sub q8 q3 (leak c a + leak d b)
               let q12 : (Tropic.Basis q8) := { base := 31, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q2) (Tropic.fork q8 1 (fun h => q3) fun h => q4)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => leak a c)
                                                  fun h => leak c a) (Tropic.fork q8 5 (fun h => q5) fun h => leak b d))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => leak d b) fun h => leak b d + leak d b)
                 (Tropic.fork q8 9 (fun h => q6) fun h => q9)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => leak a c + leak b d) fun h => q10) (Tropic.fork q8 13 (fun h => leak c a + leak d b) fun h => q11))) }
               have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 0 q2 31 rfl rfl) _ _ (Tropic.spot_intro q8 q12 1 q3 31 rfl rfl) _ _ (Tropic.spot_intro q8 q12 2 q4 31 rfl rfl) (@Eq.refl (Scale.R G) q4)
               have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 3 (leak a c) 31 rfl rfl) _ _ (Tropic.spot_intro q8 q12 4 (leak c a) 31 rfl rfl) _ _ (Tropic.spot_intro q8 q12 5 q5 31 rfl rfl) (@Eq.refl (Scale.R G) q5)
               have q15 := Tropic.Lin.rzNeg q8 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) q14
               have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 6 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 7 _ 31 rfl rfl) _ _
                 (@Tropic.spot_intro q8 q12 8 _ 31 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 q5 _ (Tropic.spot_intro q8 q12 5 q5 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 8 _ 31 rfl rfl) q6 _
                 (@Tropic.spot_intro q8 q12 9 q6 31 rfl rfl) rfl))
               have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q15) _ q16
               have q18 := Tropic.spot_intro q8 q12 11 (leak a c + leak b d) 31 rfl rfl
               have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 3 (leak a c) 31 rfl rfl) _ _ (Tropic.spot_intro q8 q12 6 (leak b d) 31 rfl rfl) _ _ q18 rfl
               have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 q9 _ (@Tropic.spot_intro q8 q12 10 q9 31 rfl rfl) q6 _ (@Tropic.spot_intro q8 q12 9 q6 31 rfl rfl) q4 _
                 (Tropic.spot_intro q8 q12 2 q4 31 rfl rfl) (@Tropic.Op.subRow q8 q4 q6))) _ q19
               have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 12 q10 31 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q8 q12 0 q2 31 rfl rfl) (Tropic.Op.subRow q8 q2 (leak a c + leak b d))
               have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzPlus q8 q12 _ (@Tropic.Lin.radd q8 q12 _ _ (Tropic.spot_intro q8 q12 4 (leak c a) 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 7 _ 31 rfl rfl) _ _
                 (@Tropic.spot_intro q8 q12 13 _ 31 rfl rfl) rfl) _ (@Tropic.Lin.radd q8 q12 q11 _ (@Tropic.spot_intro q8 q12 14 q11 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 13 _ 31 rfl rfl) q3 _ (Tropic.spot_intro q8 q12 1 q3 31 rfl rfl)
                 (@Tropic.Op.subRow q8 q3 _)))
               have q23 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
               have q24 := @Iff.mp _ (Tropic.Good q8 true true q10) (Tropic.Op.leSub q8 q2 (leak a c + leak b d)) (@leak_inf G κ C E a b c d)
               have q25 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q12 12 q10 31 rfl rfl) q24
               have q26 := @Iff.mp _ (Tropic.Good q8 true true q11) (Tropic.Op.leSub q8 q3 (leak c a + leak d b)) (@leak_inf G κ C E c d a b)
               have q27 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q12 14 q11 31 rfl rfl) q26
               have q28 := Tropic.Lin.plus q8 q12 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q27
               have q29 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q23) _ q28
               have q34 := fun (q1 : ¬q4 ≤ q6) => have q32 := (fun (q30 : Tropic.Good q8 true true q9) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q4 q6) q30) :);
                 (Tropic.Lin.finish q8 q12 true q9 true (Tropic.Pack.spot (Nat.pow 31 10)) (@Tropic.spot_intro _ _ 10 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
                    (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot
                    (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 31 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot
                    (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) q29 0
                    (@Tropic.checked q8 q12 _ 31 rfl rfl) q32 :)
               exact Classical.byContradiction q34)

theorem gap_sup (a b c d : E.Cut) :
    (a ⊔ b).gap (c ⊔ d) ≤ a.gap c + b.gap d := by
  unfold gap; (set_option backward.isDefEq.respectTransparency false in
               let q2 := leak (a ⊔ b) (c ⊔ d)
               let q3 := leak (c ⊔ d) (a ⊔ b)
               let q4 := q2 + q3
               let q5 := leak a c + leak c a
               let q6 := q5 + (leak b d + leak d b)
               have q7 := @Scale.instIsStrictOrderedRingR G
               let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
               let q9 := Tropic.Op.sub q8 q4 q6
               let q10 := Tropic.Op.sub q8 q2 (leak a c + leak b d)
               let q11 := Tropic.Op.sub q8 q3 (leak c a + leak d b)
               let q12 : (Tropic.Basis q8) := { base := 31, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q2) (Tropic.fork q8 1 (fun h => q3) fun h => q4)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => leak a c)
                                                  fun h => leak c a) (Tropic.fork q8 5 (fun h => q5) fun h => leak b d))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => leak d b) fun h => leak b d + leak d b)
                 (Tropic.fork q8 9 (fun h => q6) fun h => q9)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => leak a c + leak b d) fun h => q10) (Tropic.fork q8 13 (fun h => leak c a + leak d b) fun h => q11))) }
               have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 0 q2 31 rfl rfl) _ _ (Tropic.spot_intro q8 q12 1 q3 31 rfl rfl) _ _ (Tropic.spot_intro q8 q12 2 q4 31 rfl rfl) (@Eq.refl (Scale.R G) q4)
               have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 3 (leak a c) 31 rfl rfl) _ _ (Tropic.spot_intro q8 q12 4 (leak c a) 31 rfl rfl) _ _ (Tropic.spot_intro q8 q12 5 q5 31 rfl rfl) (@Eq.refl (Scale.R G) q5)
               have q15 := Tropic.Lin.rzNeg q8 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) q14
               have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 6 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 7 _ 31 rfl rfl) _ _
                 (@Tropic.spot_intro q8 q12 8 _ 31 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 q5 _ (Tropic.spot_intro q8 q12 5 q5 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 8 _ 31 rfl rfl) q6 _
                 (@Tropic.spot_intro q8 q12 9 q6 31 rfl rfl) rfl))
               have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q15) _ q16
               have q18 := Tropic.spot_intro q8 q12 11 (leak a c + leak b d) 31 rfl rfl
               have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 3 (leak a c) 31 rfl rfl) _ _ (Tropic.spot_intro q8 q12 6 (leak b d) 31 rfl rfl) _ _ q18 rfl
               have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 q9 _ (@Tropic.spot_intro q8 q12 10 q9 31 rfl rfl) q6 _ (@Tropic.spot_intro q8 q12 9 q6 31 rfl rfl) q4 _
                 (Tropic.spot_intro q8 q12 2 q4 31 rfl rfl) (@Tropic.Op.subRow q8 q4 q6))) _ q19
               have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 12 q10 31 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q8 q12 0 q2 31 rfl rfl) (Tropic.Op.subRow q8 q2 (leak a c + leak b d))
               have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzPlus q8 q12 _ (@Tropic.Lin.radd q8 q12 _ _ (Tropic.spot_intro q8 q12 4 (leak c a) 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 7 _ 31 rfl rfl) _ _
                 (@Tropic.spot_intro q8 q12 13 _ 31 rfl rfl) rfl) _ (@Tropic.Lin.radd q8 q12 q11 _ (@Tropic.spot_intro q8 q12 14 q11 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 13 _ 31 rfl rfl) q3 _ (Tropic.spot_intro q8 q12 1 q3 31 rfl rfl)
                 (@Tropic.Op.subRow q8 q3 _)))
               have q23 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
               have q24 := @Iff.mp _ (Tropic.Good q8 true true q10) (Tropic.Op.leSub q8 q2 (leak a c + leak b d)) (@leak_sup G κ C E a b c d)
               have q25 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q12 12 q10 31 rfl rfl) q24
               have q26 := @Iff.mp _ (Tropic.Good q8 true true q11) (Tropic.Op.leSub q8 q3 (leak c a + leak d b)) (@leak_sup G κ C E c d a b)
               have q27 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q12 14 q11 31 rfl rfl) q26
               have q28 := Tropic.Lin.plus q8 q12 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q27
               have q29 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q23) _ q28
               have q34 := fun (q1 : ¬q4 ≤ q6) => have q32 := (fun (q30 : Tropic.Good q8 true true q9) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q4 q6) q30) :);
                 (Tropic.Lin.finish q8 q12 true q9 true (Tropic.Pack.spot (Nat.pow 31 10)) (@Tropic.spot_intro _ _ 10 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
                    (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot
                    (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 31 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot
                    (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) q29 0
                    (@Tropic.checked q8 q12 _ 31 rfl rfl) q32 :)
               exact Classical.byContradiction q34)

theorem gap_wall {a b : E.Cut} : a.gap b ≺ₐ[p] 1 ↔ wall p a = wall p b := by
  rw [wall_eq]; unfold gap; constructor <;> intro <;> (first
                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1
                                                          have q3 := @Scale.instIsStrictOrderedRingR G
                                                          let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                                          let q5 := leak b a
                                                          let q6 := leak a b
                                                          let q7 := q6 + q5
                                                          let q8 := Tropic.Step.one q4
                                                          let q9 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q8) (Tropic.fork q4 2 (fun h => q5) fun h => q6) }
                                                          have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 3 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q9 0 q7 7 rfl rfl) (@Eq.refl
                                                            (Scale.R G) q7)
                                                          have q11 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                                          have q12 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q4 q9 3 q6 7 rfl rfl) (@nonneg G κ C E a b)
                                                          have q19 := Tropic.Lin.ofGood _ _ true q6 false _ _ (Tropic.spot_intro q4 q9 2 q5 7 rfl rfl) (@nonneg G κ C E b a)
                                                          have q24 := @Iff.mp _ (¬Tropic.Cmp q4 p q8 q7) (@Iff.refl _) qi1
                                                          let q32 := Tropic.Step.two q4
                                                          have q34 := fun (q17 : Tropic.Cmp q4 p q8 q6) => have q27 := (fun (q23 : Tropic.Good q4 true true q6) => have q25 := (Tropic.Step.sign_zero q4 q6 (@nonneg G κ C E a b) q23 :);
                                                            (Tropic.Step.cmp_link _ _ _ _ q17 (Tropic.Step.cmp_z _ _ _ _ q24) q25 :) :); have q29 := (fun (q18 : ¬Tropic.Promo q4 true q6 q7) => have q20 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                            (Tropic.spot_intro q4 q9 0 q7 7 rfl rfl) q18 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q19 (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 7 0))) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q9 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q10)) _ q21 :); (Tropic.Lin.finish q4 q9 true q6 true
                                                            (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q4 q9 3 q6 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                                                            (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 7 0))))) q22 0 (@Tropic.checked q4 q9 _ 7 rfl rfl) q27 :) :); have q30 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29) :);
                                                            have q31 := (Tropic.Step.cmp_link _ _ _ _ q17 (Tropic.Step.cmp_z _ _ _ _ q24) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q9 0 q7 7 rfl rfl) _ _
                                                            (Tropic.spot_intro q4 q9 1 q8 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qi1) (Tropic.Step.cmp_link _ q32 _ _ q30 q31) _ (@Tropic.Mag.plus q4 q9 p _ (@Tropic.Mag.weak q4 q9 p p q8 _
                                                            (Tropic.spot_intro q4 q9 1 q8 7 rfl rfl) q6 _ (Tropic.spot_intro q4 q9 3 q6 7 rfl rfl) q17 (Tropic.Step.cmp_z _ _ _ _ q24) (@Tropic.Mag.rootMark q4 p)) _
                                                            (@Tropic.Mag.weak q4 q9 p q32 q6 _ (Tropic.spot_intro q4 q9 3 q6 7 rfl rfl) q7 _ (Tropic.spot_intro q4 q9 0 q7 7 rfl rfl) q30 q31 (@Tropic.Mag.twoMark q4 p)))
                                                            (@Tropic.checked q4 q9 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q33 :)
                                                          have q35 := @Iff.mpr _ (¬Tropic.Cmp q4 p q8 q6) (Iff.refl (¬Grow p 1 q6)) q34
                                                          have q47 := Tropic.checked q4 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                                          have q49 := fun (q1 : ¬(Below p a b ∧ Below p b a)) => have q37 := (fun (q16 : ¬Tropic.Cmp q4 p q8 q5) => have q36 := (@And.intro (Below p a b) (Below p b a) q35 (@Iff.mpr _ _
                                                            (@Iff.refl _) q16) :); (q1 q36 :) :); have q40 := (fun (q15 : Tropic.Good q4 true true q5) => have q38 := (Tropic.Step.sign_zero q4 q5 (@nonneg G κ C E b a) q15 :);
                                                            (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q24) q38 :) :); have q42 := (fun (q2 : ¬Tropic.Promo q4 true q5 q7) =>
                                                            have q13 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q9 0 q7 7 rfl rfl) q2 :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) q12
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q13 :); (Tropic.Lin.finish q4 q9 true q5 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl)
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 7 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q14) 0
                                                            (@Tropic.checked q4 q9 _ 7 rfl rfl) q40 :) :); have q43 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42) :); have q44 := (Tropic.Step.cmp_link _ _ _ _
                                                            (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q24) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q9 1 q8 7 rfl rfl) _ _
                                                            (Tropic.spot_intro q4 q9 2 q5 7 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q4 p) :); have q46 := (Tropic.Mag.weak _ _ _ q32 _ _
                                                            (Tropic.spot_intro q4 q9 2 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q9 0 q7 7 rfl rfl) q43 q44 (Tropic.Mag.twoMark q4 p) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q4 q9 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q8 7 rfl rfl) q24 (Tropic.Step.cmp_link _ q32 _ _ q43 q44) _ (Tropic.Mag.plus _ _ _ _ q45 _ q46) q47 :);
                                                            (Tropic.Mag.finish _ _ q48 :)
                                                          exact Classical.byContradiction q49)
                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1
                                                          let q2 := leak a b + leak b a
                                                          have q4 := @Scale.instIsStrictOrderedRingR G
                                                          let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                                          let q6 := Tropic.Step.two q5
                                                          have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => leak b a) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h =>
                                                            leak a b) }) 3 (leak a b) 7 rfl rfl
                                                          have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => leak b a) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h =>
                                                            leak a b) }) 0 (leak b a) 7 rfl rfl
                                                          have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => leak b a) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h =>
                                                            leak a b) }) 2 q2 7 rfl rfl
                                                          have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (@Eq.refl (Scale.R G) q2)
                                                          have q11 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                                          have q15 := @Iff.mp _ (¬Tropic.Cmp q5 p (Tropic.Step.one q5) (leak a b)) (Iff.refl (¬Grow p 1 (leak a b))) (And.left qi1)
                                                          have q24 := fun (q1 : ¬Much p q2 1) => have q14 := (fun (q13 : ¬Tropic.Cmp q5 p (Tropic.Step.one q5) q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :);
                                                            have q16 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q15) :); have q18 := (fun (q12 : Tropic.Cmp q5 q6 q2 (leak a b)) =>
                                                            have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ qi1)) (Tropic.Step.cmp_link _ _ _ _ q12 q16) _
                                                            (@Tropic.Mag.plus q5 _ p _ (@Tropic.Mag.weak q5 _ p p _ _ (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) q2 _ q9 (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                            (@Tropic.Mag.rootMark q5 p)) _ (@Tropic.Mag.weak q5 _ p q6 q2 _ q9 _ _ q7 q12 q16 (@Tropic.Mag.twoMark q5 p))) (@Tropic.checked q5 _ _ 7 rfl rfl) :);
                                                            (Tropic.Mag.finish _ _ q17 :) :); have q21 := (fun (q3 : ¬Tropic.Cmp q5 q6 q2 (leak b a)) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
                                                            (Tropic.Lin.ofSmall _ _ false _ false _ _ q7 q18) (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q3) :); (Tropic.Lin.finish _ _ _ _ false _
                                                            (@Tropic.spot_intro q5 _ 2 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q11 _ q19) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q16 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
                                                            (Classical.byContradiction q21) q16 :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _
                                                            (@Iff.refl _) (@And.right _ _ qi1)) q22 _ (@Tropic.Mag.plus q5 _ p _ (@Tropic.Mag.weak q5 _ p p _ _ (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) q2 _ q9 (Classical.byContradiction q14)
                                                            (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.rootMark q5 p)) _ (@Tropic.Mag.weak q5 _ p q6 q2 _ q9 _ _ q8 (Classical.byContradiction q21) q16 (@Tropic.Mag.twoMark q5 p)))
                                                            (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q23 :)
                                                          exact Classical.byContradiction q24))

end Cut

theorem wall_pull {a b : (room Ω pos).Cut} (e : wall p a = wall p b) (g : HPerm Ω) :
    wall p (a.pull g) = wall p (b.pull g) := by
  rw [← Cut.gap_wall, Cut.gap,Cut.pull_leak,Cut.pull_leak]; exact Cut.gap_wall.mpr e

/-- Literal matching after returning to raw cuts on the two inputs.
The normalization matters: raw leak can be small just from small layer mass. -/
def Tray.Follows (s : Tray (room Ω pos)) (p : G.R) (g : HPerm Ω) (X Y : s.lab.Ray) :=
  ∀ i : ℤˢ, ((s.up (X.cut i)).pull g).gap (s.up (Y.cut i)) ≺ₐ[p] s.share

theorem Projector.follow [Testable (t.Hand Ω)] (P : Projector p s t)
    {X Y} {g} {U W : P.lab.Ray} (x : P.glass.cable.Wire X U) (y : P.glass.cable.Wire Y W)
    (h : s.Follows p g X Y) :
    U.pull (every _ g) ≈ᵣ[p] W := by
  apply Ray.near_of_high (x.dst.pull _) y.dst; intro i
  have a : wall p (P.throwCut (s.up (X.cut i))) = wall p (U.cut i) := x.cut _
  have b : wall p (P.throwCut (s.up (Y.cut i))) = wall p (W.cut i) := y.cut _
  rw [Ray.high,Ray.high,Ray.cut_pull,← wall_pull a,← b,← P.throw_pull]
  have e := h i; unfold Cut.gap at e
  apply le_antisymm <;> apply P.throw_mono <;> (first
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 qi2 qi3 _
                                                   let q2 := Cut.pull g (Tray.up s (Ray.cut X (hintCast i)))
                                                   let q3 := Tray.up s (Ray.cut Y (hintCast i))
                                                   let q4 := Cut.leak q2 q3
                                                   let q5 := Tray.share s
                                                   have q7 := @Scale.instIsStrictOrderedRingR G
                                                   let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
                                                   let q9 := Cut.leak q3 q2
                                                   let q10 := q4 + q9
                                                   let q11 : (Tropic.Basis q8) := { base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q5) (Tropic.fork q8 2 (fun h => q4) fun h => q9) }
                                                   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q11 2 q4 7 rfl rfl) _ _ (Tropic.spot_intro q8 q11 3 q9 7 rfl rfl) _ _ (Tropic.spot_intro q8 q11 0 q10 7 rfl rfl) (@Eq.refl
                                                     (Scale.R G) q10)
                                                   have q13 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                   have q14 := Tropic.Lin.ofGood _ _ true q4 false _ _ (Tropic.spot_intro q8 q11 3 q9 7 rfl rfl) (@Cut.nonneg G κ C (room Ω pos) q3 q2)
                                                   have q22 := fun (q20 : Tropic.Good q8 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q8 true true q5) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q5) (@Tray.share_pos G κ C (room Ω pos) s)
                                                     (Tropic.Step.of_zero q8 q5 true q20)
                                                   have q31 := @Iff.mp _ (¬Tropic.Cmp q8 p q5 q10) (@Iff.refl _) e
                                                   have q34 := Tropic.checked q8 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                                   have q36 := fun (q1 : ¬Much p q4 q5) => have q19 := (fun (q18 : ¬Tropic.Cmp q8 p q5 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q25 := (fun (q17 : Tropic.Good q8 true true q4) =>
                                                     have q23 := (Tropic.Step.sign_zero q8 q4 (@Cut.nonneg G κ C (room Ω pos) q2 q3) q17 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 q23 :) :); have q27 := (fun
                                                     (q6 : ¬Tropic.Promo q8 true q4 q10) => have q15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q11 0 q10 7 rfl rfl) q6 :); have q16 := (Tropic.Lin.plus _ _ _ _
                                                     (Tropic.Pack.spot (Nat.pow 7 3)) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q15 :); (Tropic.Lin.finish q8 q11 true q4 true (Tropic.Pack.spot (Nat.pow 7 2))
                                                     (@Tropic.spot_intro q8 _ 2 q4 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 3)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))))
                                                     (Tropic.Lin.plus _ _ _ _ _ q13 _ q16) 0 (@Tropic.checked q8 q11 _ 7 rfl rfl) q25 :) :); have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :);
                                                     have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 :); have q30 := (Tropic.Step.cmp_link _ (Tropic.Step.two q8) _ _ q28 q29 :);
                                                     have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q11 1 q5 7 rfl rfl) _ _ (Tropic.spot_intro q8 q11 2 q4 7 rfl rfl) (Classical.byContradiction q19) q22
                                                     (Tropic.Mag.rootMark q8 p) :); have q33 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q8) _ _ (Tropic.spot_intro q8 q11 2 q4 7 rfl rfl) _ _ (Tropic.spot_intro q8 q11 0 q10 7 rfl rfl) q28 q29
                                                     (Tropic.Mag.twoMark q8 p) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q11 0 q10 7 rfl rfl) _ _ (Tropic.spot_intro q8 q11 1 q5 7 rfl rfl) q31 q30 _
                                                     (Tropic.Mag.plus _ _ _ _ q32 _ q33) q34 :); (Tropic.Mag.finish _ _ q35 :)
                                                   exact Classical.byContradiction q36)
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 qi2 qi3 _
                                                   let q2 := Tray.up s (Ray.cut Y (hintCast i))
                                                   let q3 := Cut.pull g (Tray.up s (Ray.cut X (hintCast i)))
                                                   let q4 := Cut.leak q2 q3
                                                   let q5 := Tray.share s
                                                   have q7 := @Scale.instIsStrictOrderedRingR G
                                                   let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
                                                   let q9 := Cut.leak q3 q2
                                                   let q10 := q9 + q4
                                                   let q11 : (Tropic.Basis q8) := { base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q5) (Tropic.fork q8 2 (fun h => q4) fun h => q9) }
                                                   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q11 3 q9 7 rfl rfl) _ _ (Tropic.spot_intro q8 q11 2 q4 7 rfl rfl) _ _ (Tropic.spot_intro q8 q11 0 q10 7 rfl rfl) (@Eq.refl
                                                     (Scale.R G) q10)
                                                   have q13 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                   have q14 := Tropic.Lin.ofGood _ _ true q4 false _ _ (Tropic.spot_intro q8 q11 3 q9 7 rfl rfl) (@Cut.nonneg G κ C (room Ω pos) q3 q2)
                                                   have q22 := fun (q20 : Tropic.Good q8 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q8 true true q5) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q5) (@Tray.share_pos G κ C (room Ω pos) s)
                                                     (Tropic.Step.of_zero q8 q5 true q20)
                                                   have q31 := @Iff.mp _ (¬Tropic.Cmp q8 p q5 q10) (@Iff.refl _) e
                                                   have q34 := Tropic.checked q8 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                                   have q36 := fun (q1 : ¬Much p q4 q5) => have q19 := (fun (q18 : ¬Tropic.Cmp q8 p q5 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q25 := (fun (q17 : Tropic.Good q8 true true q4) =>
                                                     have q23 := (Tropic.Step.sign_zero q8 q4 (@Cut.nonneg G κ C (room Ω pos) q2 q3) q17 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 q23 :) :); have q27 := (fun
                                                     (q6 : ¬Tropic.Promo q8 true q4 q10) => have q15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q11 0 q10 7 rfl rfl) q6 :); have q16 := (Tropic.Lin.plus _ _ _ _
                                                     (Tropic.Pack.spot (Nat.pow 7 3)) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q15 :); (Tropic.Lin.finish q8 q11 true q4 true (Tropic.Pack.spot (Nat.pow 7 2))
                                                     (@Tropic.spot_intro q8 _ 2 q4 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))))
                                                     (Tropic.Lin.plus _ _ _ _ _ q13 _ q16) 0 (@Tropic.checked q8 q11 _ 7 rfl rfl) q25 :) :); have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :);
                                                     have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 :); have q30 := (Tropic.Step.cmp_link _ (Tropic.Step.two q8) _ _ q28 q29 :);
                                                     have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q11 1 q5 7 rfl rfl) _ _ (Tropic.spot_intro q8 q11 2 q4 7 rfl rfl) (Classical.byContradiction q19) q22
                                                     (Tropic.Mag.rootMark q8 p) :); have q33 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q8) _ _ (Tropic.spot_intro q8 q11 2 q4 7 rfl rfl) _ _ (Tropic.spot_intro q8 q11 0 q10 7 rfl rfl) q28 q29
                                                     (Tropic.Mag.twoMark q8 p) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q11 0 q10 7 rfl rfl) _ _ (Tropic.spot_intro q8 q11 1 q5 7 rfl rfl) q31 q30 _
                                                     (Tropic.Mag.plus _ _ _ _ q32 _ q33) q34 :); (Tropic.Mag.finish _ _ q35 :)
                                                   exact Classical.byContradiction q36))

theorem Tray.Wide.follows {X Y : (room Ω pos).Ray} {g}
    (wide : s.Wide p) (lo : wall p (s.lo.pull g) = wall p s.lo)
    (hi : wall p (s.hi.pull g) = wall p s.hi)
    (x : X.Whole p) (y : Y.Whole p) (e : X.pull g ≈ᵣ[p] Y) :
    s.Follows p g (s.see X) (s.see Y) := by
  intro i
  rw [see_cut,see_cut,up_down,up_down]
  have eq : wall p ((X.cut i ⊓ s.hi ⊔ s.lo).pull g) =
      wall p (Y.cut i ⊓ s.hi ⊔ s.lo) :=
    congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊓ ·) (e.high (x.pull g).integral y.integral i) hi) lo
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := Cut.gap (Cut.pull g (Ray.cut X (hintCast i) ⊓ Tray.hi s ⊔ Tray.lo s)) (Ray.cut Y (hintCast i) ⊓ Tray.hi s ⊔ Tray.lo s)
   let q3 := share s
   have q5 := @Scale.instIsStrictOrderedRingR G
   let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
   have q9 := Tropic.Step.inv_good q6 q3 (q3⁻¹) rfl false false
   have q13 := fun (q8 : Tropic.Good q6 false false q3) => have q10 := (Tropic.Step.of_zero q6 (q3⁻¹) true (Iff.mpr q9 q8) :); have q11 := (Iff.mp (Tropic.Step.inv_good q6 q3 (q3⁻¹) rfl true true) q10 :);
     (@Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@share_pos G κ C (room Ω pos) s) q11 :)
   have q15 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q3) fun h => q3⁻¹) }) 1 (Tropic.Step.one q6) 11 rfl rfl
   have q16 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q15)
   have q17 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ p _ q16) 2
   have q21 := fun (q19 : Tropic.Good q6 false false q3⁻¹) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@share_pos G κ C (room Ω pos) s) (@Iff.mp _ _ (Tropic.Step.inv_good q6 q3
     (q3⁻¹) rfl true true) (@Tropic.Step.of_zero q6 _ _ q19))
   have q22 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 _ 11 rfl rfl) _ _ q15 wide q21 (Tropic.Mag.rootMark q6 p)
   have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ p _ (@Tropic.Mag.ofInv q6 _ q3 _ (@Tropic.spot_intro q6 _ 2 q3 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 11 rfl rfl) rfl q13)) _ q22
   have q24 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q3) fun h => q3⁻¹) }) 0 q2 11 rfl rfl
   have q25 := @Iff.mp _ (¬Tropic.Cmp q6 p (Tropic.Step.one q6) q2) (@Iff.refl _) (@Iff.mpr _ _ (@Cut.gap_wall G κ C _ p _ _) eq)
   have q26 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q3) fun h => q3⁻¹) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
   have q28 := fun (q1 : ¬Much p q2 q3) => have q7 := (fun (q4 : ¬Tropic.Cmp q6 p q3 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q4) :); have q14 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7) q13 :);
     have q18 := (Tropic.Mag.plus _ _ _ _ q17 _ (@Tropic.Mag.weak q6 _ p p q3 _ (@Tropic.spot_intro q6 _ 2 q3 11 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 0 q2 11 rfl rfl) (Classical.byContradiction q7) q13 (@Tropic.Mag.rootMark q6 p)) :);
     have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q15 q25 q14 _ (Tropic.Mag.plus _ _ _ _ q18 _ q23) q26 :); (Tropic.Mag.finish _ _ q27 :)
   exact Classical.byContradiction q28)

end OAI.NumberTheory.RankCircuits.XTR.Lab
