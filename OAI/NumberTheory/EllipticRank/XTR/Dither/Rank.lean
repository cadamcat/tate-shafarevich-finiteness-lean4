-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Dither.Corner

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {t : Tilt G}

section
variable {I J : NSA.Obj.{0}}
-- See also the seed's OAI.NumberTheory.RankCircuits/MW/Average.
scoped instance [h : Nonempty J] : Nonempty (I ⟶ᵢ J) := by (suffices q0 : ∀ {J : Type} [h : Nonempty J] {I : Type}, Nonempty (I → J) from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q16 := (fun (q4 : Reidx q1)
                                                                 (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i))) => have q14 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q4.stage I q6) =>
                                                                 have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q6 (@Transfer.Prog.models_empty q4.stage) q7 :);
                                                                 have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q4.run i)) q8 (Rep.reidx q3 q4) :);
                                                                 have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q12 := (fun (q11 : ShelfModel.Sample) => @q0 _ (q5 q11) (q6 q11) :);
                                                                 have q13 := (Transfer.finish _ _ (Transfer.tr_nonempty (Arr I J) _ q10) q12 :); (Transfer.doneBase q4.stage _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                 (@Transfer.tr_std q4.stage (Type 1) Type) q14 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_nonempty _ _ q3) q16 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q18 :)
                                                               exact Transfer.doneClose _ _ q20); clear I J instNonemptyElArr h; intro J h I); infer_instance
scoped instance [h : Nonempty I] [g : Nonempty J] : Nonempty (I ×ᵢ J) := by
  (suffices q0 : ∀ {I : Type} [h : Nonempty I] {J : Type} [g : Nonempty J], Nonempty (I × J) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q20 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i))) => have q18 := (fun
        (q6 : ShelfModel.Sample → Type) (q7 : Rep q4.stage J q6) => have q16 := (fun (q8 : Reidx q4.stage) (q9 : ∀ (i : ShelfModel.Sample), Nonempty (q6 (q8.run i))) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _
        (fun i => q6 (q8.run i)) q10 (Rep.reidx q7 q8) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => @q0 _ (q5 (q8.run q13)) _ (q9 q13) :);
        have q15 := (Transfer.finish _ _ (Transfer.tr_nonempty (ProdObj I J) _ q12) q14 :); (Transfer.doneBase q8.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ g _ (Transfer.tr_nonempty _ _ q7) q16 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage (Type 1) Type) q18 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_nonempty _ _ q3) q20 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
      exact Transfer.doneClose _ _ q24); clear I J instNonemptyElProdObj h g; intro I h J g); infer_instance

def fresh (x : I ⟶ᵢ J) (i : I) (y : J) : I ⟶ᵢ J :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (delta% (delta% ρ.1).2)) × (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2))) (fun ρ =>
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ j => if j = (delta% (delta% (delta% ρ.1).1).2) then (delta% (delta% ρ.1).2) else (delta% ρ.2) j) (Transfer.Prog.push
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (delta% (delta% ρ.1).2)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2)) (Arr I J) (Transfer.Prog.push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2)) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2)) I (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) i) y) x) (Arr I J) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) =>
         have q27 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q4.stage J q7) => have q26 := (fun (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → q7 (q9.run i)) (q11 : Rep q9.stage y q10) =>
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q4) q9) :);
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q9.run i)) q12 (Rep.reidx q8 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :);
         have q25 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → q2 (q4.run (q9.run (q15.run i))) → q7 (q9.run (q15.run i))) (q17 : Rep q15.stage x q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q9.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ J _ (fun i => q7 (q9.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q8 q9) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q5 (q9.run (q15.run i))) q19 (Rep.reidx
         (Rep.reidx q6 q9) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ y _ (fun i => q10 (q15.run i)) q20 (Rep.reidx q11 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2)
         (Arr I J) _ x _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q24 := (@Transfer.Prog.fits q15.stage
         ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ j => if j = ρ.1.1.2 then ρ.1.2 else ρ.2 j) (Transfer.Prog.push
         ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr I J) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) J (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty I) J) i) y) x) (Arr I J) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q9.run (q15.run i)))⟩, q7 (q9.run (q15.run i))⟩, q5 (q9.run (q15.run i))⟩, q10 (q15.run i)⟩, q16 i⟩) q22 q23 :);
         (Transfer.doneBase q15.stage _ q24 :) :); (Transfer.discharge _ _ (Arr I J) _ _ q14 q25 :) :); (Transfer.discharge _ _ _ _ _ q8 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage (Type 1) Type) q27 :) :);
         (Transfer.discharge _ _ _ _ _ q3 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
       exact Transfer.doneClose _ _ q32))

theorem fresh_hit (x : I ⟶ᵢ J) (i : I) (y : J) : fresh x i y i = y := by (suffices q0 : ∀ {J I : Type} (i : I) (y : J) (x : I → J), (fun j => if j = i then y else x j) i = y from (by
                                                                             set_option backward.isDefEq.respectTransparency false in
                                                                             let q4 := GermKit.U.standard Type
                                                                             let q19 := Arr I J
                                                                             let q44 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J
                                                                             have q53 := fun (q20 : ShelfModel.Stage) => have q51 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q20 I q21) => have q50 := (fun (q23 : Reidx q20)
                                                                               (q24 : (i : ShelfModel.Sample) → q21 (q23.run i)) (q25 : Rep q23.stage i q24) => have q48 := (fun (q26 : ShelfModel.Sample → Type) (q27 : Rep q23.stage J q26) =>
                                                                               have q47 := (fun (q28 : Reidx q23.stage) (q29 : (i : ShelfModel.Sample) → q26 (q28.run i)) (q30 : Rep q28.stage y q29) =>
                                                                               have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q21 (q23.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx
                                                                               (Rep.reidx q22 q23) q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q26 (q28.run i)) q31 (Rep.reidx q27 q28) :);
                                                                               have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q46 := (fun (q34 : Reidx q28.stage) (q35 : (i : ShelfModel.Sample) → q21
                                                                               (q23.run (q28.run (q34.run i))) → q26 (q28.run (q34.run i))) (q36 : Rep q34.stage x q35) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q23) q28) q34 :);
                                                                               have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q21 (q23.run (q28.run (q34.run i)))) (@Transfer.Prog.models_empty q34.stage) q37 :);
                                                                               have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q26 (q28.run (q34.run i))) q38 (Rep.reidx (Rep.reidx q27 q28) q34) :);
                                                                               have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q24 (q28.run (q34.run i))) q39 (Rep.reidx (Rep.reidx q25 q28) q34) :);
                                                                               have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ y _ (fun i => q29 (q34.run i)) q40 (Rep.reidx q30 q34) :); have q42 := (Transfer.Prog.models_push _
                                                                               (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q19 _ x _ q35 q41 q36 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :);
                                                                               have q45 := (@Transfer.Prog.fits q34.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ =>
                                                                               ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ j => if j = ρ.1.1.2 then ρ.1.2 else ρ.2 j) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2)
                                                                               (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q19 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) J (Transfer.Prog.push
                                                                               ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I q44 i) y) x) q19 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q21 (q23.run (q28.run (q34.run i)))⟩, q26 (q28.run
                                                                               (q34.run i))⟩, q24 (q28.run (q34.run i))⟩, q29 (q34.run i)⟩, q35 i⟩) q42 q43 :); (Transfer.doneBase q34.stage _ q45 :) :);
                                                                               (Transfer.discharge _ _ q19 _ _ q33 q46 :) :); (Transfer.discharge _ _ _ _ _ q27 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage
                                                                               (Type 1) Type) q48 :) :); (Transfer.discharge _ _ _ _ _ q22 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) Type) q51 :)
                                                                             have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q72 := (fun (q5 : ShelfModel.Sample → Type)
                                                                               (q6 : Rep q1 I q5) => have q71 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q5 (q7.run i)) (q9 : Rep q7.stage i q8) => have q69 := (fun
                                                                               (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i))) (q12 : Rep q10.stage y q11) => have q13 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Type) q4 _ I _ (fun i => q5 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q6 q7) q10) :);
                                                                               have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q7.run (q10.run i))) q13 (Rep.reidx (Rep.reidx q3 q7) q10) :);
                                                                               have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q68 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → q5 (q7.run
                                                                               (q10.run (q16.run i))) → q2 (q7.run (q10.run (q16.run i)))) (q18 : Rep q16.stage x q17) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
                                                                               (fun i => q5 (q7.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q10) q16) :);
                                                                               have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q7.run (q10.run (q16.run i)))) q54 (Rep.reidx (Rep.reidx
                                                                               (Rep.reidx q3 q7) q10) q16) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q8 (q10.run (q16.run i))) q55 (Rep.reidx
                                                                               (Rep.reidx q9 q10) q16) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ y _ (fun i => q11 (q16.run i)) q56 (Rep.reidx q12 q16) :);
                                                                               have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q19 _ x _ q17 q57 q18 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                               (Transfer.doneClose _ _ q53) _ q58 :); have q60 := (@Transfer.Prog.models_push q16.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q19 q44
                                                                               (fresh x i y) (fun i => ⟨⟨PUnit.unit, q5 (q7.run (q10.run (q16.run i)))⟩, q2 (q7.run (q10.run (q16.run i)))⟩) (fun i j => if j = q8 (q10.run
                                                                               (q16.run i)) then q11 (q16.run i) else q17 i j) q55 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q8 (q10.run
                                                                               (q16.run i))) q60 (Rep.reidx (Rep.reidx q9 q10) q16) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J (fresh x i y) i) _ q61 :);
                                                                               have q63 := (Transfer.tr_eq _ _ (ieval (fresh x i y) i) _ _ _ q62 (Rep.reidx q12 q16) :); have q66 := (fun (q64 : ShelfModel.Sample) => @q0 (q2 (q7.run (q10.run
                                                                               (q16.run q64)))) (q5 (q7.run (q10.run (q16.run q64)))) (q8 (q10.run (q16.run q64))) (q11 (q16.run q64)) (q17 q64) :); (Transfer.doneBase q16.stage _
                                                                               (Transfer.finish _ _ q63 q66) :) :); (Transfer.discharge _ _ q19 _ _ q15 q68 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q69 :) :);
                                                                               (Transfer.discharge _ _ _ _ _ q6 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q72 :) :);
                                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q74 :)
                                                                             exact Transfer.doneClose _ _ q76); clear I J fresh_hit x i y; intro J I i y x); simp

variable [HFinite I] [HFinite J] [Testable J] [Nonempty J] [Testable (I ⟶ᵢ J)]

theorem ravg_fresh (i : I) (f : (I ⟶ᵢ J) → G.R) (l : Legal f) :
    ravg f = ravg fun x => ravg fun y => f (fresh x i y) := by
  let swap (z : (I ⟶ᵢ J) ×ᵢ J) := ipair (fresh (ifst z) i (isnd z)) ((ifst z) i)
  have e : Function.Involutive swap := by
    intro z
    unfold swap
    (suffices q0 : ∀ {I J : Type} (i : I) (z : (I → J) × J), (fun j => if j = i then (fun j => if j = i then z.2 else z.1 j, z.1 i).2 else (fun j => if j = i then z.2 else z.1 j, z.1 i).1 j, (fun j =>
       if j = i then z.2 else z.1 j, z.1 i).1 i) = z from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q13 := Arr I J
        let q20 := fresh (ifst z) i (isnd z)
        let q21 := ipair q20 (ieval (ifst z) i)
        let q22 := ifst q21
        let q23 := isnd q21
        let q24 := fresh q22 i q23
        let q25 := ieval q22 i
        have q63 := fun (q31 : ShelfModel.Stage) => have q61 := (fun (q32 : ShelfModel.Sample → Type) (q33 : Rep q31 I q32) => have q60 := (fun (q34 : Reidx q31) (q35 : (i : ShelfModel.Sample) → q32 (q34.run i))
          (q36 : Rep q34.stage i q35) => have q58 := (fun (q37 : ShelfModel.Sample → Type) (q38 : Rep q34.stage J q37) => have q57 := (fun (q39 : Reidx q34.stage) (q40 : (i : ShelfModel.Sample) → q37 (q39.run i))
          (q41 : Rep q39.stage q23 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q32 (q34.run (q39.run i))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q33 q34) q39) :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q37 (q39.run i)) q42 (Rep.reidx q38 q39) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q56 := (fun
          (q45 : Reidx q39.stage) (q46 : (i : ShelfModel.Sample) → q32 (q34.run (q39.run (q45.run i))) → q37 (q39.run (q45.run i))) (q47 : Rep q45.stage q22 q46) => have q48 := (Rep.reidx (Rep.reidx (Rep.reidx q33 q34) q39) q45 :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q32 (q34.run (q39.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _
          (fun i => q37 (q39.run (q45.run i))) q49 (Rep.reidx (Rep.reidx q38 q39) q45) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q35 (q39.run (q45.run i))) q50 (Rep.reidx (Rep.reidx q36 q39) q45) :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q23 _ (fun i => q40 (q45.run i)) q51 (Rep.reidx q41 q45) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q13 _ q22 _ q46 q52 q47 :);
          have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q55 := (@Transfer.Prog.fits q45.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ =>
          ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ j => if j = ρ.1.1.2 then ρ.1.2 else ρ.2 j) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q13 (Transfer.Prog.push
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J) i) q23) q22) q13 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q32 (q34.run (q39.run (q45.run i)))⟩, q37 (q39.run (q45.run i))⟩, q35 (q39.run (q45.run i))⟩, q40
          (q45.run i)⟩, q46 i⟩) q53 q54 :); (Transfer.doneBase q45.stage _ q55 :) :); (Transfer.discharge _ _ q13 _ _ q44 q56 :) :); (Transfer.discharge _ _ _ _ _ q38 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34.stage
          (Type 1) Type) q58 :) :); (Transfer.discharge _ _ _ _ _ q33 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 1) Type) q61 :)
        have q96 := fun (q64 : ShelfModel.Stage) => have q94 := (fun (q65 : ShelfModel.Sample → Type) (q66 : Rep q64 I q65) => have q93 := (fun (q67 : Reidx q64) (q68 : (i : ShelfModel.Sample) → q65 (q67.run i))
          (q69 : Rep q67.stage i q68) => have q91 := (fun (q70 : ShelfModel.Sample → Type) (q71 : Rep q67.stage J q70) => have q90 := (fun (q72 : Reidx q67.stage) (q73 : (i : ShelfModel.Sample) → q70 (q72.run i)) (q74 : Rep q72.stage
          (isnd z) q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q65 (q67.run (q72.run i))) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx (Rep.reidx q66 q67) q72) :);
          have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q70 (q72.run i)) q75 (Rep.reidx q71 q72) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :); have q89 := (fun
          (q78 : Reidx q72.stage) (q79 : (i : ShelfModel.Sample) → q65 (q67.run (q72.run (q78.run i))) → q70 (q72.run (q78.run i))) (q80 : Rep q78.stage (ifst z) q79) => have q81 := (Rep.reidx (Rep.reidx (Rep.reidx q66 q67) q72) q78 :);
          have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q65 (q67.run (q72.run (q78.run i)))) (@Transfer.Prog.models_empty q78.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _
          (fun i => q70 (q72.run (q78.run i))) q82 (Rep.reidx (Rep.reidx q71 q72) q78) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q68 (q72.run (q78.run i))) q83 (Rep.reidx (Rep.reidx q69 q72) q78) :);
          have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ (isnd z) _ (fun i => q73 (q78.run i)) q84 (Rep.reidx q74 q78) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q13 _
          (ifst z) _ q79 q85 q80 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q83 :); have q88 := (@Transfer.Prog.fits q78.stage
          ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ j => if j = ρ.1.1.2 then ρ.1.2 else ρ.2 j) (Transfer.Prog.push
          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q13 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) J (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J) i) (isnd z)) (ifst z)) q13
          (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q65 (q67.run (q72.run (q78.run i)))⟩, q70 (q72.run (q78.run i))⟩, q68 (q72.run (q78.run i))⟩, q73 (q78.run i)⟩, q79 i⟩) q86 q87 :); (Transfer.doneBase q78.stage _ q88 :) :);
          (Transfer.discharge _ _ q13 _ _ q77 q89 :) :); (Transfer.discharge _ _ _ _ _ q71 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67.stage (Type 1) Type) q91 :) :); (Transfer.discharge _ _ _ _ _ q66 q93 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 (Type 1) Type) q94 :)
        have q129 := fun (q1 : ShelfModel.Stage) => have q127 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q125 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) => have q124 := (fun (q7 : Reidx q1)
          (q8 : (i : ShelfModel.Sample) → q2 (q7.run i)) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => q2 (q7.run i) → q5 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _
          (fun i => q5 (q7.run i)) q14 (Rep.reidx q6 q7) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q122 := (fun (q17 : Reidx q7.stage) (q18 : (i : ShelfModel.Sample) → (q2 (q7.run
          (q17.run i)) → q5 (q7.run (q17.run i))) × q5 (q7.run (q17.run i))) (q19 : Rep q17.stage z q18) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q7.run (q17.run i)))
          (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q7) q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q7.run (q17.run i))) q26 (Rep.reidx (Rep.reidx q6 q7) q17) :);
          have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => q2 (q7.run (q17.run i)) → q5 (q7.run (q17.run i)))
          (@Transfer.Prog.models_empty q17.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q7.run (q17.run i))) q29 (Rep.reidx (Rep.reidx q6 q7) q17) :);
          have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 q13 J z) _ (@Transfer.Prog.models_push _ _ _ _ _ z _ q18 q30 q19) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q8 (q17.run i)) q27
          (Rep.reidx q9 q17) :); have q99 := (@Transfer.Prog.models_push q17.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J) i) (isnd z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q17.run i))⟩, q5 (q7.run (q17.run i))⟩, q8
          (q17.run i)⟩) (fun i => (q18 i).2) q98 q97 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q13 J z) _ (@Transfer.Prog.models_push _ _ _ _ _ z _ q18 q30 q19) :); have q101 := (@Transfer.Prog.models_push q17.stage
          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q13 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) J (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J) i) (isnd z)) (ifst z) (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q17.run i))⟩, q5 (q7.run (q17.run i))⟩, q8 (q17.run i)⟩, (q18 i).2⟩) (fun i => (q18 i).1) q99 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q96) _ q101 :);
          have q103 := (@Transfer.Prog.models_push q17.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty q13) J) q20 (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q17.run i)) → q5 (q7.run (q17.run i))⟩, q5 (q7.run (q17.run i))⟩) (fun i j => if j = q8 (q17.run i) then (q18 i).2 else (q18 i).1 j) q30 q102 :);
          have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J (ifst z) i) _ (@Transfer.Prog.models_push _ _ _ I _ i _ _ (@Transfer.Prog.models_push _ _ _ q13 _ _ _ _ q27 q100) (Rep.reidx q9 q17)) :);
          have q105 := (@Transfer.Prog.models_push q17.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q13 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q13) J) q20) (ieval (ifst z) i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q17.run i)) → q5 (q7.run (q17.run i))⟩, q5
          (q7.run (q17.run i))⟩, fun j => if j = q8 (q17.run i) then (q18 i).2 else (q18 i).1 j⟩) (fun i => (q18 i).1 (q8 (q17.run i))) q103 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q13 J q20 (ieval
          (ifst z) i)) _ q105 :); have q107 := (@Transfer.Prog.models_push q17.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj q13 J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q13) J) q21 (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q17.run i)) → q5 (q7.run (q17.run i))⟩, q5 (q7.run (q17.run i))⟩) (fun i => (fun j => if j = q8 (q17.run i) then
          (q18 i).2 else (q18 i).1 j, (q18 i).1 (q8 (q17.run i)))) q30 q106 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 q13 J q21) _ q107 :); have q109 := (@Transfer.Prog.models_push q17.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J) i) q23 (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q17.run i))⟩, q5 (q7.run (q17.run i))⟩, q8 (q17.run i)⟩) (fun i => (fun j => if j = q8 (q17.run i) then
          (q18 i).2 else (q18 i).1 j, (q18 i).1 (q8 (q17.run i))).2) q98 q108 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q13 J q21) _ q107 :); have q111 := (@Transfer.Prog.models_push q17.stage
          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q13 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) J (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J) i) q23) q22 (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q17.run i))⟩, q5 (q7.run (q17.run i))⟩, q8 (q17.run i)⟩, (fun j => if j = q8 (q17.run i) then (q18 i).2 else (q18 i).1 j, (q18 i).1 (q8 (q17.run i))).2⟩) (fun i => (fun j => if j = q8 (q17.run i) then
          (q18 i).2 else (q18 i).1 j, (q18 i).1 (q8 (q17.run i))).1) q109 q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _ q111 :); have q113 := (@Transfer.Prog.models_push q17.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q13) J) q24 (fun i => ⟨⟨PUnit.unit, q2
          (q7.run (q17.run i)) → q5 (q7.run (q17.run i))⟩, q5 (q7.run (q17.run i))⟩) (fun i j => if j = q8 (q17.run i) then (fun j => if j = q8 (q17.run i) then (q18 i).2 else (q18 i).1 j, (q18 i).1 (q8 (q17.run i))).2 else (fun j =>
          if j = q8 (q17.run i) then (q18 i).2 else (q18 i).1 j, (q18 i).1 (q8 (q17.run i))).1 j) q30 q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J q22 i) _ (@Transfer.Prog.models_push _ _ _ I _ i _ _
          (@Transfer.Prog.models_push _ _ _ q13 _ q22 _ _ q27 q110) (Rep.reidx q9 q17)) :); have q115 := (@Transfer.Prog.models_push q17.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) J (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q13) J) q24) q25 (fun i =>
          ⟨⟨⟨PUnit.unit, q2 (q7.run (q17.run i)) → q5 (q7.run (q17.run i))⟩, q5 (q7.run (q17.run i))⟩, fun j => if j = q8 (q17.run i) then (fun j => if j = q8 (q17.run i) then (q18 i).2 else (q18 i).1 j, (q18 i).1 (q8 (q17.run i))).2 else
          (fun j => if j = q8 (q17.run i) then (q18 i).2 else (q18 i).1 j, (q18 i).1 (q8 (q17.run i))).1 j⟩) (fun i => (fun j => if j = q8 (q17.run i) then (q18 i).2 else (q18 i).1 j, (q18 i).1 (q8 (q17.run i))).1 (q8
          (q17.run i))) q113 q114 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q13 J q24 q25) _ q115 :); have q117 := (Transfer.tr_eq _ _ (ipair q24 q25) _ _ _ q116 q19 :); have q120 := (fun
          (q118 : ShelfModel.Sample) => @q0 (q2 (q7.run (q17.run q118))) (q5 (q7.run (q17.run q118))) (q8 (q17.run q118)) (q18 q118) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q117 q120) :) :); (Transfer.discharge _ _
          (ProdObj q13 J) _ _ q16 q122 :) :); (Transfer.discharge _ _ _ _ _ q3 q124 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q125 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q127 :)
        exact Transfer.doneClose _ _ q129); rename_i qc4 qc3 qc2 qc1 qc0; clear I J qc4 qc3 qc2 qc1 qc0 ravg_fresh i f l swap z; intro I J i z)
    ext j <;> simp
    split_ifs with h <;> simp_all
  have r := ravg_reindex swap (by unfold swap; exact fun I_1 => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
                                    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Arr I J)) J) J_1) (Transfer.Prog.plot_read
    ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ j => if j = ρ.1.1.2 then ρ.1.2 else ρ.2 j) (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) J) i) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (Arr I J)) J) J_1) a))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (Arr I J)) J) J_1) a))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto I J_1)) (legal_auto J J_1)) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Arr I J)) J) J_1) a))) (legal_auto i J_1)))) e.bijective
    (f := fun z => f (ifst z)) (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (l J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty (Arr I J)) J) J_1) a)))
  unfold swap at r
  rw [ravg_prod (I := I ⟶ᵢ J) (J := J) (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (l J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (Arr I J)) J) J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Arr I J)) J) J_1) (Transfer.Prog.plot_read
    ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ j => if j = ρ.1.1.2 then ρ.1.2 else ρ.2 j) (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) J) i) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (Arr I J)) J) J_1) a))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (Arr I J)) J) J_1) a))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto I J_1)) (legal_auto J J_1)) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
       (Arr I J)) J) J_1) a))) (legal_auto i J_1))))))),ravg_prod (I := I ⟶ᵢ J) (J := J) (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (l J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Arr I J)) J) J_1) a)))] at r
  simpa using r.symm

theorem ravg_coord (i : I) (f : J → G.R) (l : Legal f) :
    ravg (fun x : I ⟶ᵢ J => f (x i)) = ravg f := by
  rw [ravg_fresh i _ (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (l J_1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto I J_1)) (legal_auto J J_1)) a) (legal_auto i J_1)))]
  simp [fresh_hit]

end

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]

/-- Approximate half-density semistability, with mass condition. -/
structure Stable (T : Ω → V.Sub) (ε : G.R) : Prop where
  leg : Legal T
  mass : V.dim / 2 - ε ≤ ravg (fun x => (T x).dim)
  test (Z : V.Sub) : ravg (fun x => (T x ⊓ Z).dim) ≤ Z.dim / 2 + ε

namespace Stable
variable {T : Ω → V.Sub} {ε : G.R} (s : Stable T ε)
include s

omit [Testable Ω] in
theorem upper : ravg (fun x => (T x).dim) ≤ V.dim / 2 + ε := by simpa using s.test ⊤

omit [Testable Ω] in
theorem nonneg : 0 ≤ ε := by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2
                              have q2 := @Scale.instIsStrictOrderedRingR G
                              let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
                              have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              let q5 := dim V / 2
                              let q6 := q5 - ε
                              let q7 := ravg fun x => Sub.dim (T x)
                              let q8 := Tropic.Op.sub q3 q6 q7
                              let q9 := Tropic.Op.sub q3 q7 (q5 + ε)
                              let q10 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => ε) fun h => q5)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => q8) fun h => q7)
                                (Tropic.fork q3 5 (fun h => q5 + ε) fun h => q9)) }
                              have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q10 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q3 q10 1 ε 17 rfl rfl) _ _ (Tropic.spot_intro q3 q10 2 q5 17 rfl rfl) (Tropic.Op.subRow q3 q5 ε)
                              have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q10 3 q8 17 rfl rfl) _ _ (Tropic.spot_intro q3 q10 4 q7 17 rfl rfl) _ _ (Tropic.spot_intro q3 q10 0 q6 17 rfl rfl) (Tropic.Op.subRow q3 q6 q7)
                              have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q10 2 q5 17 rfl rfl) _ _ (Tropic.spot_intro q3 q10 1 ε 17 rfl rfl) _ _ (Tropic.spot_intro q3 q10 5 (q5 + ε) 17 rfl rfl) rfl
                              have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q10 6 q9 17 rfl rfl) _ _ (Tropic.spot_intro q3 q10 5 (q5 + ε) 17 rfl rfl) _ _ (Tropic.spot_intro q3 q10 4 q7 17 rfl rfl) (Tropic.Op.subRow q3 q7
                                (q5 + ε))
                              have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12) _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                              have q16 := @Iff.mp _ (Tropic.Good q3 true true q8) (Tropic.Op.leSub q3 q6 q7) (@mass _ _ _ _ _ qi1 qi2 _ _ s)
                              have q17 := Tropic.Lin.ofGood _ _ _ ε _ _ _ (Tropic.spot_intro q3 q10 3 q8 17 rfl rfl) q16
                              have q18 := @Iff.mp _ (Tropic.Good q3 true true q9) (Tropic.Op.leSub q3 q7 (q5 + ε)) (@upper _ _ _ _ _ qi1 qi2 _ _ s)
                              have q19 := Tropic.Lin.ofGood _ _ _ ε _ _ _ (Tropic.spot_intro q3 q10 6 q9 17 rfl rfl) q18
                              have q20 := Tropic.Lin.plus q3 q10 true ε (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q19
                              have q21 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true ε _ q15) _ q20
                              have q22 := Tropic.checked q3 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 17 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2))) 17 rfl rfl
                              have q24 := fun (q1 : ¬0 ≤ ε) => Tropic.Lin.finish q3 q10 true ε false (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q3 q10 1 ε 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot
                                (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 17 6))))) q21 1 q22 q1
                              exact byContradiction q24)

theorem sup (Z : V.Sub) :
    V.dim / 2 - 2*ε + Z.dim/2 ≤ ravg (fun x => (T x ⊔ Z).dim) := by
  have lT : Legal T := s.leg
  have e :
      ravg (fun x => (T x ⊓ Z).dim) + ravg (fun x => (T x ⊔ Z).dim) =
      ravg (fun x => (T x).dim) + Z.dim := by
    (suffices q0 : ∀ (i : NSA.Obj.El Ω), Sub.dim (T i ⊓ Z) + Sub.dim (T i ⊔ Z) = Sub.dim (T i) + Sub.dim Z from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3
        have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Ω) (q3 : Plot q2) => have q4 := (Plot.app (@Sub.legal_dim G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (Plot.app
          (@Sub.legal_inf G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) Z q1 :); (Plot.app q4 (Plot.app (Plot.app q5 (Plot.app (lT q1) q3)) q6) :)
        let q9 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q10 := @legal_fun (NSA.Obj.El Ω) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn Ω) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (T i ⊓ Z)) q8
        let q11 := HDist.measure (HDist.unif Ω)
        have q12 := @HMeasure.slim_of_testable _ q11 qi2
        have q13 := @instModMassMeasure Ω G (HDist.unif Ω)
        have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Ω) ravg (instSummatorRElReval q11) (fun i => Sub.dim (T i ⊓ Z)) q10
        have q22 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El Ω) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q19 := (Plot.app (Plot.app (@Sub.legal_sup G κ C q15) q18) (Plot.app
          (lT q15) q17) :); have q20 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) Z q15 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q15) q18) (Plot.app q19 q20) :)
        have q23 := @legal_fun (NSA.Obj.El Ω) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn Ω) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (T i ⊔ Z)) q22
        have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Ω) ravg (instSummatorRElReval q11) (fun i => Sub.dim (T i ⊔ Z)) q23
        have q30 := fun (q25 : Probe) (q26 : NSA.Obj.El q25.obj → NSA.Obj.El Ω) (q27 : Plot q26) => have q28 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q25 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q25) q28) (Plot.app
          (lT q25) q27) :)
        have q31 := @legal_fun (NSA.Obj.El Ω) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn Ω) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (T i)) q30
        have q32 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Ω) ravg (instSummatorRElReval q11) (fun i => Sub.dim (T i)) q31
        have q33 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q12) (Sub.dim Z) rfl
        have q34 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportSupp Ω q11)
        have q35 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.add _ q14 q24) (Sums.add _ q32 q33) True.intro q0))
    exact fun x => Sub.dim_inf_add_sup ..
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := dim V / 2
   let q4 := 2 * ε
   let q5 := q3 - q4
   let q6 := Sub.dim Z / 2
   let q7 := q5 + q6
   let q8 := ravg fun x => Sub.dim (T x ⊔ Z)
   have q9 := @Scale.instIsStrictOrderedRingR G
   let q10 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }
   have q11 := Tropic.Op.flipMul q10 (Sub.dim Z) (Tropic.Op.inv q10 2) q6 (Tropic.Op.divRow q10 (Sub.dim Z) 2)
   have q12 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 2)
   let q13 := Tropic.Op.sub q10 q7 q8
   let q14 := ravg fun x => Sub.dim (T x ⊓ Z)
   let q15 := ravg fun x => Sub.dim (T x)
   let q16 := q3 - ε
   let q17 := Tropic.Op.sub q10 q16 q15
   let q18 := Tropic.Op.sub q10 q14 (q6 + ε)
   let q19 : (Tropic.Basis q10) := { base := 41, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q4) fun h => ε) (Tropic.fork q10 2 (fun h => q5) fun h => q3)) (Tropic.fork q10 5
                                       (Tropic.fork q10 4 (fun h => q6) fun h => Sub.dim Z) (Tropic.fork q10 6 (fun h => q7) (Tropic.fork q10 7 (fun h => q13) fun h => q8)))) (Tropic.fork q10 12 (Tropic.fork q10 10 (Tropic.fork q10 9
     (fun h => q14) fun h => q14 + q8) (Tropic.fork q10 11 (fun h => q15) fun h => q15 + Sub.dim Z)) (Tropic.fork q10 14 (Tropic.fork q10 13 (fun h => Tropic.Op.sub q10 (q14 + q8) (q15 + Sub.dim Z)) fun h => q16) (Tropic.fork q10 15
     (fun h => q17) (Tropic.fork q10 16 (fun h => q6 + ε) fun h => q18)))) }
   have q20 := Tropic.spot_intro q10 q19 5 (Sub.dim Z) 41 rfl rfl
   have q21 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q19 4 q6 41 rfl rfl) _ _ q20 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q11 q12)
   have q22 := Tropic.Lin.radd q10 q19 q5 (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.spot_intro q10 q19 2 q5 41 rfl rfl) q4 (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.spot_intro q10 q19 0 q4 41 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 41 3))
     (Tropic.spot_intro q10 q19 3 q3 41 rfl rfl) (Tropic.Op.subRow q10 q3 q4)
   have q23 := Tropic.Lin.rzNeg q10 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.spot (Nat.pow 41 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3)))) q22
   have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzNeg _ _ _ q21)
   have q25 := Tropic.Op.scaleMul q10 2 ε q4 1 2 rfl (Tropic.Op.castRow q10 2)
   have q26 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q19 0 q4 41 rfl rfl) _ _ (Tropic.spot_intro q10 q19 1 ε 41 rfl rfl) _ _ q25
   have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 2 q5 41 rfl rfl) _ _ (Tropic.spot_intro q10 q19 4 q6 41 rfl rfl) _ _ (Tropic.spot_intro q10 q19 6 q7 41 rfl rfl) rfl
   have q28 := Tropic.Lin.radd q10 q19 q13 (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.spot_intro q10 q19 7 q13 41 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.spot_intro q10 q19 8 q8 41 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 41 6))
     (Tropic.spot_intro q10 q19 6 q7 41 rfl rfl) (Tropic.Op.subRow q10 q7 q8)
   have q29 := Tropic.Lin.rzNeg q10 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6)))) q28
   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 9 q14 41 rfl rfl) _ _ (Tropic.spot_intro q10 q19 8 q8 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q19 10 _ 41 rfl rfl) rfl
   have q31 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30)
   have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q24) _ q31
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 14 q16 41 rfl rfl) _ _ (Tropic.spot_intro q10 q19 1 ε 41 rfl rfl) _ _ (Tropic.spot_intro q10 q19 3 q3 41 rfl rfl) (Tropic.Op.subRow q10 q3 ε)
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 13 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q19 12 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q19 10 _ 41 rfl rfl)
     (@Tropic.Op.subRow q10 _ _))) _ q33
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 q15 _ (@Tropic.spot_intro q10 q19 11 q15 41 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q10 q19 12 _ 41 rfl rfl) rfl)) _ q34
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 15 q17 41 rfl rfl) _ _ (Tropic.spot_intro q10 q19 11 q15 41 rfl rfl) _ _ (Tropic.spot_intro q10 q19 14 q16 41 rfl rfl) (Tropic.Op.subRow q10 q16 q15)
   have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzPlus q10 q19 _ (@Tropic.Lin.radd q10 q19 q6 _ (Tropic.spot_intro q10 q19 4 q6 41 rfl rfl) ε _ (Tropic.spot_intro q10 q19 1 ε 41 rfl rfl) _ _
     (@Tropic.spot_intro q10 q19 16 _ 41 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q19 q18 _ (@Tropic.spot_intro q10 q19 17 q18 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q19 16 _ 41 rfl rfl) q14 _ (Tropic.spot_intro q10 q19 9 q14 41 rfl rfl)
     (@Tropic.Op.subRow q10 q14 _)))
   have q38 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q37)
   have q39 := Tropic.spot_intro q10 q19 13 (Tropic.Op.sub q10 (q14 + q8) (q15 + Sub.dim Z)) 41 rfl rfl
   have q40 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q10 _ _) e)
   have q41 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q38) (Tropic.Pack.spot (Nat.pow 41 13)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q39 q40)
   have q42 := @Iff.mp _ (Tropic.Good q10 true true q17) (Tropic.Op.leSub q10 q16 q15) (@mass _ _ _ _ _ qi1 qi2 _ _ s)
   have q43 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q10 q19 15 q17 41 rfl rfl) q42
   have q44 := @Iff.mp _ (Tropic.Good q10 true true q18) (Tropic.Op.leSub q10 q14 (q6 + ε)) (@test _ _ _ _ _ qi1 qi2 _ _ s Z)
   have q45 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q10 q19 17 q18 41 rfl rfl) q44
   have q46 := Tropic.Lin.plus q10 q19 true q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))) q45
   have q51 := fun (q1 : ¬q7 ≤ q8) => have q49 := (fun (q47 : Tropic.Good q10 true true q13) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q7 q8) q47) :);
     (Tropic.Lin.finish q10 q19 true q13 true (Tropic.Pack.spot (Nat.pow 41 7)) (@Tropic.spot_intro _ _ 7 _ 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 41 2)) (Tropic.Pack.spot (Nat.pow 41 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 4)) 2) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 5)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 41 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 41 13)) (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 41 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16)))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 41 17)) (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9)))))))) (Tropic.Pack.spot (Nat.pow 41 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 41 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q46) 0 (@Tropic.checked q10 q19 _ 41 rfl rfl) q49 :)
   exact byContradiction q51)

end Stable

abbrev Tilt.Hand (t : Tilt G) (Ω : NSA.Obj.{0}) := t.Col ⟶ᵢ Ω

/-- Expected image rank for the first i rows and j columns. -/
def probe (T : Ω → V.Sub) (A : t.Mat) (i j : ℕˢ) :=
  ravg (fun x : t.Hand Ω => through (fan A (fun k => T (x k)) j) i)

variable [Testable (t.Hand Ω)]
omit [Testable Ω] in
set_option maxRecDepth 100000 in
theorem legal_probe : Legal (probe (V := V) (Ω := Ω) (t := t)) := by unfold probe; (set_option backward.isDefEq.respectTransparency false in
                                                                                             rename_i qi1 qi2 qi3
                                                                                             let q6 := internalSpace Dyn
                                                                                             let q19 := Tilt.Hand t Ω
                                                                                             have q25 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
                                                                                             let q57 := Space.witness q6
                                                                                             have q60 := @instNonemptyElArr (Tilt.Col t) _ qi2
                                                                                             let q63 := Space.hom q6 q57
                                                                                             let q66 := Space.hom q6 q63
                                                                                             exact fun (q1 : Probe) => have q68 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El Ω → Obj.Sub V)
                                                                                               (q5 : Plot q4) => have q65 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El (Tilt.Mat t))
                                                                                               (q10 : Plot q9) => have q62 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El (fixed ℕ))
                                                                                               (q14 : Plot q13) => have q59 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El (fixed ℕ))
                                                                                               (q18 : Plot q17) => have q20 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q19 q15 :); have q22 := (plot_proof (fun
                                                                                               (q21 : NSA.Obj.El q15.obj) => qi3) :); have q23 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G q15) q20) (fun
                                                                                               (q21 : NSA.Obj.El q15.obj) => qi3) q22 :); have q26 := (plot_proof (fun (q24 : NSA.Obj.El q15.obj) => q25) :);
                                                                                               have q27 := (@Plot.app _ _ _ _ _ _ _ _ q23 (fun (q24 : NSA.Obj.El q15.obj) => q25) q26 :); have q29 := (fun (q28 : NSA.Obj.El q15.obj) =>
                                                                                               @instNonemptyElArr (Tilt.Col t) _ qi2 :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ q27 q29 (plot_proof q29) :); have q56 := (fun (q31 : Probe)
                                                                                               (q32 : NSA.Obj.El (Arr q31.obj q15.obj)) (q33 : NSA.Obj.El q31.obj → NSA.Obj.El q19) (q34 : Plot q33) => have q35 := (Plot.app
                                                                                               (@legal_ieval_const q31.obj q15.obj q32 q31) (plot_id q31) :); have q36 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q31) q35 :);
                                                                                               have q37 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q31) q36 :); have q38 := (Plot.app (@legal_fan G κ C V t q31) (Plot.app
                                                                                               (Plot.asLegal q10 q31) q37) :); have q52 := (fun (q39 : Probe) (q40 : NSA.Obj.El (Arr q39.obj q31.obj)) (q41 : NSA.Obj.El q39.obj → NSA.Obj.El
                                                                                               (Tilt.Col t)) (q42 : Plot q41) => have q43 := (Plot.app (@legal_ieval_const q39.obj q31.obj q40 q39) (plot_id q39) :); have q44 := (Plot.app
                                                                                               (@legal_ieval_const q31.obj q15.obj q32 q39) q43 :); have q45 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q39) q44 :);
                                                                                               have q46 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q39) q45 :); have q47 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q39) q46 :);
                                                                                               have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q39 :); have q49 := (@legal_auto _ _ _
                                                                                               (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q39 :); have q50 := (Plot.app (Plot.app (Plot.app (legal_ieval q39) q48) q49) (Plot.app
                                                                                               (Plot.asLegal q34 q39) q43) :); (Plot.app (Plot.app (Plot.asLegal q5 q39) q47) (Plot.app q50 q42) :) :); have q53 := (@plot_fun q31 (fun i =>
                                                                                               NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x =>
                                                                                               Sub.instLawZoneSpace) (fun i k => q4 (ieval q8 (ieval q12 (ieval q16 (ieval q32 i)))) (ieval (q33 i) k)) q52 :); have q54 := (Plot.app
                                                                                               (Plot.app q38 q53) (Plot.app (Plot.asLegal q18 q31) q35) :); (Plot.app (Plot.app (@legal_through G κ C V t q31) q54) (Plot.app
                                                                                               (Plot.asLegal q14 q31) q36) :) :); have q58 := (@plot_fun q15 (fun i => NSA.Obj.El q19) (fun i x => Scale.R G) q6 q57 (fun i =>
                                                                                               instLawElInternalSpaceDyn q19) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => through (fan (q9 (ieval q12 (ieval q16 i)))
                                                                                               (fun k => q4 (ieval q8 (ieval q12 (ieval q16 i))) (ieval x k)) (q17 i)) (q13 (ieval q16 i))) q56 :); (Plot.app q30 q58 :) :); (@plot_fun q11
                                                                                               (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => Scale.R G) q6 q57 (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x =>
                                                                                               Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => ravg fun x => through (fan (q9 (ieval q12 i)) (fun k => q4 (ieval q8 (ieval q12 i))
                                                                                               (ieval x k)) j) (q13 i)) q59 :) :); (@plot_fun q7 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => NSA.Obj.El (fixed ℕ) → Scale.R G) q6 q63 (fun i =>
                                                                                               instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom) (fun i i_1 j => ravg fun x => through (fan (q9 i) (fun k => q4 (ieval q8 i)
                                                                                               (ieval x k)) j) i_1) q62 :) :); (@plot_fun q2 (fun i => NSA.Obj.El (Tilt.Mat t)) (fun i x => NSA.Obj.El (fixed ℕ) → NSA.Obj.El
                                                                                               (fixed ℕ) → Scale.R G) q6 q66 (fun i => instLawElInternalSpaceDyn (Tilt.Mat t)) (fun i x => instLawForallHom) (fun i A i_1 j => ravg fun x =>
                                                                                               through (fan A (fun k => q4 i (ieval x k)) j) i_1) q65 :) :);
                                                                                               (@plot_fun q1 (fun i => NSA.Obj.El Ω → Obj.Sub V) (fun i x => NSA.Obj.El (Tilt.Mat t) → NSA.Obj.El (fixed ℕ) → NSA.Obj.El (fixed ℕ) → Scale.R G)
                                                                                                  (Space.hom q6 C.zoneSpace) (Space.hom q6 q66) (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i T A i_1 j => ravg fun x =>
                                                                                                  through (fan A (fun k => T (ieval x k)) j) i_1) q68 :))

namespace Stable
variable {T : Ω → V.Sub} {ε : G.R} (s : Stable T ε)
include s

/-- Average the corner inequality, using semistability
to estimate dimension after adjoining the new column cut
to the old row kernel. -/
theorem shift (A : t.Mat) (i : t.Row) (j : t.Col) :
    V.dim/2 - 2*ε + (probe T A (hval i+1) (hval j) - probe T A (hval i) (hval j))/2 ≤
      (probe T A (hval i+1) (hval j+1) - probe T A (hval i) (hval j+1)) +
      (probe T (toggle i j A) (hval i+1) (hval j+1) - probe T A (hval i+1) (hval j)) := by
  have lT : Legal T := s.leg
  let Z (x : t.Hand Ω) := line (fan A (fun k => T (x k)) (hval j)) i
  have lZ : Legal Z := by unfold Z; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_line J) (Plot.app (Plot.app (Plot.app (legal_fan J) (legal_auto A J)) (plot_fun fun J_1 r x_1 a_1 => Plot.app (lT J_1) (Plot.app (Plot.app
                            (Plot.app (Plot.app (legal_ieval J_1) (legal_auto (Tilt.Col t) J_1)) (legal_auto Ω J_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1))) (legal_auto (hval j) J)))
                            (legal_auto i J)
  unfold probe
  refine le_trans (b := ravg (fun x : t.Hand Ω => (T (x j) ⊔ Z x).dim)) ?_ ?_
  · have z (x y) : Z (fresh x j y) = Z x := by
      unfold Z
      congr 1
      apply fan_early
      intro k hk
      congr 1
      have h : k ≠ j := by rintro rfl; exact lt_irrefl _ hk
      (suffices q0 : ∀ (capture : ℕ), ∀ (x26 : Fin (Nat.cast (nat_lit 2) * capture)), ∀ (x27 : Fin (Nat.cast (nat_lit 2) * capture)), (¬x26 = x27) → ∀ {x29 : Type}, ∀ (x30 : x29), ∀ (x31 : Fin (Nat.cast
         (nat_lit 2) * capture) → x29), @Eq x29 ((fun (j : Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) => @ite x29 (@Eq (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
         (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) j x27) (propDecidable (@Eq (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) j x27)) x30 (x31 j)) x26) (x31 x26) from
         (by
          set_option backward.isDefEq.respectTransparency false in
          let q5 := 2 * Tilt.m t
          let q22 := GermKit.U.standard Type
          let q38 := Arr (Tilt.Col t) Ω
          let q68 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q22 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q22 Transfer.Prog.empty (Tilt.Col t)) Ω
          have q77 := fun (q44 : ShelfModel.Stage) => have q75 := (fun (q45 : ShelfModel.Sample → Type) (q46 : Rep q44 (Tilt.Col t) q45) => have q74 := (fun (q47 : Reidx q44) (q48 : (i : ShelfModel.Sample) → q45 (q47.run i))
            (q49 : Rep q47.stage j q48) => have q72 := (fun (q50 : ShelfModel.Sample → Type) (q51 : Rep q47.stage Ω q50) => have q71 := (fun (q52 : Reidx q47.stage) (q53 : (i : ShelfModel.Sample) → q50 (q52.run i))
            (q54 : Rep q52.stage y q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ (Tilt.Col t) _ (fun i => q45 (q47.run (q52.run i))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q46 q47) q52) :);
            have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ Ω _ (fun i => q50 (q52.run i)) q55 (Rep.reidx q51 q52) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q70 := (fun
            (q58 : Reidx q52.stage) (q59 : (i : ShelfModel.Sample) → q45 (q47.run (q52.run (q58.run i))) → q50 (q52.run (q58.run i))) (q60 : Rep q58.stage x q59) => have q61 := (Rep.reidx (Rep.reidx (Rep.reidx q46 q47) q52) q58 :);
            have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ (Tilt.Col t) _ (fun i => q45 (q47.run (q52.run (q58.run i)))) (@Transfer.Prog.models_empty q58.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q22 _ Ω _ (fun i => q50 (q52.run (q58.run i))) q62 (Rep.reidx (Rep.reidx q51 q52) q58) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Tilt.Col t) _ j _ (fun i => q48 (q52.run (q58.run i))) q63 (Rep.reidx
            (Rep.reidx q49 q52) q58) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Ω _ y _ (fun i => q53 (q58.run i)) q64 (Rep.reidx q54 q58) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.1.2 → ρ.1.1.2) q38 _ x _ q59 q65 q60 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :); have q69 := (@Transfer.Prog.fits q58.stage
            ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ j => if j = ρ.1.1.2 then ρ.1.2 else ρ.2 j) (Transfer.Prog.push
            ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q38 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) Ω (Transfer.Prog.push
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Tilt.Col t) q68 j) y) x) q38 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q45 (q47.run (q52.run (q58.run i)))⟩, q50 (q52.run (q58.run i))⟩, q48 (q52.run (q58.run i))⟩, q53
            (q58.run i)⟩, q59 i⟩) q66 q67 :); (Transfer.doneBase q58.stage _ q69 :) :); (Transfer.discharge _ _ q38 _ _ q57 q70 :) :); (Transfer.discharge _ _ _ _ _ q51 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q47.stage (Type 1) Type) q72 :) :); (Transfer.discharge _ _ _ _ _ q46 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 (Type 1) Type) q75 :)
          have q101 := fun (q1 : ShelfModel.Stage) => have q99 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Tilt.m t) q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _
            (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 * q2 i) (@Transfer.Prog.models_empty q1) q4 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q98 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin
            (Nat.cast 2 * q2 (q8.run i))) (q10 : Rep q8.stage k q9) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ _ q2 q3 q8)) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 * q2
            (q8.run i)) (@Transfer.Prog.models_empty q8.stage) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q97 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q2
            (q8.run (q14.run i)))) (q16 : Rep q14.stage j q15) => have q17 := (Transfer.tr_not _ _ (@Transfer.tr_eq _ _ _ k j _ q15 (@Rep.reidx _ _ _ k q9 q10 q14) q16) :); have q96 := (fun (q18 : Reidx q14.stage)
            (q19 : ∀ (i : ShelfModel.Sample), ¬q9 (q14.run (q18.run i)) = q15 (q18.run i)) => have q94 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q18.stage Ω q20) => have q93 := (fun (q23 : Reidx q18.stage)
            (q24 : (i : ShelfModel.Sample) → q20 (q23.run i)) (q25 : Rep q23.stage y q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q23.stage)
            (@Transfer.tr_std q23.stage ℕ (Nat.cast 2)) :); have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q18) q23 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Tilt.m t) _ (fun i => q2 (q8.run
            (q14.run (q18.run (q23.run i))))) q26 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _
            (fun i => Nat.cast 2 * q2 (q8.run (q14.run (q18.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :);
            have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q2 (q8.run (q14.run (q18.run (q23.run i)))))) (@Transfer.Prog.models_empty q23.stage) q31 :);
            have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ Ω _ (fun i => q20 (q23.run i)) q32 (Rep.reidx q21 q23) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q92 := (fun
            (q35 : Reidx q23.stage) (q36 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q2 (q8.run (q14.run (q18.run (q23.run (q35.run i)))))) → q20 (q23.run (q35.run i))) (q37 : Rep q35.stage x q36) =>
            have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
            (@Transfer.Prog.models_empty q35.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ _ q27 q35)) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 * q2 (q8.run (q14.run (q18.run
            (q23.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ (Tilt.Col t) _
            (fun i => Fin (Nat.cast 2 * q2 (q8.run (q14.run (q18.run (q23.run (q35.run i))))))) (@Transfer.Prog.models_empty q35.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ Ω _ (fun i => q20 (q23.run
            (q35.run i))) q42 (Rep.reidx (Rep.reidx q21 q23) q35) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Tilt.Col t) _ j _ (fun i => q15 (q18.run (q23.run (q35.run i)))) q43 (@Rep.reidx _ _ _ j _
            (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q15 q16 q18) q23) q35) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Ω _ y _ (fun i => q24 (q35.run i)) q78 (Rep.reidx q25 q35) :);
            have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q38 _ x _ q36 q79 q37 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ q80 :);
            have q82 := (@Transfer.Prog.models_push q35.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q38 q68 (fresh x j y) (fun i => ⟨⟨PUnit.unit, Fin (Nat.cast 2 * q2 (q8.run (q14.run (q18.run (q23.run
            (q35.run i))))))⟩, q20 (q23.run (q35.run i))⟩) (fun (x75 : ShelfModel.Sample) => fun (x76 : Fin (Nat.cast 2 * q2 (q8.run (q14.run (q18.run (q23.run (q35.run x75))))))) => @ite (q20 (q23.run (q35.run x75))) (x76 = q15 (q18.run
            (q23.run (q35.run x75)))) (propDecidable (x76 = q15 (q18.run (q23.run (q35.run x75))))) (q24 (q35.run x75)) (q36 x75 x76)) q43 q81 :); have q83 := (Rep.reidx (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k _
            (@Rep.reidx _ _ _ k q9 q10 q14) q18) q23) q35 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Tilt.Col t) _ k _ (fun i => q9 (q14.run (q18.run (q23.run (q35.run i))))) q82 q83 :);
            have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Tilt.Col t) Ω (fresh x j y) k) _ q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Tilt.Col t) Ω x k) _
            (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ _ _ q38 q68 x _ q36 q43 q37) q83) :); have q87 := (Transfer.tr_eq _ _ (ieval (fresh x j y) k) (ieval x k) _ _ q85 q86 :); have q90 := (fun
            (q88 : ShelfModel.Sample) => @q0 _ _ _ (q19 (q23.run (q35.run q88))) (q20 (q23.run (q35.run q88))) (q24 (q35.run q88)) (q36 q88) :); (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q87 q90) :) :);
            (Transfer.discharge _ _ q38 _ _ q34 q92 :) :); (Transfer.discharge _ _ _ _ _ q21 q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage (Type 1) Type) q94 :) :);
            (Transfer.dischargeProof _ _ _ h _ q17 q96 :) :); (Transfer.discharge _ _ (Tilt.Col t) _ _ q13 q97 :) :); (Transfer.discharge _ _ (HFin q5) _ _ q7 q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q99 :)
          exact Transfer.doneClose _ _ q101); rename_i qc3 qc2 qc1 qc0; clear Ω qc3 qc2 qc1 qc0 T s shift j lT Z lZ x y k hk h; intro capture k j h Ω y x); simp [h]
    conv_rhs => rw [ravg_fresh j _ (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sub.legal_sup J) (legal_auto V J)) (Plot.app (lT J) (Plot.app (Plot.app
      (Plot.app (Plot.app (legal_ieval J) (legal_auto (Tilt.Col t) J)) (legal_auto Ω J)) a) (legal_auto j J)))) (Plot.app (lZ J) a)))]
    simp_rw [z,fresh_hit]
    (suffices q0 : ∀ (i_1 : NSA.Obj.El (Tilt.Hand t Ω)), dim V / 2 - 2 * ε + (through (fan A (fun k => T (ieval i_1 k)) (hval j)) (hval i + 1) - through (fan A (fun k => T (ieval i_1 k)) (hval j)) (hval i)) / 2 ≤ ravg fun y => Sub.dim
       (T y ⊔ Z i_1) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        let q3 := Tilt.Hand t Ω
        let q5 : (Space.{1}) := internalSpace Dyn
        have q22 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Mat t)) A q1 :); have q16 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q1.obj))
          (q9 : NSA.Obj.El q7.obj → NSA.Obj.El (Tilt.Col t)) (q10 : Plot q9) => have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q7 :); have q12 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) Ω q7 :); have q13 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q7) q11) q12 :); have q14 := (Plot.app (@legal_ieval_const q7.obj q1.obj q8 q7) (plot_id q7) :); have q15 := (Plot.app (Plot.app q13
          (Plot.app (Plot.asLegal q4 q7) q14)) q10 :); (Plot.app (lT q7) q15 :) :); have q17 := (@plot_fun q1 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q5 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t))
          (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q2 i) k)) q16 :); have q18 := (Plot.app (Plot.app (@legal_fan G κ C V t q1) q6) q17 :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j) q1 :);
          have q20 := (Plot.app (@legal_through G κ C V t q1) (Plot.app q18 q19) :); have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i + 1) q1 :); (Plot.app q20 q21 :)
        let q23 := Space.witness q5
        have q24 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q23 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => through (fan A (fun k => T (ieval i_1 k)) (hval j)) (hval i + 1)) q22
        have q25 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
        have q26 := @instNonemptyElArr (Tilt.Col t) _ qi3
        let q27 := HDist.measure (HDist.unif q3)
        have q28 := @HMeasure.slim_of_testable _ q27 qi4
        have q29 := @instModMassMeasure q3 G (HDist.unif q3)
        have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q27) (fun i_1 => through (fan A (fun k => T (ieval i_1 k)) (hval j)) (hval i + 1)) q24
        have q50 := fun (q31 : Probe) (q32 : NSA.Obj.El q31.obj → NSA.Obj.El q3) (q33 : Plot q32) => have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Mat t)) A q31 :); have q44 := (fun (q35 : Probe) (q36 : NSA.Obj.El
          (Arr q35.obj q31.obj)) (q37 : NSA.Obj.El q35.obj → NSA.Obj.El (Tilt.Col t)) (q38 : Plot q37) => have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q35 :); have q40 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q35 :); have q41 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q35) q39) q40 :); have q42 := (Plot.app (@legal_ieval_const q35.obj q31.obj q36 q35) (plot_id q35) :);
          have q43 := (Plot.app q41 (Plot.app (Plot.asLegal q33 q35) q42) :); (Plot.app (lT q35) (Plot.app q43 q38) :) :); have q45 := (@plot_fun q31 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q5 C.zoneSpace (fun i =>
          instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q32 i) k)) q44 :); have q46 := (Plot.app (Plot.app (@legal_fan G κ C V t q31) q34) q45 :); have q47 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed ℕ)) (hval j) q31 :); have q48 := (Plot.app (@legal_through G κ C V t q31) (Plot.app q46 q47) :); have q49 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i) q31 :); (Plot.app q48 q49 :)
        have q51 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q23 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => through (fan A (fun k => T (ieval i_1 k)) (hval j)) (hval i)) q50
        have q52 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q27) (fun i_1 => through (fan A (fun k => T (ieval i_1 k)) (hval j)) (hval i)) q51
        have q53 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q54 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q28) (dim V / 2 - 2 * ε) rfl
        have q55 := Sums.add _ q54 (Sums.div _ 2 (Sums.sub _ q30 q52))
        have q80 := fun (q56 : Probe) (q57 : NSA.Obj.El q56.obj → NSA.Obj.El q3) (q58 : Plot q57) => have q59 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q56 :); have q61 := (plot_proof (fun
          (q60 : NSA.Obj.El q56.obj) => qi2) :); have q62 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q56) q59) (fun (q60 : NSA.Obj.El q56.obj) => qi2) q61 :); have q64 := (plot_proof (fun (q63 : NSA.Obj.El q56.obj) =>
          qi1) :); have q65 := (@Plot.app _ _ _ _ _ _ _ _ q62 (fun (q63 : NSA.Obj.El q56.obj) => qi1) q64 :); have q67 := (plot_proof (fun (q66 : NSA.Obj.El q56.obj) => qi3) :); have q68 := (@Plot.app _ _ _ _ _ _ _ _ q65 (fun
          (q66 : NSA.Obj.El q56.obj) => qi3) q67 :); have q78 := (fun (q69 : Probe) (q70 : NSA.Obj.El (Arr q69.obj q56.obj)) (q71 : NSA.Obj.El q69.obj → NSA.Obj.El Ω) (q72 : Plot q71) => have q73 := (@legal_auto _ _ _
          (@Obj.instAllLegal G κ C) V q69 :); have q74 := (Plot.app (Plot.app (@Sub.legal_sup G κ C q69) q73) (Plot.app (lT q69) q72) :); have q75 := (Plot.app (@legal_ieval_const q69.obj q56.obj q70 q69) (plot_id q69) :);
          have q76 := (Plot.app (lZ q69) (Plot.app (Plot.asLegal q58 q69) q75) :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q69) q73) (Plot.app q74 q76) :) :); have q79 := (@plot_fun q56 (fun i => NSA.Obj.El Ω) (fun i x =>
          Scale.R G) q5 q23 (fun i => instLawElInternalSpaceDyn Ω) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i y => Sub.dim (T y ⊔ Z (q57 i))) q78 :); (Plot.app q68 q79 :)
        have q81 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q23 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun y => Sub.dim (T y ⊔ Z i)) q80
        have q82 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q27) (fun i => ravg fun y => Sub.dim (T y ⊔ Z i)) q81
        have q83 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q28 q29 _ (@instSupportSupp q3 q27)
        have q84 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q55 q82 True.intro q0))
    intro x
    rw [jump]
    exact s.sup (Z x)
  · (suffices q0 : ∀ (i_1 : NSA.Obj.El (Tilt.Hand t Ω)), Sub.dim (T (ieval i_1 j) ⊔ Z i_1) ≤ through (fan A (fun k => T (ieval i_1 k)) (hval j + 1)) (hval i + 1) - through (fan A (fun k => T (ieval i_1 k)) (hval j + 1)) (hval i) + (through
       (fan (toggle i j A) (fun k => T (ieval i_1 k)) (hval j + 1)) (hval i + 1) - through (fan A (fun k => T (ieval i_1 k)) (hval j)) (hval i + 1)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ qi2 qi3
        let q3 := Tilt.Hand t Ω
        let q5 : (Space.{1}) := internalSpace Dyn
        have q14 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (Plot.app (@Sub.legal_dim G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q7 := (Plot.app
          (@Sub.legal_sup G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q1 :); have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) Ω q1 :); have q10 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q1) q8) q9 :); have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Col t)) j q1 :); have q12 := (Plot.app (lT q1) (Plot.app
          (Plot.app q10 q4) q11) :); (Plot.app q6 (Plot.app (Plot.app q7 q12) (Plot.app (lZ q1) q4)) :)
        let q15 := Space.witness q5
        have q16 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q15 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (T (ieval i j) ⊔ Z i)) q14
        have q17 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
        have q18 := @instNonemptyElArr (Tilt.Col t) _ qi2
        let q19 := HDist.measure (HDist.unif q3)
        have q20 := @HMeasure.slim_of_testable _ q19 qi3
        have q21 := @instModMassMeasure q3 G (HDist.unif q3)
        have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q19) (fun i => Sub.dim (T (ieval i j) ⊔ Z i)) q16
        have q42 := fun (q23 : Probe) (q24 : NSA.Obj.El q23.obj → NSA.Obj.El q3) (q25 : Plot q24) => have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Mat t)) A q23 :); have q36 := (fun (q27 : Probe) (q28 : NSA.Obj.El
          (Arr q27.obj q23.obj)) (q29 : NSA.Obj.El q27.obj → NSA.Obj.El (Tilt.Col t)) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q27 :); have q32 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q27 :); have q33 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q27) q31) q32 :); have q34 := (Plot.app (@legal_ieval_const q27.obj q23.obj q28 q27) (plot_id q27) :);
          have q35 := (Plot.app q33 (Plot.app (Plot.asLegal q25 q27) q34) :); (Plot.app (lT q27) (Plot.app q35 q30) :) :); have q37 := (@plot_fun q23 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q5 C.zoneSpace (fun i =>
          instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q24 i) k)) q36 :); have q38 := (Plot.app (Plot.app (@legal_fan G κ C V t q23) q26) q37 :); have q39 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed ℕ)) (hval j + 1) q23 :); have q40 := (Plot.app (@legal_through G κ C V t q23) (Plot.app q38 q39) :); have q41 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i + 1) q23 :);
          (Plot.app q40 q41 :)
        have q43 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q15 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => through (fan A (fun k => T (ieval i_1 k)) (hval j + 1))
          (hval i + 1)) q42
        have q44 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q19) (fun i_1 => through (fan A (fun k => T (ieval i_1 k)) (hval j + 1)) (hval i + 1)) q43
        have q64 := fun (q45 : Probe) (q46 : NSA.Obj.El q45.obj → NSA.Obj.El q3) (q47 : Plot q46) => have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Mat t)) A q45 :); have q58 := (fun (q49 : Probe) (q50 : NSA.Obj.El
          (Arr q49.obj q45.obj)) (q51 : NSA.Obj.El q49.obj → NSA.Obj.El (Tilt.Col t)) (q52 : Plot q51) => have q53 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q49 :); have q54 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q49 :); have q55 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q49) q53) q54 :); have q56 := (Plot.app (@legal_ieval_const q49.obj q45.obj q50 q49) (plot_id q49) :);
          have q57 := (Plot.app q55 (Plot.app (Plot.asLegal q47 q49) q56) :); (Plot.app (lT q49) (Plot.app q57 q52) :) :); have q59 := (@plot_fun q45 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q5 C.zoneSpace (fun i =>
          instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q46 i) k)) q58 :); have q60 := (Plot.app (Plot.app (@legal_fan G κ C V t q45) q48) q59 :); have q61 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed ℕ)) (hval j + 1) q45 :); have q62 := (Plot.app (@legal_through G κ C V t q45) (Plot.app q60 q61) :); have q63 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i) q45 :); (Plot.app q62 q63 :)
        have q65 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q15 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => through (fan A (fun k => T (ieval i_1 k)) (hval j + 1)) (hval i)) q64
        have q66 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q19) (fun i_1 => through (fan A (fun k => T (ieval i_1 k)) (hval j + 1)) (hval i)) q65
        have q70 := NSA.instAllLegalEl (Arr (Tilt.Col t) (Arr (Tilt.Row t) Coin))
        have q86 := fun (q67 : Probe) (q68 : NSA.Obj.El q67.obj → NSA.Obj.El q3) (q69 : Plot q68) => have q71 := (Plot.app (@legal_fan G κ C V t q67) (@legal_auto _ _ _ q70 (toggle i j A) q67) :); have q81 := (fun (q72 : Probe)
          (q73 : NSA.Obj.El (Arr q72.obj q67.obj)) (q74 : NSA.Obj.El q72.obj → NSA.Obj.El (Tilt.Col t)) (q75 : Plot q74) => have q76 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q72 :);
          have q77 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q72 :); have q78 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q72) q76) q77 :); have q79 := (Plot.app (@legal_ieval_const q72.obj q67.obj q73 q72)
          (plot_id q72) :); have q80 := (Plot.app q78 (Plot.app (Plot.asLegal q69 q72) q79) :); (Plot.app (lT q72) (Plot.app q80 q75) :) :); have q82 := (@plot_fun q67 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q5 C.zoneSpace
          (fun i => instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q68 i) k)) q81 :); have q83 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j + 1) q67 :); have q84 := (Plot.app
          (@legal_through G κ C V t q67) (Plot.app (Plot.app q71 q82) q83) :); have q85 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i + 1) q67 :); (Plot.app q84 q85 :)
        have q87 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q15 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => through (fan (toggle i j A) (fun k => T (ieval i_1 k)) (hval j + 1))
          (hval i + 1)) q86
        have q88 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q19) (fun i_1 => through (fan (toggle i j A) (fun k => T (ieval i_1 k)) (hval j + 1)) (hval i + 1)) q87
        have q108 := fun (q89 : Probe) (q90 : NSA.Obj.El q89.obj → NSA.Obj.El q3) (q91 : Plot q90) => have q92 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Mat t)) A q89 :); have q102 := (fun (q93 : Probe) (q94 : NSA.Obj.El
          (Arr q93.obj q89.obj)) (q95 : NSA.Obj.El q93.obj → NSA.Obj.El (Tilt.Col t)) (q96 : Plot q95) => have q97 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q93 :); have q98 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q93 :); have q99 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q93) q97) q98 :); have q100 := (Plot.app (@legal_ieval_const q93.obj q89.obj q94 q93) (plot_id q93) :);
          have q101 := (Plot.app q99 (Plot.app (Plot.asLegal q91 q93) q100) :); (Plot.app (lT q93) (Plot.app q101 q96) :) :); have q103 := (@plot_fun q89 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q5 C.zoneSpace (fun i =>
          instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q90 i) k)) q102 :); have q104 := (Plot.app (Plot.app (@legal_fan G κ C V t q89) q92) q103 :); have q105 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed ℕ)) (hval j) q89 :); have q106 := (Plot.app (@legal_through G κ C V t q89) (Plot.app q104 q105) :); have q107 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i + 1) q89 :);
          (Plot.app q106 q107 :)
        have q109 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q15 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => through (fan A (fun k => T (ieval i_1 k)) (hval j)) (hval i + 1)) q108
        have q110 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q19) (fun i_1 => through (fan A (fun k => T (ieval i_1 k)) (hval j)) (hval i + 1)) q109
        have q111 := Sums.add _ (Sums.sub _ q44 q66) (Sums.sub _ q88 q110)
        have q112 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q20 q21 _ (@instSupportSupp q3 q19)
        have q113 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q22 q111 True.intro q0))
    intro x
    exact corner A (T := fun k => T (x k)) (by exact fun I => plot_fun fun J r x_1 a => Plot.app (lT J) (Plot.app (legal_ieval_const x J) a)) i j

end Stable

set_option maxHeartbeats 4000000 in
theorem exists_hval {n i : ℕˢ} (h : i < n) : ∃ j : HFin n, hval j = i := by
  (suffices q0 : ∀ {i n : ℕ}, i < n → ∃ (j : Fin n), j.val = i from (by
      set_option backward.isDefEq.respectTransparency false in
      have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q26 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
        have q25 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q21 := (fun (q13 : NSA.Obj.El (HFin n)) (q14 : Reidx q9.stage)
        (q15 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q14.run i)))) (q16 : Rep q14.stage q13 q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q14.run i)))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q5 q9) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q13 _ q15 q17 q16 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 n q13) _ q18 :); (Transfer.tr_eq _ _ (hval q13) _ _ _ q19 (Rep.reidx (Rep.reidx q3 q9) q14) :) :); have q22 := (Transfer.tr_ex (HFin n) _ (fun j => hval j = i) (fun i j => j.val = q2 (q9.run i)) q12 q21 :);
        have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0 (q10 q23)) :); (Transfer.doneBase q9.stage _ q24 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
      exact Transfer.doneClose _ _ q30); clear n i h; intro i n h); exact ⟨⟨i,h⟩,rfl⟩

variable [Testable t.Mat]

set_option maxHeartbeats 4000000 in
theorem Stable.rank {T : Ω → V.Sub} {ε} (s : Stable T ε) :
    t.M * (V.dim - 2*(2*ε)) - 4*t.B*V.dim ≤ ravg (fun A : t.Mat =>
      ravg (fun x : t.Hand Ω => ((fold V A).image (Sub.pi fun k => T (x k))).dim)) := by
  have lT : Legal T := s.leg
  refine le_trans (cone t (fun i j => ravg (fun A : t.Mat => probe T A i j))
    (by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (Tilt.Mat t) J_1)) (plot_proof fun i => ‹Testable (Tilt.Mat t)›)) (plot_proof
          fun i => instHFiniteArr)) (plot_proof fun i => Tilt.instNonemptyElMat t)) (plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (legal_probe J_2) (lT J_2)) a_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
      (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) _ _ (by 
                       (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 _ qi2 _ _
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        have q3 := @Scale.instIsStrictOrderedRingR G
                        have q4 := Tropic.Op.castRow ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }) 2
                        have q5 := Tropic.Op.scaleMul ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }) 2 ε (2 * ε) 1 2 rfl q4
                        have q6 := Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 })
                          ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 } 0 (fun h => 2 * ε) fun h => ε }) 0 (2 * ε) 7 rfl rfl
                        have q7 := Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 })
                          ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 } 0 (fun h => 2 * ε) fun h => ε }) 1 ε 7 rfl rfl
                        have q8 := Tropic.Lin.ofZero _ _ true (2 * ε) _ (Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ q5)
                        have q9 := Tropic.Lin.ofGood _ _ true (2 * ε) false _ _ q7 (@nonneg _ _ _ _ _ qi1 qi2 _ _ s)
                        have q10 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1)) q9 2
                        have q12 := fun (q1 : ¬0 ≤ 2 * ε) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q8 _ q10) 0 (@Tropic.checked _ _ _ 7 rfl rfl) q1
                        exact byContradiction q12)) ?_ ?_ ?_ ?_) ?_
  · intro i j
    unfold probe
    (suffices q0 : ∀ (x18 : NSA.Obj.El (Tilt.Mat t)), @LE.le (Scale.R G) _ 0 (@ravg G (Tilt.Hand t Ω) probe._proof_1 probe._proof_2 (fun x => through (fan x18 (fun k => T (ieval x k)) j) i)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ qi2 qi3 qi4
        have q1 := @instHFiniteArr _ _ (instHFiniteHFin (Tilt.m t)) (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have q2 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) q1
        have q3 := @Tilt.instNonemptyElMat G t
        let q4 := HDist.measure (HDist.unif (Tilt.Mat t))
        have q5 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q4 qi4)
        let q9 : (Space.{1}) := internalSpace Dyn
        have q15 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
        have q43 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El (Tilt.Mat t)) (q8 : Plot q7) => have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Hand t Ω) q6 :); have q12 := (plot_proof (fun
          (q11 : NSA.Obj.El q6.obj) => qi3) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q6) q10) (fun (q11 : NSA.Obj.El q6.obj) => qi3) q12 :); have q16 := (plot_proof (fun (q14 : NSA.Obj.El q6.obj) => q15) :);
          have q17 := (@Plot.app _ _ _ _ _ _ _ _ q13 (fun (q14 : NSA.Obj.El q6.obj) => q15) q16 :); have q19 := (fun (q18 : NSA.Obj.El q6.obj) => @instNonemptyElArr (Tilt.Col t) _ qi2 :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ q17 q19
          (plot_proof q19) :); have q41 := (fun (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q6.obj)) (q23 : NSA.Obj.El q21.obj → NSA.Obj.El (Tilt.Hand t Ω)) (q24 : Plot q23) => have q25 := (Plot.app
          (@legal_ieval_const q21.obj q6.obj q22 q21) (plot_id q21) :); have q26 := (Plot.app (@legal_fan G κ C V t q21) (Plot.app (Plot.asLegal q8 q21) q25) :); have q36 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q21.obj))
          (q29 : NSA.Obj.El q27.obj → NSA.Obj.El (Tilt.Col t)) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q27 :); have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) Ω q27 :); have q33 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q27) q31) q32 :); have q34 := (Plot.app (@legal_ieval_const q27.obj q21.obj q28 q27) (plot_id q27) :); have q35 := (Plot.app q33 (Plot.app
          (Plot.asLegal q24 q27) q34) :); (Plot.app (lT q27) (Plot.app q35 q30) :) :); have q37 := (@plot_fun q21 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q9 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t))
          (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q23 i) k)) q36 :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) j q21 :); have q39 := (Plot.app (@legal_through G κ C V t q21) (Plot.app
          (Plot.app q26 q37) q38) :); have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) i q21 :); (Plot.app q39 q40 :) :); have q42 := (@plot_fun q6 (fun i => NSA.Obj.El (Tilt.Hand t Ω)) (fun i x => Scale.R G) q9
          (Space.witness q9) (fun i => instLawElInternalSpaceDyn (Tilt.Hand t Ω)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 x => through (fan (q7 i_1) (fun k => T (ieval x k)) j) i) q41 :); (Plot.app q20 q42 :)
        have q44 := @instNonemptyElArr (Tilt.Col t) _ qi2
        have q45 := @legal_fun (NSA.Obj.El (Tilt.Mat t)) (fun x => Scale.R G) q9 (Space.witness q9) (instLawElInternalSpaceDyn (Tilt.Mat t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun x => through (fan i_1
          (fun k => T (ieval x k)) j) i) q43
        have q46 := @HMeasure.slim_of_testable _ q4 qi4
        have q47 := @instModMassMeasure (Tilt.Mat t) G (HDist.unif (Tilt.Mat t))
        have q48 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Mat t)) ravg (instSummatorRElReval q4) (fun i_1 => ravg fun x => through (fan i_1 (fun k => T (ieval x k)) j) i) q45
        have q49 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q46 q47 _ (@instSupportSupp (Tilt.Mat t) q4)
        have q50 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (@Display.probability _ _ _ _ _ _ q5 0 rfl) q48 True.intro q0)); intro A; 
                        (suffices q0 : ∀ (i_1 : NSA.Obj.El (Tilt.Hand t Ω)), 0 ≤ through (fan A (fun k => T (ieval i_1 k)) j) i from (by
                            set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 _ qi2 qi3 _
                            let q1 := Tilt.Hand t Ω
                            have q2 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
                            have q3 := @instNonemptyElArr (Tilt.Col t) _ qi2
                            let q4 := HDist.measure (HDist.unif q1)
                            have q5 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q4 qi3)
                            have q25 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El q1) (q8 : Plot q7) => have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Mat t)) A q6 :); have q19 := (fun (q10 : Probe) (q11 : NSA.Obj.El
                              (Arr q10.obj q6.obj)) (q12 : NSA.Obj.El q10.obj → NSA.Obj.El (Tilt.Col t)) (q13 : Plot q12) => have q14 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q10 :);
                              have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q10 :); have q16 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q10) q14) q15 :); have q17 := (Plot.app
                              (@legal_ieval_const q10.obj q6.obj q11 q10) (plot_id q10) :); have q18 := (Plot.app q16 (Plot.app (Plot.asLegal q8 q10) q17) :); (Plot.app (lT q10) (Plot.app q18 q13) :) :); have q20 := (@plot_fun q6 (fun i =>
                              NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q7 i) k)) q19 :);
                              have q21 := (Plot.app (Plot.app (@legal_fan G κ C V t q6) q9) q20 :); have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) j q6 :); have q23 := (Plot.app (@legal_through G κ C V t q6)
                              (Plot.app q21 q22) :); have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) i q6 :); (Plot.app q23 q24 :)
                            have q26 := @legal_fun (NSA.Obj.El q1) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q1) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 =>
                              through (fan A (fun k => T (ieval i_1 k)) j) i) q25
                            have q27 := @HMeasure.slim_of_testable _ q4 qi3
                            have q28 := @instModMassMeasure q1 G (HDist.unif q1)
                            have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q1) ravg (instSummatorRElReval q4) (fun i_1 => through (fan A (fun k => T (ieval i_1 k)) j) i) q26
                            have q30 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q27 q28 _ (@instSupportSupp q1 q4)
                            have q31 := @Scale.instIsStrictOrderedRingR G
                            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (@Display.probability _ _ _ _ _ _ q5 0 rfl) q29 True.intro q0)); intro
    exact Sub.leak_nonneg ..
  · intro j
    unfold probe
    (suffices q0 : ∀ (i : NSA.Obj.El (Tilt.Mat t)), @LE.le (Scale.R G) _ (@ravg G (Tilt.Hand t Ω) probe._proof_1 probe._proof_2 (fun x => through (fan i (fun k => T (ieval x k)) j) (Tilt.m t))) (@ravg G
       (Tilt.Hand t Ω) probe._proof_1 probe._proof_2 (fun x => through (fan i (fun k => T (ieval x k)) (2 * Tilt.m t)) (Tilt.m t))) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ qi2 qi3 qi4
        let q4 : (Space.{1}) := internalSpace Dyn
        have q9 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
        let q35 := Space.witness q4
        have q37 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Tilt.Mat t)) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Hand t Ω) q1 :);
          have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi3)) :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ q7 (fun
          (q8 : NSA.Obj.El q1.obj) => q9) (plot_proof (fun (q8 : NSA.Obj.El q1.obj) => q9)) :); have q12 := (fun (q11 : NSA.Obj.El q1.obj) => @instNonemptyElArr (Tilt.Col t) _ qi2 :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ q10 q12
          (plot_proof q12) :); have q34 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q1.obj)) (q16 : NSA.Obj.El q14.obj → NSA.Obj.El (Tilt.Hand t Ω)) (q17 : Plot q16) => have q18 := (Plot.app
          (@legal_ieval_const q14.obj q1.obj q15 q14) (plot_id q14) :); have q19 := (Plot.app (@legal_fan G κ C V t q14) (Plot.app (Plot.asLegal q3 q14) q18) :); have q29 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q14.obj))
          (q22 : NSA.Obj.El q20.obj → NSA.Obj.El (Tilt.Col t)) (q23 : Plot q22) => have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q20 :); have q25 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) Ω q20 :); have q26 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q20) q24) q25 :); have q27 := (Plot.app (@legal_ieval_const q20.obj q14.obj q21 q20) (plot_id q20) :); have q28 := (Plot.app q26 (Plot.app
          (Plot.asLegal q17 q20) q27) :); (Plot.app (lT q20) (Plot.app q28 q23) :) :); have q30 := (@plot_fun q14 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q4 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t))
          (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q16 i) k)) q29 :); have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) j q14 :); have q32 := (Plot.app (@legal_through G κ C V t q14) (Plot.app
          (Plot.app q19 q30) q31) :); have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Tilt.m t) q14 :); (Plot.app q32 q33 :) :); have q36 := (@plot_fun q1 (fun i => NSA.Obj.El (Tilt.Hand t Ω)) (fun i x => Scale.R G) q4 q35
          (fun i => instLawElInternalSpaceDyn (Tilt.Hand t Ω)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => through (fan (q2 i) (fun k => T (ieval x k)) j) (Tilt.m t)) q34 :); (Plot.app q13 q36 :)
        have q38 := @instNonemptyElArr (Tilt.Col t) _ qi2
        have q39 := @legal_fun (NSA.Obj.El (Tilt.Mat t)) (fun x => Scale.R G) q4 q35 (instLawElInternalSpaceDyn (Tilt.Mat t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun x => through (fan i (fun k => T
          (ieval x k)) j) (Tilt.m t)) q37
        have q40 := @instHFiniteArr _ _ (instHFiniteHFin (Tilt.m t)) (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have q41 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) q40
        have q42 := @Tilt.instNonemptyElMat G t
        let q43 := HDist.measure (HDist.unif (Tilt.Mat t))
        have q44 := @HMeasure.slim_of_testable _ q43 qi4
        have q45 := @instModMassMeasure (Tilt.Mat t) G (HDist.unif (Tilt.Mat t))
        have q46 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Mat t)) ravg (instSummatorRElReval q43) (fun i => ravg fun x => through (fan i (fun k => T (ieval x k)) j) (Tilt.m t)) q39
        have q77 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q83 := fun (q47 : Probe) (q48 : NSA.Obj.El q47.obj → NSA.Obj.El (Tilt.Mat t)) (q49 : Plot q48) => have q50 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Hand t Ω) q47 :); have q52 := (plot_proof
          (fun (q51 : NSA.Obj.El q47.obj) => qi3) :); have q53 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q47) q50) (fun (q51 : NSA.Obj.El q47.obj) => qi3) q52 :); have q55 := (plot_proof (fun (q54 : NSA.Obj.El q47.obj) =>
          q9) :); have q56 := (@Plot.app _ _ _ _ _ _ _ _ q53 (fun (q54 : NSA.Obj.El q47.obj) => q9) q55 :); have q58 := (plot_proof (fun (q57 : NSA.Obj.El q47.obj) => q38) :); have q59 := (@Plot.app _ _ _ _ _ _ _ _ q56 (fun
          (q57 : NSA.Obj.El q47.obj) => q38) q58 :); have q81 := (fun (q60 : Probe) (q61 : NSA.Obj.El (Arr q60.obj q47.obj)) (q62 : NSA.Obj.El q60.obj → NSA.Obj.El (Tilt.Hand t Ω)) (q63 : Plot q62) => have q64 := (Plot.app
          (@legal_ieval_const q60.obj q47.obj q61 q60) (plot_id q60) :); have q65 := (Plot.app (@legal_fan G κ C V t q60) (Plot.app (Plot.asLegal q49 q60) q64) :); have q75 := (fun (q66 : Probe) (q67 : NSA.Obj.El (Arr q66.obj q60.obj))
          (q68 : NSA.Obj.El q66.obj → NSA.Obj.El (Tilt.Col t)) (q69 : Plot q68) => have q70 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q66 :); have q71 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) Ω q66 :); have q72 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q66) q70) q71 :); have q73 := (Plot.app (@legal_ieval_const q66.obj q60.obj q67 q66) (plot_id q66) :); have q74 := (Plot.app q72 (Plot.app
          (Plot.asLegal q63 q66) q73) :); (Plot.app (lT q66) (Plot.app q74 q69) :) :); have q76 := (@plot_fun q60 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q4 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t))
          (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q62 i) k)) q75 :); have q78 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (2 * Tilt.m t) q60 :); have q79 := (Plot.app (@legal_through G κ C V t q60) (Plot.app
          (Plot.app q65 q76) q78) :); have q80 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Tilt.m t) q60 :); (Plot.app q79 q80 :) :); have q82 := (@plot_fun q47 (fun i => NSA.Obj.El (Tilt.Hand t Ω)) (fun i x => Scale.R G) q4 q35
          (fun i => instLawElInternalSpaceDyn (Tilt.Hand t Ω)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => through (fan (q48 i) (fun k => T (ieval x k)) (2 * Tilt.m t)) (Tilt.m t)) q81 :); (Plot.app q59 q82 :)
        have q84 := @legal_fun (NSA.Obj.El (Tilt.Mat t)) (fun x => Scale.R G) q4 q35 (instLawElInternalSpaceDyn (Tilt.Mat t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun x => through (fan i (fun k => T (ieval x k))
          (2 * Tilt.m t)) (Tilt.m t)) q83
        have q85 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Mat t)) ravg (instSummatorRElReval q43) (fun i => ravg fun x => through (fan i (fun k => T (ieval x k)) (2 * Tilt.m t)) (Tilt.m t)) q84
        have q86 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q44 q45 _ (@instSupportSupp (Tilt.Mat t) q43)
        have q87 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q46 q85 True.intro q0)); intro A; 
                        (suffices q0 : ∀ (i : NSA.Obj.El (Tilt.Hand t Ω)), through (fan A (fun k => T (ieval i k)) j) (Tilt.m t) ≤ through (fan A (fun k => T (ieval i k)) (2 * Tilt.m t)) (Tilt.m t) from (by
                            set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 _ qi2 qi3 _
                            let q3 := Tilt.Hand t Ω
                            let q5 : (Space.{1}) := internalSpace Dyn
                            have q22 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Mat t)) A q1 :); have q16 := (fun (q7 : Probe) (q8 : NSA.Obj.El
                              (Arr q7.obj q1.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El (Tilt.Col t)) (q10 : Plot q9) => have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q7 :);
                              have q12 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q7 :); have q13 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q7) q11) q12 :); have q14 := (Plot.app
                              (@legal_ieval_const q7.obj q1.obj q8 q7) (plot_id q7) :); have q15 := (Plot.app (Plot.app q13 (Plot.app (Plot.asLegal q4 q7) q14)) q10 :); (Plot.app (lT q7) q15 :) :); have q17 := (@plot_fun q1 (fun i =>
                              NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q5 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q2 i) k)) q16 :); have q18 := (Plot.app
                              (Plot.app (@legal_fan G κ C V t q1) q6) q17 :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) j q1 :); have q20 := (Plot.app (@legal_through G κ C V t q1) (Plot.app q18 q19) :);
                              have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Tilt.m t) q1 :); (Plot.app q20 q21 :)
                            have q23 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 (Space.witness q5) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => through (fan A (fun k => T
                              (ieval i k)) j) (Tilt.m t)) q22
                            have q24 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
                            have q25 := @instNonemptyElArr (Tilt.Col t) _ qi2
                            let q26 := HDist.measure (HDist.unif q3)
                            have q27 := @HMeasure.slim_of_testable _ q26 qi3
                            have q28 := @instModMassMeasure q3 G (HDist.unif q3)
                            have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q26) (fun i => through (fan A (fun k => T (ieval i k)) j) (Tilt.m t)) q23
                            have q46 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            have q50 := fun (q30 : Probe) (q31 : NSA.Obj.El q30.obj → NSA.Obj.El q3) (q32 : Plot q31) => have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Mat t)) A q30 :); have q43 := (fun (q34 : Probe)
                              (q35 : NSA.Obj.El (Arr q34.obj q30.obj)) (q36 : NSA.Obj.El q34.obj → NSA.Obj.El (Tilt.Col t)) (q37 : Plot q36) => have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type))
                              (Tilt.Col t) q34 :); have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q34 :); have q40 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q34) q38) q39 :); have q41 := (Plot.app
                              (@legal_ieval_const q34.obj q30.obj q35 q34) (plot_id q34) :); have q42 := (Plot.app q40 (Plot.app (Plot.asLegal q32 q34) q41) :); (Plot.app (lT q34) (Plot.app q42 q37) :) :); have q44 := (@plot_fun q30
                              (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q5 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q31 i) k)) q43 :);
                              have q45 := (Plot.app (Plot.app (@legal_fan G κ C V t q30) q33) q44 :); have q47 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (2 * Tilt.m t) q30 :); have q48 := (Plot.app (@legal_through G κ C V t q30)
                              (Plot.app q45 q47) :); have q49 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Tilt.m t) q30 :); (Plot.app q48 q49 :)
                            have q51 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 (Space.witness q5) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => through (fan A (fun k => T
                              (ieval i k)) (2 * Tilt.m t)) (Tilt.m t)) q50
                            have q52 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q26) (fun i => through (fan A (fun k => T (ieval i k)) (2 * Tilt.m t)) (Tilt.m t)) q51
                            have q53 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q27 q28 _ (@instSupportSupp q3 q26)
                            have q54 := @Scale.instIsStrictOrderedRingR G
                            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q29 q52 True.intro q0)); intro x
    exact Sub.leak_mono_left (fan_cap A (T := fun k => T (x k)) (by exact fun I => plot_fun fun J r x_1 a => Plot.app (lT J) (Plot.app (legal_ieval_const x J) a)) j) _
  · intro i hi j
    obtain ⟨i,rfl⟩ := exists_hval hi
    unfold probe
    constructor
    · (suffices q0 : ∀ (x21 : NSA.Obj.El (Tilt.Mat t)), @LE.le (Scale.R G) _ 0 (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@ravg G (Tilt.Hand t Ω) probe._proof_1 probe._proof_2 (fun x => through (fan x21 (fun k => T (ieval x k)) j)
         (hval i + 1))) (@ravg G (Tilt.Hand t Ω) probe._proof_1 probe._proof_2 (fun x => through (fan x21 (fun k => T (ieval x k)) j) (hval i)))) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 _ qi2 qi3 qi4
          have q1 := @instHFiniteArr _ _ (instHFiniteHFin (Tilt.m t)) (@instHFiniteFixedOfFinite _ Bool.instFinite)
          have q2 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) q1
          have q3 := @Tilt.instNonemptyElMat G t
          let q4 := HDist.measure (HDist.unif (Tilt.Mat t))
          have q5 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q4 qi4)
          let q9 : (Space.{1}) := internalSpace Dyn
          have q15 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
          let q42 := Space.witness q9
          have q44 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El (Tilt.Mat t)) (q8 : Plot q7) => have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Hand t Ω) q6 :); have q12 := (plot_proof (fun
            (q11 : NSA.Obj.El q6.obj) => qi3) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q6) q10) (fun (q11 : NSA.Obj.El q6.obj) => qi3) q12 :); have q16 := (plot_proof (fun (q14 : NSA.Obj.El q6.obj) => q15) :);
            have q17 := (@Plot.app _ _ _ _ _ _ _ _ q13 (fun (q14 : NSA.Obj.El q6.obj) => q15) q16 :); have q19 := (fun (q18 : NSA.Obj.El q6.obj) => @instNonemptyElArr (Tilt.Col t) _ qi2 :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ q17 q19
            (plot_proof q19) :); have q41 := (fun (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q6.obj)) (q23 : NSA.Obj.El q21.obj → NSA.Obj.El (Tilt.Hand t Ω)) (q24 : Plot q23) => have q25 := (Plot.app
            (@legal_ieval_const q21.obj q6.obj q22 q21) (plot_id q21) :); have q26 := (Plot.app (@legal_fan G κ C V t q21) (Plot.app (Plot.asLegal q8 q21) q25) :); have q36 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q21.obj))
            (q29 : NSA.Obj.El q27.obj → NSA.Obj.El (Tilt.Col t)) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q27 :); have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl
            (GermKit.U.standard Type)) Ω q27 :); have q33 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q27) q31) q32 :); have q34 := (Plot.app (@legal_ieval_const q27.obj q21.obj q28 q27) (plot_id q27) :); have q35 := (Plot.app q33 (Plot.app
            (Plot.asLegal q24 q27) q34) :); (Plot.app (lT q27) (Plot.app q35 q30) :) :); have q37 := (@plot_fun q21 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q9 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t))
            (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q23 i) k)) q36 :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) j q21 :); have q39 := (Plot.app (@legal_through G κ C V t q21) (Plot.app
            (Plot.app q26 q37) q38) :); have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i + 1) q21 :); (Plot.app q39 q40 :) :); have q43 := (@plot_fun q6 (fun i => NSA.Obj.El (Tilt.Hand t Ω)) (fun i x =>
            Scale.R G) q9 q42 (fun i => instLawElInternalSpaceDyn (Tilt.Hand t Ω)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 x => through (fan (q7 i_1) (fun k => T (ieval x k)) j) (hval i + 1)) q41 :);
            (Plot.app q20 q43 :)
          have q45 := @instNonemptyElArr (Tilt.Col t) _ qi2
          have q46 := @legal_fun (NSA.Obj.El (Tilt.Mat t)) (fun x => Scale.R G) q9 q42 (instLawElInternalSpaceDyn (Tilt.Mat t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun x => through (fan i_1 (fun k => T
            (ieval x k)) j) (hval i + 1)) q44
          have q47 := @HMeasure.slim_of_testable _ q4 qi4
          have q48 := @instModMassMeasure (Tilt.Mat t) G (HDist.unif (Tilt.Mat t))
          have q49 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Mat t)) ravg (instSummatorRElReval q4) (fun i_1 => ravg fun x => through (fan i_1 (fun k => T (ieval x k)) j) (hval i + 1)) q46
          have q85 := fun (q50 : Probe) (q51 : NSA.Obj.El q50.obj → NSA.Obj.El (Tilt.Mat t)) (q52 : Plot q51) => have q53 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Hand t Ω) q50 :); have q55 := (plot_proof
            (fun (q54 : NSA.Obj.El q50.obj) => qi3) :); have q56 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q50) q53) (fun (q54 : NSA.Obj.El q50.obj) => qi3) q55 :); have q58 := (plot_proof (fun (q57 : NSA.Obj.El q50.obj) =>
            q15) :); have q59 := (@Plot.app _ _ _ _ _ _ _ _ q56 (fun (q57 : NSA.Obj.El q50.obj) => q15) q58 :); have q61 := (plot_proof (fun (q60 : NSA.Obj.El q50.obj) => q45) :); have q62 := (@Plot.app _ _ _ _ _ _ _ _ q59 (fun
            (q60 : NSA.Obj.El q50.obj) => q45) q61 :); have q83 := (fun (q63 : Probe) (q64 : NSA.Obj.El (Arr q63.obj q50.obj)) (q65 : NSA.Obj.El q63.obj → NSA.Obj.El (Tilt.Hand t Ω)) (q66 : Plot q65) => have q67 := (Plot.app
            (@legal_ieval_const q63.obj q50.obj q64 q63) (plot_id q63) :); have q68 := (Plot.app (@legal_fan G κ C V t q63) (Plot.app (Plot.asLegal q52 q63) q67) :); have q78 := (fun (q69 : Probe) (q70 : NSA.Obj.El (Arr q69.obj q63.obj))
            (q71 : NSA.Obj.El q69.obj → NSA.Obj.El (Tilt.Col t)) (q72 : Plot q71) => have q73 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q69 :); have q74 := (@legal_auto _ _ _ (NSA.instAllLegalEl
            (GermKit.U.standard Type)) Ω q69 :); have q75 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q69) q73) q74 :); have q76 := (Plot.app (@legal_ieval_const q69.obj q63.obj q70 q69) (plot_id q69) :); have q77 := (Plot.app q75 (Plot.app
            (Plot.asLegal q66 q69) q76) :); (Plot.app (lT q69) (Plot.app q77 q72) :) :); have q79 := (@plot_fun q63 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q9 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t))
            (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q65 i) k)) q78 :); have q80 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) j q63 :); have q81 := (Plot.app (@legal_through G κ C V t q63) (Plot.app
            (Plot.app q68 q79) q80) :); have q82 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i) q63 :); (Plot.app q81 q82 :) :); have q84 := (@plot_fun q50 (fun i => NSA.Obj.El (Tilt.Hand t Ω)) (fun i x => Scale.R G) q9 q42
            (fun i => instLawElInternalSpaceDyn (Tilt.Hand t Ω)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 x => through (fan (q51 i_1) (fun k => T (ieval x k)) j) (hval i)) q83 :); (Plot.app q62 q84 :)
          have q86 := @legal_fun (NSA.Obj.El (Tilt.Mat t)) (fun x => Scale.R G) q9 q42 (instLawElInternalSpaceDyn (Tilt.Mat t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun x => through (fan i_1 (fun k => T
            (ieval x k)) j) (hval i)) q85
          have q87 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Mat t)) ravg (instSummatorRElReval q4) (fun i_1 => ravg fun x => through (fan i_1 (fun k => T (ieval x k)) j) (hval i)) q86
          have q88 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q47 q48 _ (@instSupportSupp (Tilt.Mat t) q4)
          have q89 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (@Display.probability _ _ _ _ _ _ q5 0 rfl) (Sums.sub _ q49 q87) True.intro q0)); intro A; 
                          (suffices q0 : ∀ (i_1 : NSA.Obj.El (Tilt.Hand t Ω)), 0 ≤ through (fan A (fun k => T (ieval i_1 k)) j) (hval i + 1) - through (fan A (fun k => T (ieval i_1 k)) j) (hval i) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 _ qi2 qi3 _
                              let q1 := Tilt.Hand t Ω
                              have q2 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
                              have q3 := @instNonemptyElArr (Tilt.Col t) _ qi2
                              let q4 := HDist.measure (HDist.unif q1)
                              have q5 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q4 qi3)
                              let q9 : (Space.{1}) := internalSpace Dyn
                              have q26 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El q1) (q8 : Plot q7) => have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Mat t)) A q6 :); have q20 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                (Arr q11.obj q6.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El (Tilt.Col t)) (q14 : Plot q13) => have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q11 :);
                                have q16 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q11 :); have q17 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q11) q15) q16 :); have q18 := (Plot.app
                                (@legal_ieval_const q11.obj q6.obj q12 q11) (plot_id q11) :); have q19 := (Plot.app q17 (Plot.app (Plot.asLegal q8 q11) q18) :); (Plot.app (lT q11) (Plot.app q19 q14) :) :); have q21 := (@plot_fun q6
                                (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q9 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q7 i) k)) q20 :);
                                have q22 := (Plot.app (Plot.app (@legal_fan G κ C V t q6) q10) q21 :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) j q6 :); have q24 := (Plot.app (@legal_through G κ C V t q6)
                                (Plot.app q22 q23) :); have q25 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i + 1) q6 :); (Plot.app q24 q25 :)
                              have q27 := @legal_fun (NSA.Obj.El q1) (fun x => Scale.R G) q9 (Space.witness q9) (instLawElInternalSpaceDyn q1) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => through (fan A (fun k => T
                                (ieval i_1 k)) j) (hval i + 1)) q26
                              have q28 := @HMeasure.slim_of_testable _ q4 qi3
                              have q29 := @instModMassMeasure q1 G (HDist.unif q1)
                              have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q1) ravg (instSummatorRElReval q4) (fun i_1 => through (fan A (fun k => T (ieval i_1 k)) j) (hval i + 1)) q27
                              have q50 := fun (q31 : Probe) (q32 : NSA.Obj.El q31.obj → NSA.Obj.El q1) (q33 : Plot q32) => have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Mat t)) A q31 :); have q44 := (fun (q35 : Probe)
                                (q36 : NSA.Obj.El (Arr q35.obj q31.obj)) (q37 : NSA.Obj.El q35.obj → NSA.Obj.El (Tilt.Col t)) (q38 : Plot q37) => have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type))
                                (Tilt.Col t) q35 :); have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q35 :); have q41 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q35) q39) q40 :); have q42 := (Plot.app
                                (@legal_ieval_const q35.obj q31.obj q36 q35) (plot_id q35) :); have q43 := (Plot.app q41 (Plot.app (Plot.asLegal q33 q35) q42) :); (Plot.app (lT q35) (Plot.app q43 q38) :) :); have q45 := (@plot_fun q31
                                (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q9 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q32 i) k)) q44 :);
                                have q46 := (Plot.app (Plot.app (@legal_fan G κ C V t q31) q34) q45 :); have q47 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) j q31 :); have q48 := (Plot.app (@legal_through G κ C V t q31)
                                (Plot.app q46 q47) :); have q49 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i) q31 :); (Plot.app q48 q49 :)
                              have q51 := @legal_fun (NSA.Obj.El q1) (fun x => Scale.R G) q9 (Space.witness q9) (instLawElInternalSpaceDyn q1) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => through (fan A (fun k => T
                                (ieval i_1 k)) j) (hval i)) q50
                              have q52 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q1) ravg (instSummatorRElReval q4) (fun i_1 => through (fan A (fun k => T (ieval i_1 k)) j) (hval i)) q51
                              have q53 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q28 q29 _ (@instSupportSupp q1 q4)
                              have q54 := @Scale.instIsStrictOrderedRingR G
                              exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (@Display.probability _ _ _ _ _ _ q5 0 rfl) (Sums.sub _ q30 q52) True.intro q0)); intro x
      rw [jump]
      exact Sub.dim_nonneg _
    · (suffices q0 : ∀ (x21 : NSA.Obj.El (Tilt.Mat t)), @LE.le (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@ravg G (Tilt.Hand t Ω) probe._proof_1 probe._proof_2 (fun x => through (fan x21 (fun k => T (ieval x k)) j)
         (hval i + 1))) (@ravg G (Tilt.Hand t Ω) probe._proof_1 probe._proof_2 (fun x => through (fan x21 (fun k => T (ieval x k)) j) (hval i)))) (dim V) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 _ qi2 qi3 qi4
          let q4 : (Space.{1}) := internalSpace Dyn
          have q9 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
          let q35 := Space.witness q4
          have q37 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Tilt.Mat t)) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Hand t Ω) q1 :);
            have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi3)) :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ q7 (fun
            (q8 : NSA.Obj.El q1.obj) => q9) (plot_proof (fun (q8 : NSA.Obj.El q1.obj) => q9)) :); have q12 := (fun (q11 : NSA.Obj.El q1.obj) => @instNonemptyElArr (Tilt.Col t) _ qi2 :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ q10 q12
            (plot_proof q12) :); have q34 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q1.obj)) (q16 : NSA.Obj.El q14.obj → NSA.Obj.El (Tilt.Hand t Ω)) (q17 : Plot q16) => have q18 := (Plot.app
            (@legal_ieval_const q14.obj q1.obj q15 q14) (plot_id q14) :); have q19 := (Plot.app (@legal_fan G κ C V t q14) (Plot.app (Plot.asLegal q3 q14) q18) :); have q29 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q14.obj))
            (q22 : NSA.Obj.El q20.obj → NSA.Obj.El (Tilt.Col t)) (q23 : Plot q22) => have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q20 :); have q25 := (@legal_auto _ _ _ (NSA.instAllLegalEl
            (GermKit.U.standard Type)) Ω q20 :); have q26 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q20) q24) q25 :); have q27 := (Plot.app (@legal_ieval_const q20.obj q14.obj q21 q20) (plot_id q20) :); have q28 := (Plot.app q26 (Plot.app
            (Plot.asLegal q17 q20) q27) :); (Plot.app (lT q20) (Plot.app q28 q23) :) :); have q30 := (@plot_fun q14 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q4 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t))
            (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q16 i) k)) q29 :); have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) j q14 :); have q32 := (Plot.app (@legal_through G κ C V t q14) (Plot.app
            (Plot.app q19 q30) q31) :); have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i + 1) q14 :); (Plot.app q32 q33 :) :); have q36 := (@plot_fun q1 (fun i => NSA.Obj.El (Tilt.Hand t Ω)) (fun i x =>
            Scale.R G) q4 q35 (fun i => instLawElInternalSpaceDyn (Tilt.Hand t Ω)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 x => through (fan (q2 i_1) (fun k => T (ieval x k)) j) (hval i + 1)) q34 :);
            (Plot.app q13 q36 :)
          have q38 := @instNonemptyElArr (Tilt.Col t) _ qi2
          have q39 := @legal_fun (NSA.Obj.El (Tilt.Mat t)) (fun x => Scale.R G) q4 q35 (instLawElInternalSpaceDyn (Tilt.Mat t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun x => through (fan i_1 (fun k => T
            (ieval x k)) j) (hval i + 1)) q37
          have q40 := @instHFiniteArr _ _ (instHFiniteHFin (Tilt.m t)) (@instHFiniteFixedOfFinite _ Bool.instFinite)
          have q41 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) q40
          have q42 := @Tilt.instNonemptyElMat G t
          let q43 := HDist.measure (HDist.unif (Tilt.Mat t))
          have q44 := @HMeasure.slim_of_testable _ q43 qi4
          have q45 := @instModMassMeasure (Tilt.Mat t) G (HDist.unif (Tilt.Mat t))
          have q46 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Mat t)) ravg (instSummatorRElReval q43) (fun i_1 => ravg fun x => through (fan i_1 (fun k => T (ieval x k)) j) (hval i + 1)) q39
          have q82 := fun (q47 : Probe) (q48 : NSA.Obj.El q47.obj → NSA.Obj.El (Tilt.Mat t)) (q49 : Plot q48) => have q50 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Hand t Ω) q47 :); have q52 := (plot_proof
            (fun (q51 : NSA.Obj.El q47.obj) => qi3) :); have q53 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q47) q50) (fun (q51 : NSA.Obj.El q47.obj) => qi3) q52 :); have q55 := (plot_proof (fun (q54 : NSA.Obj.El q47.obj) =>
            q9) :); have q56 := (@Plot.app _ _ _ _ _ _ _ _ q53 (fun (q54 : NSA.Obj.El q47.obj) => q9) q55 :); have q58 := (plot_proof (fun (q57 : NSA.Obj.El q47.obj) => q38) :); have q59 := (@Plot.app _ _ _ _ _ _ _ _ q56 (fun
            (q57 : NSA.Obj.El q47.obj) => q38) q58 :); have q80 := (fun (q60 : Probe) (q61 : NSA.Obj.El (Arr q60.obj q47.obj)) (q62 : NSA.Obj.El q60.obj → NSA.Obj.El (Tilt.Hand t Ω)) (q63 : Plot q62) => have q64 := (Plot.app
            (@legal_ieval_const q60.obj q47.obj q61 q60) (plot_id q60) :); have q65 := (Plot.app (@legal_fan G κ C V t q60) (Plot.app (Plot.asLegal q49 q60) q64) :); have q75 := (fun (q66 : Probe) (q67 : NSA.Obj.El (Arr q66.obj q60.obj))
            (q68 : NSA.Obj.El q66.obj → NSA.Obj.El (Tilt.Col t)) (q69 : Plot q68) => have q70 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q66 :); have q71 := (@legal_auto _ _ _ (NSA.instAllLegalEl
            (GermKit.U.standard Type)) Ω q66 :); have q72 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q66) q70) q71 :); have q73 := (Plot.app (@legal_ieval_const q66.obj q60.obj q67 q66) (plot_id q66) :); have q74 := (Plot.app q72 (Plot.app
            (Plot.asLegal q63 q66) q73) :); (Plot.app (lT q66) (Plot.app q74 q69) :) :); have q76 := (@plot_fun q60 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q4 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t))
            (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q62 i) k)) q75 :); have q77 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) j q60 :); have q78 := (Plot.app (@legal_through G κ C V t q60) (Plot.app
            (Plot.app q65 q76) q77) :); have q79 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i) q60 :); (Plot.app q78 q79 :) :); have q81 := (@plot_fun q47 (fun i => NSA.Obj.El (Tilt.Hand t Ω)) (fun i x => Scale.R G) q4 q35
            (fun i => instLawElInternalSpaceDyn (Tilt.Hand t Ω)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 x => through (fan (q48 i_1) (fun k => T (ieval x k)) j) (hval i)) q80 :); (Plot.app q59 q81 :)
          have q83 := @legal_fun (NSA.Obj.El (Tilt.Mat t)) (fun x => Scale.R G) q4 q35 (instLawElInternalSpaceDyn (Tilt.Mat t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun x => through (fan i_1 (fun k => T
            (ieval x k)) j) (hval i)) q82
          have q84 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Mat t)) ravg (instSummatorRElReval q43) (fun i_1 => ravg fun x => through (fan i_1 (fun k => T (ieval x k)) j) (hval i)) q83
          have q85 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q44) (dim V) rfl
          have q86 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q44 q45 _ (@instSupportSupp (Tilt.Mat t) q43)
          have q87 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.sub _ q46 q84) q85 True.intro q0)); intro A; 
                          (suffices q0 : ∀ (i_1 : NSA.Obj.El (Tilt.Hand t Ω)), through (fan A (fun k => T (ieval i_1 k)) j) (hval i + 1) - through (fan A (fun k => T (ieval i_1 k)) j) (hval i) ≤ dim V from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 _ qi2 qi3 _
                              let q3 := Tilt.Hand t Ω
                              let q5 : (Space.{1}) := internalSpace Dyn
                              have q22 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Mat t)) A q1 :); have q16 := (fun (q7 : Probe) (q8 : NSA.Obj.El
                                (Arr q7.obj q1.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El (Tilt.Col t)) (q10 : Plot q9) => have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q7 :);
                                have q12 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q7 :); have q13 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q7) q11) q12 :); have q14 := (Plot.app
                                (@legal_ieval_const q7.obj q1.obj q8 q7) (plot_id q7) :); have q15 := (Plot.app (Plot.app q13 (Plot.app (Plot.asLegal q4 q7) q14)) q10 :); (Plot.app (lT q7) q15 :) :); have q17 := (@plot_fun q1 (fun i =>
                                NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q5 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q2 i) k)) q16 :); have q18 := (Plot.app
                                (Plot.app (@legal_fan G κ C V t q1) q6) q17 :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) j q1 :); have q20 := (Plot.app (@legal_through G κ C V t q1) (Plot.app q18 q19) :);
                                have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i + 1) q1 :); (Plot.app q20 q21 :)
                              have q23 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 (Space.witness q5) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => through (fan A (fun k => T
                                (ieval i_1 k)) j) (hval i + 1)) q22
                              have q24 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
                              have q25 := @instNonemptyElArr (Tilt.Col t) _ qi2
                              let q26 := HDist.measure (HDist.unif q3)
                              have q27 := @HMeasure.slim_of_testable _ q26 qi3
                              have q28 := @instModMassMeasure q3 G (HDist.unif q3)
                              have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q26) (fun i_1 => through (fan A (fun k => T (ieval i_1 k)) j) (hval i + 1)) q23
                              have q49 := fun (q30 : Probe) (q31 : NSA.Obj.El q30.obj → NSA.Obj.El q3) (q32 : Plot q31) => have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Mat t)) A q30 :); have q43 := (fun (q34 : Probe)
                                (q35 : NSA.Obj.El (Arr q34.obj q30.obj)) (q36 : NSA.Obj.El q34.obj → NSA.Obj.El (Tilt.Col t)) (q37 : Plot q36) => have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type))
                                (Tilt.Col t) q34 :); have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q34 :); have q40 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q34) q38) q39 :); have q41 := (Plot.app
                                (@legal_ieval_const q34.obj q30.obj q35 q34) (plot_id q34) :); have q42 := (Plot.app q40 (Plot.app (Plot.asLegal q32 q34) q41) :); (Plot.app (lT q34) (Plot.app q42 q37) :) :); have q44 := (@plot_fun q30
                                (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q5 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q31 i) k)) q43 :);
                                have q45 := (Plot.app (Plot.app (@legal_fan G κ C V t q30) q33) q44 :); have q46 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) j q30 :); have q47 := (Plot.app (@legal_through G κ C V t q30)
                                (Plot.app q45 q46) :); have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i) q30 :); (Plot.app q47 q48 :)
                              have q50 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 (Space.witness q5) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => through (fan A (fun k => T
                                (ieval i_1 k)) j) (hval i)) q49
                              have q51 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q26) (fun i_1 => through (fan A (fun k => T (ieval i_1 k)) j) (hval i)) q50
                              have q52 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q27) (dim V) rfl
                              have q53 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q27 q28 _ (@instSupportSupp q3 q26)
                              have q54 := @Scale.instIsStrictOrderedRingR G
                              exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.sub _ q29 q51) q52 True.intro q0)); intro x
      rw [jump]
      exact Sub.dim_le _
  · intro i hi j hj
    obtain ⟨i,rfl⟩ := exists_hval hi
    obtain ⟨j,rfl⟩ := exists_hval hj
    conv_rhs =>
      rhs; lhs
      rw [← ravg_reindex (toggle i j) (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) × (ρ.1.1.1.2 → ρ.1.1.2 → Bool)) (fun ρ =>
                                            ρ.1.1.1.1.2 → ρ.1.1.1.2 → Bool) (fun ρ k l => if k = ρ.1.1.2 ∧ l = ρ.1.2 then !ρ.2 k l else ρ.2 k l) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2)
        (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Bool) (legal_auto (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (HFin (Tilt.m t)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2)
        (HFin (2 * Tilt.m t)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (2 * Tilt.m t))) (HFin
        (Tilt.m t))) j) i) J) a)) (toggle_bij i j) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_probe J) (lT J)) a) (legal_auto (hval i + 1) J)) (legal_auto (hval j + 1) J))]
    (suffices q0 : ∀ (i_1 : NSA.Obj.El (Tilt.Mat t)), dim V / 2 - 2 * ε + (probe T i_1 (hval i + 1) (hval j) - probe T i_1 (hval i) (hval j)) / 2 ≤ probe T i_1 (hval i + 1) (hval j + 1) - probe T i_1 (hval i) (hval j + 1) + (probe T
       (toggle i j i_1) (hval i + 1) (hval j + 1) - probe T i_1 (hval i + 1) (hval j)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ qi2 qi3 qi4
        let q4 : (Space.{1}) := internalSpace Dyn
        have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Tilt.Mat t)) (q3 : Plot q2) => have q5 := (Plot.app (@legal_probe _ κ C V _ _ qi1 qi2 qi3 q1) (lT q1) :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ))
          (hval i + 1) q1 :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j) q1 :); (Plot.app (Plot.app (Plot.app q5 q3) q6) q8 :)
        let q10 := Space.witness q4
        have q11 := @legal_fun (NSA.Obj.El (Tilt.Mat t)) (fun x => Scale.R G) q4 q10 (instLawElInternalSpaceDyn (Tilt.Mat t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => probe T i_1 (hval i + 1) (hval j)) q9
        have q12 := @instHFiniteArr _ _ (instHFiniteHFin (Tilt.m t)) (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have q13 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) q12
        have q14 := @Tilt.instNonemptyElMat G t
        let q15 := HDist.measure (HDist.unif (Tilt.Mat t))
        have q16 := @HMeasure.slim_of_testable _ q15 qi4
        have q17 := @instModMassMeasure (Tilt.Mat t) G (HDist.unif (Tilt.Mat t))
        have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Mat t)) ravg (instSummatorRElReval q15) (fun i_1 => probe T i_1 (hval i + 1) (hval j)) q11
        have q25 := fun (q19 : Probe) (q20 : NSA.Obj.El q19.obj → NSA.Obj.El (Tilt.Mat t)) (q21 : Plot q20) => have q22 := (Plot.app (@legal_probe _ κ C V _ _ qi1 qi2 qi3 q19) (lT q19) :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (fixed ℕ)) (hval i) q19 :); have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j) q19 :); (Plot.app (Plot.app (Plot.app q22 q21) q23) q24 :)
        have q26 := @legal_fun (NSA.Obj.El (Tilt.Mat t)) (fun x => Scale.R G) q4 q10 (instLawElInternalSpaceDyn (Tilt.Mat t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => probe T i_1 (hval i) (hval j)) q25
        have q27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Mat t)) ravg (instSummatorRElReval q15) (fun i_1 => probe T i_1 (hval i) (hval j)) q26
        have q28 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q16) (dim V / 2 - 2 * ε) rfl
        have q29 := Sums.add _ q28 (Sums.div _ 2 (Sums.sub _ q18 q27))
        have q36 := fun (q30 : Probe) (q31 : NSA.Obj.El q30.obj → NSA.Obj.El (Tilt.Mat t)) (q32 : Plot q31) => have q33 := (Plot.app (@legal_probe _ κ C V _ _ qi1 qi2 qi3 q30) (lT q30) :); have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (fixed ℕ)) (hval i + 1) q30 :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j + 1) q30 :); (Plot.app (Plot.app (Plot.app q33 q32) q34) q35 :)
        have q37 := @legal_fun (NSA.Obj.El (Tilt.Mat t)) (fun x => Scale.R G) q4 q10 (instLawElInternalSpaceDyn (Tilt.Mat t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => probe T i_1 (hval i + 1) (hval j + 1)) q36
        have q38 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Mat t)) ravg (instSummatorRElReval q15) (fun i_1 => probe T i_1 (hval i + 1) (hval j + 1)) q37
        have q45 := fun (q39 : Probe) (q40 : NSA.Obj.El q39.obj → NSA.Obj.El (Tilt.Mat t)) (q41 : Plot q40) => have q42 := (Plot.app (@legal_probe _ κ C V _ _ qi1 qi2 qi3 q39) (lT q39) :); have q43 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (fixed ℕ)) (hval i) q39 :); have q44 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j + 1) q39 :); (Plot.app (Plot.app (Plot.app q42 q41) q43) q44 :)
        have q46 := @legal_fun (NSA.Obj.El (Tilt.Mat t)) (fun x => Scale.R G) q4 q10 (instLawElInternalSpaceDyn (Tilt.Mat t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => probe T i_1 (hval i) (hval j + 1)) q45
        have q47 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Mat t)) ravg (instSummatorRElReval q15) (fun i_1 => probe T i_1 (hval i) (hval j + 1)) q46
        let q53 := HFin (2 * Tilt.m t)
        have q56 := NSA.instAllLegalEl (fixed (Option ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2)))
        have q62 := fun (q48 : Probe) (q49 : NSA.Obj.El q48.obj → NSA.Obj.El (Tilt.Mat t)) (q50 : Plot q49) => have q51 := (Plot.app (@legal_probe _ κ C V _ _ qi1 qi2 qi3 q48) (lT q48) :); have q55 := (fun (q52 : NSA.Obj.El q48.obj) =>
          @toggle._proof_1 (HFin (Tilt.m t)) q53 i j (q49 q52) :); have q57 := (@legal_auto _ _ _ q56 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (HFin (Tilt.m t)) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q53 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty q53) (HFin (Tilt.m t))) j) i) q48 :); have q58 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Bool) q57 q50 :); have q59 := (@Plot.app _ _ _ _ _ _ _ _ q51 (fun i_1 =>
          toggle i j (q49 i_1)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q55 q58) :); have q60 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i + 1) q48 :); have q61 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ))
          (hval j + 1) q48 :); (Plot.app (Plot.app q59 q60) q61 :)
        have q63 := @legal_fun (NSA.Obj.El (Tilt.Mat t)) (fun x => Scale.R G) q4 q10 (instLawElInternalSpaceDyn (Tilt.Mat t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => probe T (toggle i j i_1) (hval i + 1)
          (hval j + 1)) q62
        have q64 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Mat t)) ravg (instSummatorRElReval q15) (fun i_1 => probe T (toggle i j i_1) (hval i + 1) (hval j + 1)) q63
        have q65 := Sums.add _ (Sums.sub _ q38 q47) (Sums.sub _ q64 q18)
        have q66 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q16 q17 _ (@instSupportSupp (Tilt.Mat t) q15)
        have q67 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q29 q65 True.intro q0))
    intro A
    exact s.shift A i j
  · unfold probe
    (suffices q0 : ∀ (i : NSA.Obj.El (Tilt.Mat t)), @LE.le (Scale.R G) _ (@ravg G (Tilt.Hand t Ω) probe._proof_1 probe._proof_2 (fun x => through (fan i (fun k => T (ieval x k)) (2 * Tilt.m t)) (Tilt.m t))) (ravg fun (x : NSA.Obj.El
       (Tilt.Hand t Ω)) => Sub.dim (Hom.image (fold V i) (Sub.pi fun (k : NSA.Obj.El (Tilt.Col t)) => T (ieval x k)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ qi2 qi3 qi4
        let q4 : (Space.{1}) := internalSpace Dyn
        have q9 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
        have q31 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q36 := Space.witness q4
        have q38 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Tilt.Mat t)) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Hand t Ω) q1 :);
          have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi3)) :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ q7 (fun
          (q8 : NSA.Obj.El q1.obj) => q9) (plot_proof (fun (q8 : NSA.Obj.El q1.obj) => q9)) :); have q12 := (fun (q11 : NSA.Obj.El q1.obj) => @instNonemptyElArr (Tilt.Col t) _ qi2 :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ q10 q12
          (plot_proof q12) :); have q35 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q1.obj)) (q16 : NSA.Obj.El q14.obj → NSA.Obj.El (Tilt.Hand t Ω)) (q17 : Plot q16) => have q18 := (Plot.app
          (@legal_ieval_const q14.obj q1.obj q15 q14) (plot_id q14) :); have q19 := (Plot.app (@legal_fan G κ C V t q14) (Plot.app (Plot.asLegal q3 q14) q18) :); have q29 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q14.obj))
          (q22 : NSA.Obj.El q20.obj → NSA.Obj.El (Tilt.Col t)) (q23 : Plot q22) => have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q20 :); have q25 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) Ω q20 :); have q26 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q20) q24) q25 :); have q27 := (Plot.app (@legal_ieval_const q20.obj q14.obj q21 q20) (plot_id q20) :); have q28 := (Plot.app q26 (Plot.app
          (Plot.asLegal q17 q20) q27) :); (Plot.app (lT q20) (Plot.app q28 q23) :) :); have q30 := (@plot_fun q14 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q4 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t))
          (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q16 i) k)) q29 :); have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (2 * Tilt.m t) q14 :); have q33 := (Plot.app (@legal_through G κ C V t q14) (Plot.app
          (Plot.app q19 q30) q32) :); have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Tilt.m t) q14 :); (Plot.app q33 q34 :) :); have q37 := (@plot_fun q1 (fun i => NSA.Obj.El (Tilt.Hand t Ω)) (fun i x => Scale.R G) q4 q36
          (fun i => instLawElInternalSpaceDyn (Tilt.Hand t Ω)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => through (fan (q2 i) (fun k => T (ieval x k)) (2 * Tilt.m t)) (Tilt.m t)) q35 :); (Plot.app q13 q37 :)
        have q39 := @instNonemptyElArr (Tilt.Col t) _ qi2
        have q40 := @legal_fun (NSA.Obj.El (Tilt.Mat t)) (fun x => Scale.R G) q4 q36 (instLawElInternalSpaceDyn (Tilt.Mat t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun x => through (fan i (fun k => T (ieval x k))
          (2 * Tilt.m t)) (Tilt.m t)) q38
        have q41 := @instHFiniteArr _ _ (instHFiniteHFin (Tilt.m t)) (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have q42 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) q41
        have q43 := @Tilt.instNonemptyElMat G t
        let q44 := HDist.measure (HDist.unif (Tilt.Mat t))
        have q45 := @HMeasure.slim_of_testable _ q44 qi4
        have q46 := @instModMassMeasure (Tilt.Mat t) G (HDist.unif (Tilt.Mat t))
        have q47 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Mat t)) ravg (instSummatorRElReval q44) (fun i => ravg fun x => through (fan i (fun k => T (ieval x k)) (2 * Tilt.m t)) (Tilt.m t)) q40
        have q96 := @Tilt.instSmallCol G t
        have q98 := fun (q48 : Probe) (q49 : NSA.Obj.El q48.obj → NSA.Obj.El (Tilt.Mat t)) (q50 : Plot q49) => have q51 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Hand t Ω) q48 :); have q53 := (plot_proof
          (fun (q52 : NSA.Obj.El q48.obj) => qi3) :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q48) q51) (fun (q52 : NSA.Obj.El q48.obj) => qi3) q53 :); have q56 := (plot_proof (fun (q55 : NSA.Obj.El q48.obj) =>
          q9) :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ q54 (fun (q55 : NSA.Obj.El q48.obj) => q9) q56 :); have q59 := (plot_proof (fun (q58 : NSA.Obj.El q48.obj) => q39) :); have q60 := (@Plot.app _ _ _ _ _ _ _ _ q57 (fun
          (q58 : NSA.Obj.El q48.obj) => q39) q59 :); have q95 := (fun (q61 : Probe) (q62 : NSA.Obj.El (Arr q61.obj q48.obj)) (q63 : NSA.Obj.El q61.obj → NSA.Obj.El (Tilt.Hand t Ω)) (q64 : Plot q63) => have q65 := (@legal_auto _ _ _
          (@Obj.instAllLegal G κ C) (Tilt.Goal t V) q61 :); have q66 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Tilt.Deck t V) q61 :); have q67 := (Plot.app (Plot.app (@Hom.legal_image G κ C q61) q66) q65 :);
          have q68 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q61 :); have q69 := (Plot.app (@legal_ieval_const q61.obj q48.obj q62 q61) (plot_id q61) :); have q70 := (Plot.app (Plot.app (@legal_fold G κ C t q61) q68) (Plot.app
          (Plot.asLegal q50 q61) q69) :); have q71 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q61 :); have q73 := (fun (q72 : NSA.Obj.El q61.obj) => @Tilt.instSmallCol G t :);
          have q74 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Sub.legal_pi G κ C q61) q71) q73 (plot_proof q73) :); have q80 := (fun (q75 : Probe) (q76 : NSA.Obj.El (Arr q75.obj q61.obj)) (q77 : NSA.Obj.El q75.obj → NSA.Obj.El (Tilt.Col t))
          (q78 : Plot q77) => @legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q75 :); have q81 := (@plot_fun q61 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => HX.Obj C) q4 (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
          (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => V) q80 :); have q91 := (fun (q82 : Probe) (q83 : NSA.Obj.El
          (Arr q82.obj q61.obj)) (q84 : NSA.Obj.El q82.obj → NSA.Obj.El (Tilt.Col t)) (q85 : Plot q84) => have q86 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q82 :); have q87 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q82 :); have q88 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q82) q86) q87 :); have q89 := (Plot.app (@legal_ieval_const q82.obj q61.obj q83 q82) (plot_id q82) :);
          have q90 := (Plot.app q88 (Plot.app (Plot.asLegal q64 q82) q89) :); (Plot.app (lT q82) (Plot.app q90 q85) :) :); have q92 := (@plot_fun q61 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q4 C.zoneSpace (fun i =>
          instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q63 i) k)) q91 :); have q93 := (Plot.app (Plot.app q67 q70) (Plot.app (Plot.app q74 q81) q92) :); (Plot.app (Plot.app
          (@Sub.legal_dim G κ C q61) q65) q93 :) :); have q97 := (@plot_fun q48 (fun i => NSA.Obj.El (Tilt.Hand t Ω)) (fun i x => Scale.R G) q4 q36 (fun i => instLawElInternalSpaceDyn (Tilt.Hand t Ω)) (fun i x =>
          Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => Sub.dim (Hom.image (fold V (q49 i)) (Sub.pi fun k => T (ieval x k)))) q95 :); (Plot.app q60 q97 :)
        have q99 := @legal_fun (NSA.Obj.El (Tilt.Mat t)) (fun x => Scale.R G) q4 q36 (instLawElInternalSpaceDyn (Tilt.Mat t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun x => Sub.dim (Hom.image (fold V i) (Sub.pi
          fun k => T (ieval x k)))) q98
        have q100 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Mat t)) ravg (instSummatorRElReval q44) (fun i => ravg fun x => Sub.dim (Hom.image (fold V i) (Sub.pi fun k => T (ieval x k)))) q99
        have q101 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q45 q46 _ (@instSupportSupp (Tilt.Mat t) q44)
        have q102 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q47 q100 True.intro q0)); intro A; 
                        (suffices q0 : ∀ (i : NSA.Obj.El (Tilt.Hand t Ω)), through (fan A (fun k => T (ieval i k)) (2 * Tilt.m t)) (Tilt.m t) ≤ Sub.dim (Hom.image (fold V A) (Sub.pi fun k => T (ieval i k))) from (by
                            set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 _ qi2 qi3 _
                            let q3 := Tilt.Hand t Ω
                            let q5 : (Space.{1}) := internalSpace Dyn
                            have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            have q23 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Mat t)) A q1 :); have q16 := (fun (q7 : Probe) (q8 : NSA.Obj.El
                              (Arr q7.obj q1.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El (Tilt.Col t)) (q10 : Plot q9) => have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q7 :);
                              have q12 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q7 :); have q13 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q7) q11) q12 :); have q14 := (Plot.app
                              (@legal_ieval_const q7.obj q1.obj q8 q7) (plot_id q7) :); have q15 := (Plot.app (Plot.app q13 (Plot.app (Plot.asLegal q4 q7) q14)) q10 :); (Plot.app (lT q7) q15 :) :); have q17 := (@plot_fun q1 (fun i =>
                              NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q5 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Sub.instLawZoneSpace) (fun i k => T (ieval (q2 i) k)) q16 :); have q18 := (Plot.app
                              (Plot.app (@legal_fan G κ C V t q1) q6) q17 :); have q20 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (2 * Tilt.m t) q1 :); have q21 := (Plot.app (@legal_through G κ C V t q1) (Plot.app q18 q20) :);
                              have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Tilt.m t) q1 :); (Plot.app q21 q22 :)
                            have q24 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 (Space.witness q5) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => through (fan A (fun k => T
                              (ieval i k)) (2 * Tilt.m t)) (Tilt.m t)) q23
                            have q25 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
                            have q26 := @instNonemptyElArr (Tilt.Col t) _ qi2
                            let q27 := HDist.measure (HDist.unif q3)
                            have q28 := @HMeasure.slim_of_testable _ q27 qi3
                            have q29 := @instModMassMeasure q3 G (HDist.unif q3)
                            have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q27) (fun i => through (fan A (fun k => T (ieval i k)) (2 * Tilt.m t)) (Tilt.m t)) q24
                            have q37 := @Hom.instAllLegal G κ C (Tilt.Deck t V) (Tilt.Goal t V)
                            have q62 := fun (q31 : Probe) (q32 : NSA.Obj.El q31.obj → NSA.Obj.El q3) (q33 : Plot q32) => have q34 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Tilt.Goal t V) q31 :); have q35 := (@legal_auto _ _ _
                              (@Obj.instAllLegal G κ C) (Tilt.Deck t V) q31 :); have q36 := (Plot.app (Plot.app (@Hom.legal_image G κ C q31) q35) q34 :); have q38 := (Plot.app q36 (@legal_auto _ _ _ q37 (fold V A) q31) :);
                              have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q31 :); have q41 := (fun (q40 : NSA.Obj.El q31.obj) => @Tilt.instSmallCol G t :);
                              have q42 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Sub.legal_pi G κ C q31) q39) q41 (plot_proof q41) :); have q48 := (fun (q43 : Probe) (q44 : NSA.Obj.El (Arr q43.obj q31.obj))
                              (q45 : NSA.Obj.El q43.obj → NSA.Obj.El (Tilt.Col t)) (q46 : Plot q45) => @legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q43 :); have q49 := (@plot_fun q31 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x =>
                              HX.Obj C) q5 (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x =>
                              instLawProdInternalSpaceDynZoneSpace) (fun i x => V) q48 :); have q59 := (fun (q50 : Probe) (q51 : NSA.Obj.El (Arr q50.obj q31.obj)) (q52 : NSA.Obj.El q50.obj → NSA.Obj.El (Tilt.Col t)) (q53 : Plot q52) =>
                              have q54 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q50 :); have q55 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q50 :); have q56 := (Plot.app
                              (Plot.app (@legal_ieval.{0, 0} q50) q54) q55 :); have q57 := (Plot.app (@legal_ieval_const q50.obj q31.obj q51 q50) (plot_id q50) :); have q58 := (Plot.app q56 (Plot.app (Plot.asLegal q33 q50) q57) :);
                              (Plot.app (lT q50) (Plot.app q58 q53) :) :); have q60 := (@plot_fun q31 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Obj.Sub V) q5 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x =>
                              Sub.instLawZoneSpace) (fun i k => T (ieval (q32 i) k)) q59 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q31) q34) (Plot.app q38 (Plot.app (Plot.app q42 q49) q60)) :)
                            have q63 := @Tilt.instSmallCol G t
                            have q64 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 (Space.witness q5) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (Hom.image (fold V A) (Sub.pi
                              fun k => T (ieval i k)))) q62
                            have q65 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q27) (fun i => Sub.dim (Hom.image (fold V A) (Sub.pi fun k => T (ieval i k)))) q64
                            have q66 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q28 q29 _ (@instSupportSupp q3 q27)
                            have q67 := @Scale.instIsStrictOrderedRingR G
                            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q30 q65 True.intro q0)); intro x
    rw [final_rank, fan_last A (by exact fun I => plot_fun fun J r x_1 a => Plot.app (lT J) (Plot.app (legal_ieval_const x J) a))]

theorem Tilt.dim_goal (t : Tilt G) (V : C.Obj) : (t.Goal V).dim = t.M * V.dim := by
  rw [Tilt.Goal, HX.Obj.dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) (fun _ : t.Row => V), Scale.sum_const,hcard_hFin]; rfl

theorem Tilt.count (t : Tilt G) : G.res (hcard t.Col) = 2*t.M := by
  unfold Tilt.Col Tilt.M
  rw [hcard_hFin]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (2 * m t)
   let q3 := Scale.res G q2
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 : (Hy ℝ) := hnatCast (m t)
   let q6 := Scale.res G q5
   let q7 := 2 * q6
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Tropic.Step.two q10
   let q12 := Scale.R.val q3
   let q13 := Scale.R.val q6
   let q14 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q13
   let q15 := Tropic.Op.sub q10 q12 q14
   let q16 := q5 - q13
   let q17 := hnatCast 2 * q5
   have q18 := Tropic.Op.aliasEq q10 q2 q17 (Cash.NSARules.nat_mul 2 (m t))
   have q19 := Tropic.Op.aliasEq q10 (hnatCast 2) 2 (@Cash.NSARules.nat_num _ Col._proof_1)
   have q20 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
   have q21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q20 rfl
   let q22 := Tropic.Step.one q10
   let q23 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
   have q24 := Tropic.X.NF.scale q10 q22 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q23 0 2 1 0 rfl (Tropic.Op.castRow q10 2) (Tropic.X.NF.one q10) q21
   have q25 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q20 rfl
   have q26 := Tropic.X.NF.scale q10 2 (hnatCast 2) q23 q23 0 1 0 0 rfl q19 q24 q25
   let q27 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
   have q28 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q27
   have q29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q28 rfl
   let q30 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q27
   let q31 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q27
   have q32 := Tropic.X.NF.mul q10 (hnatCast 2) q5 q17 q23 q30 q31 rfl q26 (Tropic.X.NF.atom q10 q5) q29
   have q33 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q28 rfl
   have q34 := Tropic.X.NF.scale q10 q17 q2 q31 q31 0 1 0 0 rfl q18 q32 q33
   have q35 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q31
   let q36 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q12 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
   have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q38 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q37 q35
   have q39 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q2 q12) q34 (Tropic.X.NF.atom q10 q12) q38
   let q41 := q2 - q12
   have q43 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q22 q16) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q5) (@mod_m G t))
   have q45 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q27 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q47 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q28 rfl
   let q51 : (Tropic.Basis q10) := { base := 7, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q16) (Tropic.fork q10 1 (fun h => q22) fun h => q15)) (Tropic.fork q10 3 (fun h => q41) (Tropic.fork q10 4 (fun h => q2) fun h => q5)) }
   have q60 := fun (q42 : ¬Tropic.Cmp q10 (Scale.v G) q2 q22) => have q50 := (fun (q44 : Tropic.Good q10 false false q5) => have q46 := (Tropic.X.D.good q10 true q2 true q5 q30 (Tropic.X.NF.atom q10 q5)
     (Tropic.Step.of_zero q10 q5 true q44) :); have q48 := (Tropic.X.D.scale q10 true q2 true 2 0 q30 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q27) q46 q47 :); have q49 := (Tropic.Step.sign_zero q10 q2 (trop_hnatCast
     (2 * m t)) (Tropic.X.D.doneNeg _ _ _ _ _ q48 q34 q45) :); (Tropic.Step.cmp_z _ _ _ _ q42 q49 :) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q51 5 q5 7 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q22 7 rfl rfl)
     (@mod_m G t) q50 (Tropic.Mag.rootMark q10 (Scale.v G)) :); have q57 := (fun (q53 : ¬Tropic.Cmp q10 q11 q2 q5) => have q54 := (Tropic.X.D.small q10 false q2 false q5 q30 (Tropic.X.NF.atom q10 q5) q53 :);
     have q55 := (Tropic.X.D.scale q10 false q2 false 2 0 q30 q31 q54 q29 :); (Tropic.Step.cmp_z _ _ _ _ q42 (Tropic.X.D.donePos q10 false q2 q31 q55 q34) :) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q51 4 q2 7 rfl rfl) _ _ (Tropic.spot_intro q10 q51 5 q5 7 rfl rfl) (byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q10 (Scale.v G)) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q10 _ 1 q22 7 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 4 q2 7 rfl rfl) q42 (Tropic.Step.cmp_z _ _ _ _ q43) _ (Tropic.Mag.plus _ _ _ _ q52 _ q58) (@Tropic.checked q10 q51 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :)
   have q61 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (byContradiction q60)
   have q62 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q22 q41) (@Iff.refl _) q61
   have q66 := Tropic.X.G.sub q10 (XRTrop.residue G) q12 q14 q15 (XRTrop.val G q3) (XRTrop.val G q7) (Tropic.Op.subRow q10 q12 q14)
   have q72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q27 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q73 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10))
   have q74 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q37 q72 q73
   have q76 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q30
   let q77 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
   have q78 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q79 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q78 q76
   have q80 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q5 q13) (Tropic.X.NF.atom q10 q5) (Tropic.X.NF.atom q10 q13) q79
   have q82 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q77
   have q83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q82 (@Eq.refl Bool true)
   let q84 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q77
   have q85 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q84 q31
   have q86 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q83 q29 q85
   let q87 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q36
   have q88 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) q87
   have q89 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q45 q88
   have q90 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q84 q87
   have q91 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q89 q90
   have q93 := Tropic.Op.scaleMul q10 2 q13 q14 1 2 rfl (Tropic.Op.castRow q10 2)
   have q94 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q82 rfl
   have q95 := Tropic.X.NF.scale q10 q13 q14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q77) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q77) 0 2 1 0 (@Eq.refl Bool true) q93 (Tropic.X.NF.atom q10 q13) q94
   have q96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q77 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q97 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q87
   have q98 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q10) q84 q87 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q77) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) q87 q96 q97
   have q99 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q12 q14) (Tropic.X.NF.atom q10 q12) q95 q98
   have q104 := fun (q1 : ¬q3 = q7) => have q65 := (fun (q63 : Tropic.Good q10 false false q15) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q7) (@Iff.mpr _ _ (Tropic.Op.eqSub q10 q12 q14) q63)) :); have q67 := (Tropic.X.G.lower _ _ _ q66
     (@Eq.refl Bool true) q65 :); have q68 := (@Tropic.Mag.weak.{0} q10 q51 (Scale.v G) (Scale.v G) q22 (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q10 q51 1 q22 7 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.spot_intro q10 q51 2 q15 7 rfl rfl) q67 (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.rootMark q10 (Scale.v G)) :); have q71 := (fun (q40 : Tropic.Cmp q10 q11 q15 q41) => have q69 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q51 2 q15 7 rfl rfl) _ _ (Tropic.spot_intro q10 q51 3 q41 7 rfl rfl) q40 q65 (Tropic.Mag.twoMark q10 (Scale.v G)) :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 3 q41 7 rfl rfl) _ _
     (@Tropic.spot_intro q10 _ 1 q22 7 rfl rfl) q62 (Tropic.Step.cmp_link _ _ _ _ q40 q65) _ (Tropic.Mag.plus _ _ _ _ q68 _ q69) (@Tropic.checked q10 q51 _ 7 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q70 :) :);
     have q75 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q39 q71) q74 :); have q101 := (fun (q8 : ¬Tropic.Cmp q10 q11 q15 q16) => have q81 := (Tropic.X.D.small q10 false q15 false q16 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q77) q30) q80 q8 :); have q92 := (Tropic.X.D.plus _ _ _ _ _ _ q75 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q81 q86) q91 :); have q100 := (@Iff.mpr
     (q12 = Scale.R.val q7) (Tropic.Good q10 false false q15) (Tropic.Op.eqSub q10 q12 q14) (Tropic.X.D.donePos _ _ _ _ q92 q99) :); (q1 (Iff.mpr (@RTrop.eq G q3 q7) q100) :) :); have q102 := (Tropic.Step.cmp_link _ _ _ _
     (byContradiction q101) q65 :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q5)
     (@mod_m G t))) q102 _ (@Tropic.Mag.plus q10 q51 _ _ q68 _ (@Tropic.Mag.weak q10 q51 _ q11 q15 _ (Tropic.spot_intro q10 q51 2 q15 7 rfl rfl) q16 _ (@Tropic.spot_intro q10 q51 0 q16 7 rfl rfl) (byContradiction q101) q65
     (Tropic.Mag.twoMark q10 (Scale.v G)))) (@Tropic.checked q10 q51 _ 7 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q103 :)
   exact byContradiction q104)

variable {W : C.Obj}

/-- Kernel + cokernel loss on input U. -/
def cost (f : V ⟶ₕ W) (U : V.Sub) :=
  (U.dim - (f.image U).dim) + (W.dim - (f.image U).dim)

theorem legal_cost : Legal (@cost G κ C) := by unfold cost; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Scale.legal_add J_3)
                                                 (Plot.app (Plot.app (Scale.legal_sub J_3) (Plot.app (Plot.app (Sub.legal_dim J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3)
                                                 (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) a_3)) (Plot.app (Plot.app (Sub.legal_dim J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                 (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                 (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                 (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)))) (Plot.app (Plot.app (Scale.legal_sub J_3)
  (Plot.app (legal_dim J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Sub.legal_dim J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
  (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)))
theorem cost_nonneg (f : V ⟶ₕ W) (U : V.Sub) : 0 ≤ cost f U :=
  add_nonneg (sub_nonneg.mpr (f.dim_image_le U)) (sub_nonneg.mpr (Sub.dim_le _))

omit [Testable t.Mat] in
theorem input_dim (T : Ω → V.Sub) (lT : Legal T) :
    ravg (fun x : t.Hand Ω => (Sub.pi fun k => T (x k)).dim)
      = 2*t.M * ravg (fun x => (T x).dim) := by
  simp_rw [fun x : t.Hand Ω => Sub.dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) (hU := by exact fun I => plot_fun fun J r x_1 a => Plot.app (lT J) (Plot.app (legal_ieval_const x J) a)) (fun k => T (x k))]
  rw [← t.count, ← Scale.sum_const]
  (suffices q0 : ∀ (i : NSA.Obj.El (Tilt.Col t)), (ravg fun (i_1 : NSA.Obj.El (Tilt.Hand t Ω)) => Sub.dim (T (ieval i_1 i))) = ravg fun (x : NSA.Obj.El Ω) => Sub.dim (T x) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ qi2 qi3
      let q2 := Tilt.Hand t Ω
      let q6 : (Space.{1}) := internalSpace Dyn
      let q10 := Space.witness q6
      have q12 := @Tilt.instSmallCol G t
      have q13 := @Scale.small_hFinite _ _ q12
      let q14 := HMeasure.count (HFinset.univ (Tilt.Col t))
      have q15 := @testable_sub _ (HFinset.pred (HFinset.univ (Tilt.Col t))) (@Scale.Small.testable _ _ q12)
      have q16 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q15
      have q17 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q12)
      have q19 := fun (q1 : NSA.Obj.El q2) => have q9 := (fun (q3 : Probe) (q4 : NSA.Obj.El q3.obj → NSA.Obj.El (Tilt.Col t)) (q5 : Plot q4) => have q7 := (Plot.app (@Sub.legal_dim G κ C q3) (@legal_auto _ _ _
        (@Obj.instAllLegal G κ C) V q3) :); have q8 := (Plot.app (@legal_ieval_const (Tilt.Col t) Ω q1 q3) q5 :); (Plot.app q7 (Plot.app (lT q3) q8) :) :); have q11 := (@legal_fun (NSA.Obj.El (Tilt.Col t)) (fun x => Scale.R G) q6 q10
        (instLawElInternalSpaceDyn (Tilt.Col t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (T (ieval q1 i))) q9 :);
        (@Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Col t)) Scale.sum (instSummatorRElReval q14) (fun i => Sub.dim (T (ieval q1 i))) q11 :)
      have q36 := fun (q20 : Probe) (q21 : NSA.Obj.El q20.obj → NSA.Obj.El q2) (q22 : Plot q21) => have q34 := (fun (q23 : Probe) (q24 : NSA.Obj.El (Arr q23.obj q20.obj)) (q25 : NSA.Obj.El q23.obj → NSA.Obj.El (Tilt.Col t))
        (q26 : Plot q25) => have q27 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q23 :); have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Tilt.Col t) q23 :); have q29 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q23 :); have q30 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q23) q28) q29 :); have q31 := (Plot.app (@legal_ieval_const q23.obj q20.obj q24 q23) (plot_id q23) :);
        have q32 := (Plot.app q30 (Plot.app (Plot.asLegal q22 q23) q31) :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q23) q27) (Plot.app (lT q23) (Plot.app q32 q26)) :) :);
        (@plot_fun q20 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Scale.R G) q6 q10 (fun i => instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Sub.dim (T (ieval
           (q21 i) i_1))) q34 :)
      have q37 := @legal_fun (NSA.Obj.El q2) (fun x => NSA.Obj.El (Tilt.Col t) → Scale.R G) q6 (Space.hom q6 q10) (instLawElInternalSpaceDyn q2) (fun x => instLawForallHom) (fun i i_1 => Sub.dim (T (ieval i i_1))) q36
      have q38 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
      have q39 := @instNonemptyElArr (Tilt.Col t) _ qi2
      have q40 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif q2)) qi3
      have q41 := @instModMassMeasure q2 G (HDist.unif q2)
      have q42 := @Sums.exchange _ _ _ _ _ _ ravg (instExchangeRElRevalOfSlimSupport q14 (HDist.measure (HDist.unif q2))) _ _ q19 q37
      have q47 := fun (q43 : Probe) (q44 : NSA.Obj.El q43.obj → NSA.Obj.El (Tilt.Col t)) (q45 : Plot q44) => @legal_auto _ _ _ (Scale.instAllLegalR G) (ravg fun x => Sub.dim (T x)) q43
      have q48 := @legal_fun (NSA.Obj.El (Tilt.Col t)) (fun x => Scale.R G) q6 q10 (instLawElInternalSpaceDyn (Tilt.Col t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun x => Sub.dim (T x)) q47
      have q49 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Col t)) Scale.sum (instSummatorRElReval q14) (fun i => ravg fun x => Sub.dim (T x)) q48
      have q50 := @instSupportCount (Tilt.Col t) (HFinset.univ (Tilt.Col t))
      have q51 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q16 q17 _ q50
      have q52 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q42 q49 True.intro q0))
  intro i
  exact ravg_coord i (fun x => (T x).dim) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (lT J) a))

set_option maxRecDepth 100000 in
theorem Stable.cost_bound {T : Ω → V.Sub} {ε} (s : Stable T ε) :
    ravg (fun A : t.Mat => ravg (fun x : t.Hand Ω =>
      cost (fold V A) (Sub.pi fun k => T (x k)))) ≤ 8*t.B*V.dim + 10*t.M*ε := by
  have lT : Legal T := s.leg
  unfold cost
  refine Eq.mpr
           (id
             (congrFun'
               (congrArg LE.le
                 (Eq.trans
                   (Eq.trans
                     (ravg.congr_simp
                       (fun A =>
                         ravg fun x =>
                           Sub.dim (Sub.pi fun k => T (ieval x k)) -
                               Sub.dim (Hom.image (fold V A) (Sub.pi fun k => T (ieval x k))) +
                             (dim (Tilt.Goal t V) -
                               Sub.dim (Hom.image (fold V A) (Sub.pi fun k => T (ieval x k)))))
                       (fun A =>
                         ((ravg fun i => Sub.dim (Sub.pi fun k => T (ieval i k))) -
                             ravg fun i => Sub.dim (Hom.image (fold V A) (Sub.pi fun k => T (ieval i k)))) +
                           (Tilt.M t * dim V -
                             ravg fun i => Sub.dim (Hom.image (fold V A) (Sub.pi fun k => T (ieval i k)))))
                       (funext fun A =>
                         Eq.trans
                           (Eq.trans
                             (ravg.congr_simp
                               (fun x =>
                                 Sub.dim (Sub.pi fun k => T (ieval x k)) -
                                     Sub.dim (Hom.image (fold V A) (Sub.pi fun k => T (ieval x k))) +
                                   (dim (Tilt.Goal t V) -
                                     Sub.dim (Hom.image (fold V A) (Sub.pi fun k => T (ieval x k)))))
                               (fun x =>
                                 Sub.dim (Sub.pi fun k => T (ieval x k)) -
                                     Sub.dim (Hom.image (fold V A) (Sub.pi fun k => T (ieval x k))) +
                                   (Tilt.M t * dim V -
                                     Sub.dim (Hom.image (fold V A) (Sub.pi fun k => T (ieval x k)))))
                               (funext fun x =>
                                 congrArg
                                   (HAdd.hAdd
                                     (Sub.dim (Sub.pi fun k => T (ieval x k)) -
                                       Sub.dim (Hom.image (fold V A) (Sub.pi fun k => T (ieval x k)))))
                                   (congrFun' (congrArg HSub.hSub (Tilt.dim_goal t V))
                                     (Sub.dim (Hom.image (fold V A) (Sub.pi fun k => T (ieval x k)))))))
                             (ravg_add
                               (fun I =>
                                 plot_fun fun J r x a =>
                                   Plot.app
                                     (Plot.app (Scale.legal_sub J)
                                       (Plot.app (Plot.app (Sub.legal_dim J) (legal_auto (Tilt.Deck t V) J))
                                         (Plot.app
                                           (Plot.app
                                             (Plot.app
                                               (Plot.app (Sub.legal_pi J) (legal_auto (Tilt.Col t) J))
                                               (plot_proof fun i => Tilt.instSmallCol t))
                                             (plot_fun fun J_1 r x a => legal_auto V J_1))
                                           (plot_fun fun J_1 r x_1 a_1 =>
                                             Plot.app (lT J_1)
                                               (Plot.app
                                                 (Plot.app
                                                   (Plot.app
                                                     (Plot.app (legal_ieval J_1)
                                                       (legal_auto (Tilt.Col t) J_1))
                                                     (legal_auto Ω J_1))
                                                   (Plot.app (Plot.asLegal a J_1)
                                                     (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                                                 a_1)))))
                                     (Plot.app (Plot.app (Sub.legal_dim J) (legal_auto (Tilt.Goal t V) J))
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app
                                             (Plot.app (Hom.legal_image J) (legal_auto (Tilt.Deck t V) J))
                                             (legal_auto (Tilt.Goal t V) J))
                                           (legal_auto (fold V A) J))
                                         (Plot.app
                                           (Plot.app
                                             (Plot.app
                                               (Plot.app (Sub.legal_pi J) (legal_auto (Tilt.Col t) J))
                                               (plot_proof fun i => Tilt.instSmallCol t))
                                             (plot_fun fun J_1 r x a => legal_auto V J_1))
                                           (plot_fun fun J_1 r x_1 a_1 =>
                                             Plot.app (lT J_1)
                                               (Plot.app
                                                 (Plot.app
                                                   (Plot.app
                                                     (Plot.app (legal_ieval J_1)
                                                       (legal_auto (Tilt.Col t) J_1))
                                                     (legal_auto Ω J_1))
                                                   (Plot.app (Plot.asLegal a J_1)
                                                     (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                                                 a_1))))))
                               fun I =>
                               plot_fun fun J r x a =>
                                 Plot.app (Plot.app (Scale.legal_sub J) (legal_auto (Tilt.M t * dim V) J))
                                   (Plot.app (Plot.app (Sub.legal_dim J) (legal_auto (Tilt.Goal t V) J))
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app (Hom.legal_image J) (legal_auto (Tilt.Deck t V) J))
                                           (legal_auto (Tilt.Goal t V) J))
                                         (legal_auto (fold V A) J))
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app (Plot.app (Sub.legal_pi J) (legal_auto (Tilt.Col t) J))
                                             (plot_proof fun i => Tilt.instSmallCol t))
                                           (plot_fun fun J_1 r x a => legal_auto V J_1))
                                         (plot_fun fun J_1 r x_1 a_1 =>
                                           Plot.app (lT J_1)
                                             (Plot.app
                                               (Plot.app
                                                 (Plot.app
                                                   (Plot.app (legal_ieval J_1) (legal_auto (Tilt.Col t) J_1))
                                                   (legal_auto Ω J_1))
                                                 (Plot.app (Plot.asLegal a J_1)
                                                   (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                                               a_1)))))))
                           (congr
                             (congrArg HAdd.hAdd
                               (ravg_sub
                                 (fun I =>
                                   plot_fun fun J r x a =>
                                     Plot.app (Plot.app (Sub.legal_dim J) (legal_auto (Tilt.Deck t V) J))
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app (Plot.app (Sub.legal_pi J) (legal_auto (Tilt.Col t) J))
                                             (plot_proof fun i => Tilt.instSmallCol t))
                                           (plot_fun fun J_1 r x a => legal_auto V J_1))
                                         (plot_fun fun J_1 r x_1 a_1 =>
                                           Plot.app (lT J_1)
                                             (Plot.app
                                               (Plot.app
                                                 (Plot.app
                                                   (Plot.app (legal_ieval J_1) (legal_auto (Tilt.Col t) J_1))
                                                   (legal_auto Ω J_1))
                                                 (Plot.app (Plot.asLegal a J_1)
                                                   (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                                               a_1))))
                                 fun I =>
                                 plot_fun fun J r x a =>
                                   Plot.app (Plot.app (Sub.legal_dim J) (legal_auto (Tilt.Goal t V) J))
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app (Hom.legal_image J) (legal_auto (Tilt.Deck t V) J))
                                           (legal_auto (Tilt.Goal t V) J))
                                         (legal_auto (fold V A) J))
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app (Plot.app (Sub.legal_pi J) (legal_auto (Tilt.Col t) J))
                                             (plot_proof fun i => Tilt.instSmallCol t))
                                           (plot_fun fun J_1 r x a => legal_auto V J_1))
                                         (plot_fun fun J_1 r x_1 a_1 =>
                                           Plot.app (lT J_1)
                                             (Plot.app
                                               (Plot.app
                                                 (Plot.app
                                                   (Plot.app (legal_ieval J_1) (legal_auto (Tilt.Col t) J_1))
                                                   (legal_auto Ω J_1))
                                                 (Plot.app (Plot.asLegal a J_1)
                                                   (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                                               a_1))))))
                             (Eq.trans
                               (ravg_sub (fun I => plot_fun fun J r x a => legal_auto (Tilt.M t * dim V) J)
                                 fun I =>
                                 plot_fun fun J r x a =>
                                   Plot.app (Plot.app (Sub.legal_dim J) (legal_auto (Tilt.Goal t V) J))
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app (Hom.legal_image J) (legal_auto (Tilt.Deck t V) J))
                                           (legal_auto (Tilt.Goal t V) J))
                                         (legal_auto (fold V A) J))
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app (Plot.app (Sub.legal_pi J) (legal_auto (Tilt.Col t) J))
                                             (plot_proof fun i => Tilt.instSmallCol t))
                                           (plot_fun fun J_1 r x a => legal_auto V J_1))
                                         (plot_fun fun J_1 r x_1 a_1 =>
                                           Plot.app (lT J_1)
                                             (Plot.app
                                               (Plot.app
                                                 (Plot.app
                                                   (Plot.app (legal_ieval J_1) (legal_auto (Tilt.Col t) J_1))
                                                   (legal_auto Ω J_1))
                                                 (Plot.app (Plot.asLegal a J_1)
                                                   (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                                               a_1)))))
                               (congrFun' (congrArg HSub.hSub (ravg_const (Tilt.M t * dim V)))
                                 (ravg fun i =>
                                   Sub.dim (Hom.image (fold V A) (Sub.pi fun k => T (ieval i k)))))))))
                     (ravg_add
                       (fun I =>
                         plot_fun fun J r x a =>
                           Plot.app
                             (Plot.app (Scale.legal_sub J)
                               (legal_auto (ravg fun i => Sub.dim (Sub.pi fun k => T (ieval i k))) J))
                             (Plot.app
                               (Plot.app
                                 (Plot.app
                                   (Plot.app (Plot.app (legal_ravg J) (legal_auto (Tilt.Hand t Ω) J))
                                     (plot_proof fun i => ‹Testable (Tilt.Hand t Ω)›))
                                   (plot_proof fun i => instHFiniteArr))
                                 (plot_proof fun i => instNonemptyElArr))
                               (plot_fun fun J_1 r x_1 a_1 =>
                                 Plot.app (Plot.app (Sub.legal_dim J_1) (legal_auto (Tilt.Goal t V) J_1))
                                   (Plot.app
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app (Hom.legal_image J_1) (legal_auto (Tilt.Deck t V) J_1))
                                         (legal_auto (Tilt.Goal t V) J_1))
                                       (Plot.app (Plot.app (legal_fold J_1) (legal_auto V J_1))
                                         (Plot.app (Plot.asLegal a J_1)
                                           (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app (Sub.legal_pi J_1) (legal_auto (Tilt.Col t) J_1))
                                           (plot_proof fun i => Tilt.instSmallCol t))
                                         (plot_fun fun J r x a => legal_auto V J))
                                       (plot_fun fun J r x a =>
                                         Plot.app (lT J)
                                           (Plot.app
                                             (Plot.app
                                               (Plot.app
                                                 (Plot.app (legal_ieval J) (legal_auto (Tilt.Col t) J))
                                                 (legal_auto Ω J))
                                               (Plot.app (Plot.asLegal a_1 J)
                                                 (Plot.app (legal_ieval_const r J) (plot_id J))))
                                             a)))))))
                       fun I =>
                       plot_fun fun J r x a =>
                         Plot.app (Plot.app (Scale.legal_sub J) (legal_auto (Tilt.M t * dim V) J))
                           (Plot.app
                             (Plot.app
                               (Plot.app
                                 (Plot.app (Plot.app (legal_ravg J) (legal_auto (Tilt.Hand t Ω) J))
                                   (plot_proof fun i => ‹Testable (Tilt.Hand t Ω)›))
                                 (plot_proof fun i => instHFiniteArr))
                               (plot_proof fun i => instNonemptyElArr))
                             (plot_fun fun J_1 r x_1 a_1 =>
                               Plot.app (Plot.app (Sub.legal_dim J_1) (legal_auto (Tilt.Goal t V) J_1))
                                 (Plot.app
                                   (Plot.app
                                     (Plot.app
                                       (Plot.app (Hom.legal_image J_1) (legal_auto (Tilt.Deck t V) J_1))
                                       (legal_auto (Tilt.Goal t V) J_1))
                                     (Plot.app (Plot.app (legal_fold J_1) (legal_auto V J_1))
                                       (Plot.app (Plot.asLegal a J_1)
                                         (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
                                   (Plot.app
                                     (Plot.app
                                       (Plot.app (Plot.app (Sub.legal_pi J_1) (legal_auto (Tilt.Col t) J_1))
                                         (plot_proof fun i => Tilt.instSmallCol t))
                                       (plot_fun fun J r x a => legal_auto V J))
                                     (plot_fun fun J r x a =>
                                       Plot.app (lT J)
                                         (Plot.app
                                           (Plot.app
                                             (Plot.app (Plot.app (legal_ieval J) (legal_auto (Tilt.Col t) J))
                                               (legal_auto Ω J))
                                             (Plot.app (Plot.asLegal a_1 J)
                                               (Plot.app (legal_ieval_const r J) (plot_id J))))
                                           a))))))))
                   (congr
                     (congrArg HAdd.hAdd
                       (Eq.trans
                         (ravg_sub
                           (fun I =>
                             plot_fun fun J r x a =>
                               legal_auto (ravg fun i => Sub.dim (Sub.pi fun k => T (ieval i k))) J)
                           fun I =>
                           plot_fun fun J r x a =>
                             Plot.app
                               (Plot.app
                                 (Plot.app
                                   (Plot.app (Plot.app (legal_ravg J) (legal_auto (Tilt.Hand t Ω) J))
                                     (plot_proof fun i => ‹Testable (Tilt.Hand t Ω)›))
                                   (plot_proof fun i => instHFiniteArr))
                                 (plot_proof fun i => instNonemptyElArr))
                               (plot_fun fun J_1 r x_1 a_1 =>
                                 Plot.app (Plot.app (Sub.legal_dim J_1) (legal_auto (Tilt.Goal t V) J_1))
                                   (Plot.app
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app (Hom.legal_image J_1) (legal_auto (Tilt.Deck t V) J_1))
                                         (legal_auto (Tilt.Goal t V) J_1))
                                       (Plot.app (Plot.app (legal_fold J_1) (legal_auto V J_1))
                                         (Plot.app (Plot.asLegal a J_1)
                                           (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app (Sub.legal_pi J_1) (legal_auto (Tilt.Col t) J_1))
                                           (plot_proof fun i => Tilt.instSmallCol t))
                                         (plot_fun fun J r x a => legal_auto V J))
                                       (plot_fun fun J r x a =>
                                         Plot.app (lT J)
                                           (Plot.app
                                             (Plot.app
                                               (Plot.app
                                                 (Plot.app (legal_ieval J) (legal_auto (Tilt.Col t) J))
                                                 (legal_auto Ω J))
                                               (Plot.app (Plot.asLegal a_1 J)
                                                 (Plot.app (legal_ieval_const r J) (plot_id J))))
                                             a))))))
                         (congrFun'
                           (congrArg HSub.hSub
                             (ravg_const (ravg fun i => Sub.dim (Sub.pi fun k => T (ieval i k)))))
                           (ravg fun i =>
                             ravg fun i_1 =>
                               Sub.dim (Hom.image (fold V i) (Sub.pi fun k => T (ieval i_1 k)))))))
                     (Eq.trans
                       (ravg_sub (fun I => plot_fun fun J r x a => legal_auto (Tilt.M t * dim V) J) fun I =>
                         plot_fun fun J r x a =>
                           Plot.app
                             (Plot.app
                               (Plot.app
                                 (Plot.app (Plot.app (legal_ravg J) (legal_auto (Tilt.Hand t Ω) J))
                                   (plot_proof fun i => ‹Testable (Tilt.Hand t Ω)›))
                                 (plot_proof fun i => instHFiniteArr))
                               (plot_proof fun i => instNonemptyElArr))
                             (plot_fun fun J_1 r x_1 a_1 =>
                               Plot.app (Plot.app (Sub.legal_dim J_1) (legal_auto (Tilt.Goal t V) J_1))
                                 (Plot.app
                                   (Plot.app
                                     (Plot.app
                                       (Plot.app (Hom.legal_image J_1) (legal_auto (Tilt.Deck t V) J_1))
                                       (legal_auto (Tilt.Goal t V) J_1))
                                     (Plot.app (Plot.app (legal_fold J_1) (legal_auto V J_1))
                                       (Plot.app (Plot.asLegal a J_1)
                                         (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
                                   (Plot.app
                                     (Plot.app
                                       (Plot.app (Plot.app (Sub.legal_pi J_1) (legal_auto (Tilt.Col t) J_1))
                                         (plot_proof fun i => Tilt.instSmallCol t))
                                       (plot_fun fun J r x a => legal_auto V J))
                                     (plot_fun fun J r x a =>
                                       Plot.app (lT J)
                                         (Plot.app
                                           (Plot.app
                                             (Plot.app (Plot.app (legal_ieval J) (legal_auto (Tilt.Col t) J))
                                               (legal_auto Ω J))
                                             (Plot.app (Plot.asLegal a_1 J)
                                               (Plot.app (legal_ieval_const r J) (plot_id J))))
                                           a))))))
                       (congrFun' (congrArg HSub.hSub (ravg_const (Tilt.M t * dim V)))
                         (ravg fun i =>
                           ravg fun i_1 =>
                             Sub.dim (Hom.image (fold V i) (Sub.pi fun k => T (ieval i_1 k)))))))))
               (8 * Tilt.B t * dim V + 10 * Tilt.M t * ε)))
           (?_ :
             ((ravg fun i => Sub.dim (Sub.pi fun k => T (ieval i k))) -
                   ravg fun i =>
                     ravg fun i_1 => Sub.dim (Hom.image (fold V i) (Sub.pi fun k => T (ieval i_1 k)))) +
                 (Tilt.M t * dim V -
                   ravg fun i =>
                     ravg fun i_1 => Sub.dim (Hom.image (fold V i) (Sub.pi fun k => T (ieval i_1 k)))) ≤
               8 * Tilt.B t * dim V + 10 * Tilt.M t * ε)
  rw [input_dim T lT]
  linarith only [s.rank (t := t),mul_le_mul_of_nonneg_left s.upper t.M_pos.le]

end OAI.NumberTheory.RankCircuits.XTR.Dither
