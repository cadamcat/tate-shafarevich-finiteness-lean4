-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Dither.Send

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {t : Tilt G}

variable {Ω : NSA.Obj.{0}}

abbrev Half (Ω : NSA.Obj.{0}) := Coin ×ᵢ Ω
abbrev Draw (Ω : NSA.Obj.{0}) := Half Ω ×ᵢ Ω

def src (y : Half Ω) : Prop := ifst y = std true
theorem legal_src : Legal (src (Ω := Ω)) := by unfold src; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto Coin J)) (Transfer.Prog.plot_read
                                                 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
                                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                 (GermKit.U.standard Type) Transfer.Prog.empty Coin) Ω) J) a))) (legal_auto (std true) J)

/-- Draw L/D cut for source/pad. -/
def deal (L D : Ω → V.Sub) (z : Draw Ω) : V.Sub :=
  if src (ifst z) then L (isnd z) else D (isnd (ifst z))

theorem legal_deal : Legal (deal (Ω := Ω) (V := V)) := by unfold deal; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_ite (Plot.app (legal_src J_2) (Transfer.Prog.plot_read
                                                            ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                                                            (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                            (GermKit.U.standard Type) Transfer.Prog.empty (Half Ω)) Ω) J_2) a_2))) (Plot.app (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                            (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
                                                            (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                            (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Half Ω)) Ω) J_2) a_2))) (Plot.app (Plot.app
  (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty Coin) Ω) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty (ProdObj Coin Ω)) Ω) J_2) a_2)))))

def zip {I J K : NSA.Obj.{0}}
    (y : I ⟶ᵢ J) (x : I ⟶ᵢ K) : I ⟶ᵢ (J ×ᵢ K) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% ρ.1).2))) (fun ρ =>
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ i => ((delta% (delta% ρ.1).2) i, (delta% ρ.2) i)) (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% ρ.1).2)) (Arr I K) (Transfer.Prog.push
    ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) (Arr I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) K) y) x) (Arr I (ProdObj J K)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q32 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q4 q6 q5 :);
         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q31 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage y q10) =>
         have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q29 := (fun (q12 : ShelfModel.Sample → Type)
         (q13 : Rep q9.stage K q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ q12 q14 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q28 := (fun
         (q17 : Reidx q9.stage) (q18 : (i : ShelfModel.Sample) → q2 (q9.run (q17.run i)) → q12 (q17.run i)) (q19 : Rep q17.stage x q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
         (q9.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q9) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q4 (q9.run (q17.run i))) q20
         (Rep.reidx (Rep.reidx q5 q9) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ (fun i => q12 (q17.run i)) q21 (Rep.reidx q13 q17) :); have q23 := (Transfer.Prog.models_push _
         (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) _ y _ (fun i => q10 (q17.run i)) q22 (Rep.reidx q11 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr I K) _ x _ q18 q23 q19 :);
         have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj J K) _ (fun i => q4 (q9.run (q17.run i)) × q12 (q17.run i)) q20 (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ _ _ _ _ K _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q5 q9) q17)) (Rep.reidx q13 q17))) :);
         have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (@Transfer.Prog.fits q17.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) × (ρ.1.1.1.2 → ρ.1.2))
         (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 × ρ.1.1.2) (fun ρ i => (ρ.1.2 i, ρ.2 i)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr I K) (Transfer.Prog.push
         ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) K) y) x) (Arr I (ProdObj J K)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2
         (q9.run (q17.run i))⟩, q4 (q9.run (q17.run i))⟩, q12 (q17.run i)⟩, q10 (q17.run i)⟩, q18 i⟩) q24 q26 :); (Transfer.doneBase q17.stage _ q27 :) :); (Transfer.discharge _ _ (Arr I K) _ _ q16 q28 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q29 :) :); (Transfer.discharge _ _ (Arr I J) _ _ q8 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q32 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q34 :)
       exact Transfer.doneClose _ _ q36))

theorem zip_eq {I J K : NSA.Obj.{0}}
    (y : I ⟶ᵢ J) (x : I ⟶ᵢ K) (i : I) : zip y x i = ipair (y i) (x i) := by (suffices q0 : ∀ {J K I : Type} (y : I → J) (x : I → K) (i : I), (fun i => (y i, x i)) i = (y i, x i) from (by
                                                                                set_option backward.isDefEq.respectTransparency false in
                                                                                let q4 := GermKit.U.standard Type
                                                                                let q24 := ProdObj J K
                                                                                have q65 := fun (q30 : ShelfModel.Stage) => have q63 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q30 I q31) => have q35 := (Transfer.Prog.models_push _
                                                                                  (fun ρ => Type) q4 _ I _ q31 (@Transfer.Prog.models_empty q30) q32 :); have q61 := (fun (q33 : ShelfModel.Sample → Type) (q34 : Rep q30 J q33) =>
                                                                                  have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q33 q35 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :);
                                                                                  have q60 := (fun (q38 : Reidx q30) (q39 : (i : ShelfModel.Sample) → q31 (q38.run i) → q33 (q38.run i)) (q40 : Rep q38.stage y q39) =>
                                                                                  have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q31 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q32 q38) :);
                                                                                  have q58 := (fun (q41 : ShelfModel.Sample → Type) (q42 : Rep q38.stage K q41) => have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  Type) q4 _ K _ q41 q43 q42 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q57 := (fun (q46 : Reidx q38.stage)
                                                                                  (q47 : (i : ShelfModel.Sample) → q31 (q38.run (q46.run i)) → q41 (q46.run i)) (q48 : Rep q46.stage x q47) => have q49 := (Transfer.Prog.models_push _
                                                                                  (fun ρ => Type) q4 _ I _ (fun i => q31 (q38.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx q32 q38) q46) :);
                                                                                  have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q33 (q38.run (q46.run i))) q49 (Rep.reidx (Rep.reidx q34 q38) q46) :);
                                                                                  have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q41 (q46.run i)) q50 (Rep.reidx q42 q46) :);
                                                                                  have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) _ y _ (fun i => q39 (q46.run i)) q51 (Rep.reidx q40 q46) :);
                                                                                  have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr I K) _ x _ q47 q52 q48 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  Type) q4 _ q24 _ (fun i => q33 (q38.run (q46.run i)) × q41 (q46.run i)) q49 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                                  (@Transfer.Prog.models_push _ _ _ q4 _ K _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q46.stage) (Rep.reidx
                                                                                  (Rep.reidx q34 q38) q46)) (Rep.reidx q42 q46))) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :);
                                                                                  have q56 := (@Transfer.Prog.fits q46.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) × (ρ.1.1.1.2 → ρ.1.2)) (fun ρ =>
                                                                                  ρ.1.1.1.1.2 → ρ.1.1.1.2 × ρ.1.1.2) (fun ρ i => (ρ.1.2 i, ρ.2 i)) (Transfer.Prog.push
                                                                                  ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr I K) (Transfer.Prog.push
                                                                                  ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                                  Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J) K) y) x)
                                                                                  (Arr I q24) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q31 (q38.run (q46.run i))⟩, q33 (q38.run (q46.run i))⟩, q41 (q46.run i)⟩, q39 (q46.run i)⟩, q47 i⟩) q53 q55 :);
                                                                                  (Transfer.doneBase q46.stage _ q56 :) :); (Transfer.discharge _ _ (Arr I K) _ _ q45 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38.stage
                                                                                  (Type 1) Type) q58 :) :); (Transfer.discharge _ _ (Arr I J) _ _ q37 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30
                                                                                  (Type 1) Type) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 1) Type) q63 :)
                                                                                let q77 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) K
                                                                                have q101 := fun (q1 : ShelfModel.Stage) => have q99 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q97 := (fun
                                                                                  (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 K q5) => have q95 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 I q7) =>
                                                                                  have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  Type) q4 _ J _ q2 q9 q3 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q94 := (fun (q12 : Reidx q1)
                                                                                  (q13 : (i : ShelfModel.Sample) → q7 (q12.run i) → q2 (q12.run i)) (q14 : Rep q12.stage y q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  Type) q4 _ I _ (fun i => q7 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q8 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  Type) q4 _ K _ (fun i => q5 (q12.run i)) q15 (Rep.reidx q6 q12) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :);
                                                                                  have q93 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → q7 (q12.run (q18.run i)) → q5 (q12.run (q18.run i))) (q20 : Rep q18.stage x q19) =>
                                                                                  have q91 := (fun (q21 : Reidx q18.stage) (q22 : (i : ShelfModel.Sample) → q7 (q12.run (q18.run (q21.run i)))) (q23 : Rep q21.stage i q22) =>
                                                                                  have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q7 (q12.run (q18.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage)
                                                                                  (Rep.reidx (Rep.reidx (Rep.reidx q8 q12) q18) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q12.run (q18.run
                                                                                  (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q21) :); have q27 := (Transfer.Prog.models_push _
                                                                                  (fun ρ => Type) q4 _ K _ (fun i => q5 (q12.run (q18.run (q21.run i)))) q26 (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q18) q21) :);
                                                                                  have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => q2
                                                                                  (q12.run (q18.run (q21.run i))) × q5 (q12.run (q18.run (q21.run i)))) q25 q28 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i =>
                                                                                  q2 (q12.run (q18.run (q21.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q21) :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  Type) q4 _ K _ (fun i => q5 (q12.run (q18.run (q21.run i)))) q66 (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q18) q21) :);
                                                                                  have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) _ y _ (fun i => q13 (q18.run (q21.run i))) q67 (Rep.reidx
                                                                                  (Rep.reidx q14 q18) q21) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Arr I K) _ x _ (fun i => q19 (q21.run i)) q68
                                                                                  (Rep.reidx q20 q21) :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q65) _ q69 :); have q71 := (@Transfer.Prog.models_push q21.stage
                                                                                  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I q24) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) q24) (zip y x) (fun i => ⟨⟨PUnit.unit, q7 (q12.run (q18.run (q21.run i)))⟩, q2
                                                                                  (q12.run (q18.run (q21.run i))) × q5 (q12.run (q18.run (q21.run i)))⟩) (fun i i_1 => (q13 (q18.run (q21.run i)) i_1, q19 (q21.run i) i_1)) q29 q70 :);
                                                                                  have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q22 q71 q23 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q24
                                                                                  (zip y x) i) _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ y _ (fun i => q13 (q18.run (q21.run i))) q66 (Rep.reidx
                                                                                  (Rep.reidx q14 q18) q21) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q22 q74 q23 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                  (@ieval._proof_1 I J y i) _ q75 :); have q78 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) J q77 (ieval y i)
                                                                                  (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q18.run (q21.run i)))⟩, q5 (q12.run (q18.run (q21.run i)))⟩) (fun i => q13 (q18.run (q21.run i)) (q22 i)) q27 q76 :);
                                                                                  have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q5 (q12.run (q18.run (q21.run i)))) q25 (Rep.reidx (Rep.reidx
                                                                                  (Rep.reidx q6 q12) q18) q21) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I K) _ x _ (fun i => q19 (q21.run i)) q79
                                                                                  (Rep.reidx q20 q21) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q22 q80 q23 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                  (@ieval._proof_1 I K x i) _ q81 :); have q83 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) K
                                                                                  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) J q77 (ieval y i)) (ieval x i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run
                                                                                  (q21.run i)))⟩, q5 (q12.run (q18.run (q21.run i)))⟩, q13 (q18.run (q21.run i)) (q22 i)⟩) (fun i => q19 (q21.run i) (q22 i)) q78 q82 :);
                                                                                  have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 J K (ieval y i) (ieval x i)) _ q83 :); have q85 := (Transfer.tr_eq _ _ (ieval (zip y x) i)
                                                                                  (ipair (ieval y i) (ieval x i)) _ _ q73 q84 :); have q89 := (fun (q86 : ShelfModel.Sample) => let q87 := (q12.run (q18.run (q21.run q86)) :); (@q0 (q2 q87)
                                                                                  (q5 q87) (q7 q87) (q13 (q18.run (q21.run q86))) (q19 (q21.run q86)) (q22 q86) :) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q85 q89) :) :);
                                                                                  (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q8 q12) q18) q91 :) :); (Transfer.discharge _ _ (Arr I K) _ _ q17 q93 :) :); (Transfer.discharge _ _
                                                                                  (Arr I J) _ _ q11 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                  (@Transfer.tr_std q1 (Type 1) Type) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q99 :)
                                                                                exact Transfer.doneClose _ _ q101); clear I J K y x i; intro J K I y x i); rfl

theorem ravg_coin (f : Coin → G.R) (l : Legal f) :
    ravg f = (f (std true) + f (std false))/2 := by
  let s (x : Coin) : Coin := Transfer.Prog.read ((_ : PUnit.{1}) × Bool) (fun ρ => Bool) (fun ρ => !(delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Bool) Coin Transfer.Prog.empty x) Coin (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Bool) Coin _ x _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Bool) (fun ρ => !ρ.2) _ Coin _ q4 (@Transfer.tr_std q1 Type Bool) :); (Transfer.doneBase q1 _ q5 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q6 :)
                                  exact Transfer.doneClose _ _ q8))
  have ls : Legal s := by unfold s; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × Bool) (fun ρ => Bool) (fun ρ => !ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Bool)
    (legal_auto Transfer.Prog.empty J) a)
  have b : Function.Bijective s := by
    apply Function.Involutive.bijective
    intro x; unfold s; (suffices q0 : ∀ (x : Bool), (!!x) = x from (by
                           set_option backward.isDefEq.respectTransparency false in
                           have q14 := fun (q7 : ShelfModel.Stage) => have q12 := (fun (q8 : ShelfModel.Sample → Bool) (q9 : Rep q7 x q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Bool) Coin _ x _ q8
                             (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => Bool) (fun ρ => !ρ.2) _ Coin _ q10 (@Transfer.tr_std q7 Type Bool) :); (Transfer.doneBase q7 _ q11 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Bool) q12 :)
                           have q15 := Transfer.doneClose _ _ q14
                           let q16 := Transfer.Prog.read ((_ : PUnit.{1}) × Bool) (fun ρ => Bool) (fun ρ => !ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Bool) Coin Transfer.Prog.empty x) Coin q15
                           have q21 := fun (q4 : ShelfModel.Stage) => have q19 := (fun (q5 : ShelfModel.Sample → Bool) (q6 : Rep q4 q16 q5) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Bool) Coin _ q16 _ q5
                             (@Transfer.Prog.models_empty q4) q6 :); have q18 := (Transfer.Prog.fits _ (fun ρ => Bool) (fun ρ => !ρ.2) _ Coin _ q17 (@Transfer.tr_std q4 Type Bool) :); (Transfer.doneBase q4 _ q18 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Bool) q19 :)
                           have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 x q2) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Bool) Coin _ x _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Bool) Coin _ q16 _ (fun i => !q2 i) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q22) :);
                             have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q23 :); have q26 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q24 q3) (fun (q25 : ShelfModel.Sample) => q0 (q2 q25)) :);
                             (Transfer.doneBase q1 _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q27 :)
                           exact Transfer.doneClose _ _ q29); clear x; intro x); simp
  suffices (ravg (fun x => f (s x)) + ravg f)/2 = (f (std true) + f (std false))/2 by
    rw [ravg_reindex s ls b l] at this
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instHFiniteFixedOfFinite _ Bool.instFinite
     have q3 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 := (f (std true) + f (std false)) / 2
     have q6 := @Scale.instIsStrictOrderedRingR G
     let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
     let q8 := Tropic.Op.sub q7 (ravg f) q5
     let q9 := ravg f + ravg f
     let q10 := q9 / 2
     let q11 := Tropic.Op.sub q7 q10 q5
     let q12 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q5) fun h => ravg f)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q10) fun h => q11)) }
     have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q5 23 rfl rfl) _ _ (Tropic.spot_intro q7 q12 2 (ravg f) 23 rfl rfl) (Tropic.Op.subRow q7 (ravg f) q5)
     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 2 (ravg f) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q12 2 (ravg f) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q12 3 q9 23 rfl rfl) rfl
     have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q13 2) _ q14
     have q16 := Tropic.Op.flipMul q7 q9 (Tropic.Op.inv q7 2) q10 (Tropic.Op.divRow q7 q9 2)
     have q17 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
     have q18 := Tropic.Lin.rscale q7 q12 q10 (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q7 q12 4 q10 23 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q7 q12 3 q9 23 rfl rfl) 2 1
       (Tropic.Op.scaleMul _ _ _ _ _ _ q16 q17)
     have q19 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q11 _ (@Tropic.spot_intro q7 q12 5 q11 23 rfl rfl) q5 _ (Tropic.spot_intro q7 q12 1 q5 23 rfl rfl) q10 _
       (Tropic.spot_intro q7 q12 4 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q5))) 2
     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
     have q21 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q20)
     have q22 := @Iff.mp _ (Tropic.Good q7 false false q11) (Tropic.Op.eqSub q7 q10 q5) this
     have q23 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q12 5 q11 23 rfl rfl) q22
     have q24 := Tropic.Lin.times q7 q12 false q8 (Tropic.Pack.spot (Nat.pow 23 5)) q23 2
     have q28 := fun (q1 : ¬ravg f = q5) => have q26 := (fun (q25 : Tropic.Good q7 false false q8) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q7 _ q5) q25) :);
       (Tropic.Lin.finish q7 q12 false q8 false (Tropic.Pack.spot (Nat.pow 23 0)) (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 2)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 23 3)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) 2)))
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2)) (Tropic.Lin.plus _ _ _ _ _ q21 _ q24) 1 (@Tropic.checked q7 q12 _ 23 rfl rfl) q26 :)
     exact byContradiction q28)
  (suffices q0 : ∀ (i : NSA.Obj.El Coin), (f (s i) + f i) / 2 = (f (std true) + f (std false)) / 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Coin) (q3 : Plot q2) => Plot.app (l q1) (Plot.app (ls q1) q3)
      have q5 := @legal_fun (NSA.Obj.El Coin) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Coin) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f (s i)) q4
      have q6 := @instHFiniteFixedOfFinite _ Bool.instFinite
      have q7 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      let q8 := HDist.measure (HDist.unif Coin)
      have q9 := @Scale.instSmallFixedOfFinite ⊥ _ Bool.instFinite
      have q10 := @HMeasure.slim_of_testable _ q8 (@Scale.instTestableOfSmallBot _ q9)
      have q11 := @instModMassMeasure Coin G (HDist.unif Coin)
      have q12 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Coin) ravg (instSummatorRElReval q8) (fun i => f (s i)) q5
      have q16 := fun (q13 : Probe) (q14 : NSA.Obj.El q13.obj → NSA.Obj.El Coin) (q15 : Plot q14) => Plot.app (l q13) q15
      have q17 := @legal_fun (NSA.Obj.El Coin) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Coin) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i) q16
      have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Coin) ravg (instSummatorRElReval q8) (fun i => f i) q17
      have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q20 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q10 q11 _ (@instSupportSupp Coin q8)
      have q21 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.div _ 2 (Sums.add _ q12 q18)) (@Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q10) _ rfl) True.intro q0))
  intro x
  rcases (show x = std true ∧ s x = std false ∨ x = std false ∧ s x = std true by
          unfold s; (suffices q0 : ∀ (x : Bool), x = true ∧ (!x) = false ∨ x = false ∧ (!x) = true from (by
                        set_option backward.isDefEq.respectTransparency false in
                        have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Bool) (q7 : Rep q5 x q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Bool) Coin _ x _ q6
                          (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => Bool) (fun ρ => !ρ.2) _ Coin _ q8 (@Transfer.tr_std q5 Type Bool) :); (Transfer.doneBase q5 _ q9 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Bool) q10 :)
                        have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 x q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 Bool true) :);
                          have q13 := (Transfer.Prog.models_push _ (fun ρ => Bool) Coin _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :);
                          have q15 := (Transfer.tr_eq _ _ _ _ _ _ q14 (@Transfer.tr_std q1 Bool false) :); have q16 := (Transfer.tr_or _ _ _ _ (Transfer.tr_and _ _ _ _ q4 q15) (@Transfer.tr_and q1 _ _ _ _ (@Transfer.tr_eq q1 _ _ x _ q2 _ q3
                          (@Transfer.tr_std q1 Bool false)) (@Transfer.tr_eq q1 _ _ _ _ _ _ q14 (@Transfer.tr_std q1 Bool true))) :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 (q2 q17)) :);
                          (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q19 :)
                        exact Transfer.doneClose _ _ q21); clear x; intro x); cases x <;> simp)
    with ⟨h,g⟩|⟨h,g⟩ <;> rw [g,h]
  ring

section
variable [HFinite Ω] [Testable Ω] [Nonempty Ω]

theorem deal_mean (L D : Ω → V.Sub) (f : V.Sub → G.R)
    (lL : Legal L) (lD : Legal D) (lf : Legal f) :
    ravg (fun z => f (deal L D z)) =
      ravg (fun x => f (L x) + f (D x)) /2 := by
  rw [ravg_prod (by exact fun I => plot_fun fun J r x a => Plot.app (lf J) (Plot.app (Plot.app (Plot.app (legal_deal J) (lL J)) (lD J)) a)), ravg_prod
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto Ω J)) (plot_proof fun i => ‹Testable Ω›)) (plot_proof fun i => ‹HFinite Ω›)) (plot_proof fun i => ‹Nonempty
          (NSA.Obj.El Ω)›)) (plot_fun fun J_1 r x_1 a_1 => Plot.app (lf J_1) (Plot.app (Plot.app (Plot.app (legal_deal J_1) (lL J_1)) (lD J_1)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2)
    (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2)
    (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Half Ω)) Ω) J_1) (Plot.app
    (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1))))), ravg_coin _
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto Ω J)) (plot_proof fun i => ‹Testable Ω›)) (plot_proof fun i => ‹HFinite Ω›)) (plot_proof fun i => ‹Nonempty
          (NSA.Obj.El Ω)›)) (plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto Ω J_1)) (plot_proof fun i => ‹Testable Ω›)) (plot_proof fun i => ‹HFinite Ω›)) (plot_proof fun i =>
    ‹Nonempty (NSA.Obj.El Ω)›)) (plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (lf J_2) (Plot.app (Plot.app (Plot.app (legal_deal J_2) (lL J_2)) (lD J_2)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2)
    (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2)
    (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Half Ω)) Ω) J_2) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Coin) Ω) J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
    (legal_ieval_const r_1 J_2)
    (plot_id J_2)))))) a_2))))))]
  have h : std false ≠ std true := by (suffices q0 : ¬false = true from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have q1 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                          have q2 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                          have q3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q2)
                                          exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0))); decide
  simp [deal,src,h]
  (suffices q0 : ∀ (i : NSA.Obj.El Ω), f (L i) + f (D i) = f (L i) + f (D i) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      have q4 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Ω) (q3 : Plot q2) => Plot.app (lf q1) (Plot.app (lL q1) q3)
      let q5 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q6 := @legal_fun (NSA.Obj.El Ω) (fun x => Scale.R G) (internalSpace Dyn) q5 (instLawElInternalSpaceDyn Ω) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f (L i)) q4
      let q7 := HDist.measure (HDist.unif Ω)
      have q8 := @HMeasure.slim_of_testable _ q7 qi2
      have q9 := @instModMassMeasure Ω G (HDist.unif Ω)
      have q10 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Ω) ravg (instSummatorRElReval q7) (fun i => f (L i)) q6
      have q14 := fun (q11 : Probe) (q12 : NSA.Obj.El q11.obj → NSA.Obj.El Ω) (q13 : Plot q12) => Plot.app (lf q11) (Plot.app (lD q11) q13)
      have q15 := @legal_fun (NSA.Obj.El Ω) (fun x => Scale.R G) (internalSpace Dyn) q5 (instLawElInternalSpaceDyn Ω) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f (D i)) q14
      have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Ω) ravg (instSummatorRElReval q7) (fun i => f (D i)) q15
      have q22 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El Ω) (q19 : Plot q18) => have q20 := (Plot.app (@Scale.legal_add G q17) (Plot.app (lf q17) (Plot.app (lL q17) q19)) :); (Plot.app q20 (Plot.app (lf q17) (Plot.app
        (lD q17) q19)) :)
      have q23 := @legal_fun (NSA.Obj.El Ω) (fun x => Scale.R G) (internalSpace Dyn) q5 (instLawElInternalSpaceDyn Ω) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f (L i) + f (D i)) q22
      have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Ω) ravg (instSummatorRElReval q7) (fun i => f (L i) + f (D i)) q23
      have q25 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q8 q9 _ (@instSupportSupp Ω q7)
      have q26 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.add _ q10 q16) q24 True.intro q0)); intro; ring

theorem stable_deal {L D : Ω → V.Sub} (lL : Legal L) (lD : Legal D) (ε : G.R)
    (m : V.dim/2 - ε ≤ ravg (fun x => (L x).dim + (D x).dim) /2)
    (b : ∀ Z, ravg (fun x => (L x ⊓ Z).dim + (D x ⊓ Z).dim) /2 ≤ Z.dim/2 + ε) :
    Stable (deal L D) ε := by
  refine ⟨by exact fun I => Plot.app (Plot.app (legal_deal I) (lL I)) (lD I),?_,fun Z => ?_⟩
  · rwa [deal_mean L D Sub.dim lL lD (by exact fun I => Plot.app (Sub.legal_dim I) (legal_auto V I))]
  · rw [deal_mean L D (fun A => (A ⊓ Z).dim) lL lD (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J)) a) (legal_auto Z J)))]
    exact b Z
end

/-- Source/pad labels and pad randomness. -/
abbrev Tilt.Key (t : Tilt G) (Ω : NSA.Obj.{0}) := t.Hand (Half Ω)

def joinDeal (y : t.Key Ω) (L D : Ω → V.Sub) (x : t.Hand Ω) : (t.Deck V).Sub :=
  Sub.pi fun i => if src (y i) then L (x i) else D (isnd (y i))

theorem legal_join : Legal (joinDeal (t := t) (Ω := Ω) (V := V)) := by
  unfold joinDeal; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_pi J_3) (legal_auto (Tilt.Col t) J_3))
    (plot_proof fun i => Tilt.instSmallCol t)) (plot_fun fun J r x a => legal_auto V J)) (plot_fun fun J_4 r_3 x_4 a_4 => plot_ite (Plot.app (legal_src J_4) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_4) (legal_auto
    (Tilt.Col t) J_4)) (legal_auto (Half Ω) J_4)) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
    (plot_id J_4))))))) a_4)) (Plot.app (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Plot.app
    (Plot.app (legal_ieval J_4) (legal_auto (Tilt.Col t) J_4)) (legal_auto Ω J_4)) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a_4)) (Plot.app (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
    (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Coin) Ω) J_4) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_4) (legal_auto (Tilt.Col t) J_4)) (legal_auto (Half Ω) J_4)) (Plot.app (Plot.asLegal a J_4) (Plot.app
    (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) a_4)))))

variable (S P : Ω → V.Sector)
abbrev hi (F : Ω → V.Sector) (x : Ω) := (F x).hi
abbrev lo (F : Ω → V.Sector) (x : Ω) := (F x).lo

/-- Sum of costs for high-source/low-pad and low-source/high-pad. -/
def damage (A : t.Mat) (y : t.Key Ω) (x : t.Hand Ω) :=
  cost (fold V A) (joinDeal y (hi S) (lo P) x) +
  cost (fold V A) (joinDeal y (lo S) (hi P) x)

theorem legal_hi : Legal (hi (Ω := Ω) (V := V)) := by unfold hi; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Sector.legal_hi J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.asLegal a J_1)
  (Plot.app (legal_ieval_const r J_1) (plot_id J_1))) a_1)
theorem legal_lo : Legal (lo (Ω := Ω) (V := V)) := by unfold lo; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Sector.legal_lo J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.asLegal a J_1)
  (Plot.app (legal_ieval_const r J_1) (plot_id J_1))) a_1)
theorem legal_damage : Legal (damage (t := t) (Ω := Ω) (V := V)) := by unfold damage; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun
                                                                         fun J_4 r_3 x_4 a_4 => Plot.app (Plot.app (Scale.legal_add J_4) (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J_4) (legal_auto (Tilt.Deck t V) J_4)) (legal_auto
                                                                         (Tilt.Goal t V) J_4)) (Plot.app (Plot.app (legal_fold J_4) (legal_auto V J_4)) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                                         (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_join J_4) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app
                                                                         (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (legal_hi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                                         (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (legal_lo J_4) (Plot.app
                                                                         (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) a_4)))
                                                                         (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J_4) (legal_auto (Tilt.Deck t V) J_4)) (legal_auto (Tilt.Goal t V) J_4)) (Plot.app (Plot.app (legal_fold J_4)
  (legal_auto V J_4)) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_join J_4) (Plot.app (Plot.asLegal a_3 J_4)
  (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (legal_lo J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (legal_hi J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4))))))) a_4))

def copies (y : t.Key Ω) : G.R :=
  Scale.sum fun i => if src (y i) then 1 else 0

def invert {I : NSA.Obj.{0}} (y : I ⟶ᵢ Half Ω) : I ⟶ᵢ Half Ω :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → Bool × (delta% ρ.2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Bool × (delta% (delta% ρ.1).2)) (fun ρ i =>
    (!(delta% ((delta% ρ.2) i).1), (delta% ((delta% ρ.2) i).2))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2) → Bool × (delta% ρ.2)) (Arr I (Half Ω)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) Ω) y) (Arr I (Half Ω)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q30 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Coin _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
         have q28 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q26 := (fun
         (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 Ω q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Ω _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :);
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Half Ω) _ (fun i => Bool × q4 i) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q24 := (fun
         (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) → Bool × q4 (q12.run i)) (q14 : Rep q12.stage y q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
         (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Ω _ (fun i => q4 (q12.run i)) q15 (Rep.reidx q5 q12) :);
         have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool × ρ.2) (Arr I (Half Ω)) _ y _ q13 q16 q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Coin _ (fun i => Bool)
         (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage Type Bool) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Ω _ (fun i => q4 (q12.run i)) q18 (Rep.reidx q5 q12) :);
         have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Half Ω) _ (fun i => Bool × q4 (q12.run i)) q15 q20 :);
         have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (@Transfer.Prog.fits q12.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool × ρ.2)) (fun ρ => ρ.1.1.2 → Bool × ρ.1.2)
         (fun ρ i => (!(ρ.2 i).1, (ρ.2 i).2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Bool × ρ.2) (Arr I (Half Ω)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) Ω) y) (Arr I (Half Ω)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run i)⟩, q4 (q12.run i)⟩, q13 i⟩) q17 q22 :);
         (Transfer.doneBase q12.stage _ q23 :) :); (Transfer.discharge _ _ (Arr I (Half Ω)) _ _ q11 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q26 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q28 :)
       exact Transfer.doneClose _ _ q30))

theorem invert_bij : Function.Bijective (invert : t.Key Ω → _) := by
  apply Function.Involutive.bijective
  intro y; (suffices q0 : ∀ (capture : ℕ) {Ω : Type} (y : Fin (Nat.cast (nat_lit 2) * capture) → Bool × Ω), (fun (i : Fin (Nat.cast (nat_lit 2) * capture)) => (!((fun (i : Fin (Nat.cast (nat_lit 2) * capture)) =>
              (!(y i).1, (y i).2)) i).1, ((fun (i : Fin (Nat.cast (nat_lit 2) * capture)) => (!(y i).1, (y i).2)) i).2)) = y from (by
               set_option backward.isDefEq.respectTransparency false in
               let q6 := GermKit.U.standard Type
               let q19 := Arr (Tilt.Col t) (Half Ω)
               let q42 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty (Tilt.Col t)) Ω
               have q49 := fun (q20 : ShelfModel.Stage) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Coin _ (fun i => Bool) (@Transfer.Prog.models_empty q20) (@Transfer.tr_std q20 Type Bool) :); have q47 := (fun
                 (q21 : ShelfModel.Sample → Type) (q22 : Rep q20 (Tilt.Col t) q21) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ q21 (@Transfer.Prog.models_empty q20) q22 :); have q45 := (fun
                 (q23 : ShelfModel.Sample → Type) (q24 : Rep q20 Ω q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ q23 q26 q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :);
                 have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Half Ω) _ (fun i => Bool × q23 i) q25 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q44 := (fun (q31 : Reidx q20)
                 (q32 : (i : ShelfModel.Sample) → q21 (q31.run i) → Bool × q23 (q31.run i)) (q33 : Rep q31.stage (invert y) q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ (fun i => q21 (q31.run i))
                 (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q22 q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ (fun i => q23 (q31.run i)) q34 (Rep.reidx q24 q31) :);
                 have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool × ρ.2) q19 _ (invert y) _ q32 q35 q33 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Coin _ (fun i => Bool)
                 (@Transfer.Prog.models_empty q31.stage) (@Transfer.tr_std q31.stage Type Bool) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ (fun i => q23 (q31.run i)) q37 (Rep.reidx q24 q31) :);
                 have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Half Ω) _ (fun i => Bool × q23 (q31.run i)) q34 q39 :);
                 have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q43 := (@Transfer.Prog.fits q31.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool × ρ.2)) (fun ρ => ρ.1.1.2 → Bool × ρ.1.2)
                 (fun ρ i => (!(ρ.2 i).1, (ρ.2 i).2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Bool × ρ.2) q19 q42 (invert y)) q19 (fun i => ⟨⟨⟨PUnit.unit, q21 (q31.run i)⟩, q23
                 (q31.run i)⟩, q32 i⟩) q36 q41 :); (Transfer.doneBase q31.stage _ q43 :) :); (Transfer.discharge _ _ q19 _ _ q30 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) Type) q45 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) Type) q47 :)
               have q83 := fun (q55 : ShelfModel.Stage) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Coin _ (fun i => Bool) (@Transfer.Prog.models_empty q55) (@Transfer.tr_std q55 Type Bool) :); have q81 := (fun
                 (q56 : ShelfModel.Sample → Type) (q57 : Rep q55 (Tilt.Col t) q56) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ q56 (@Transfer.Prog.models_empty q55) q57 :); have q79 := (fun
                 (q58 : ShelfModel.Sample → Type) (q59 : Rep q55 Ω q58) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ q58 q61 q59 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q62 :);
                 have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Half Ω) _ (fun i => Bool × q58 i) q60 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q64 :); have q78 := (fun (q66 : Reidx q55)
                 (q67 : (i : ShelfModel.Sample) → q56 (q66.run i) → Bool × q58 (q66.run i)) (q68 : Rep q66.stage y q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ (fun i => q56 (q66.run i))
                 (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q57 q66) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ (fun i => q58 (q66.run i)) q69 (Rep.reidx q59 q66) :);
                 have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool × ρ.2) q19 _ y _ q67 q70 q68 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Coin _ (fun i => Bool) (@Transfer.Prog.models_empty q66.stage)
                 (@Transfer.tr_std q66.stage Type Bool) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ (fun i => q58 (q66.run i)) q72 (Rep.reidx q59 q66) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ =>
                 ρ.1.2 × ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Half Ω) _ (fun i => Bool × q58 (q66.run i)) q69 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q75 :);
                 have q77 := (@Transfer.Prog.fits q66.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool × ρ.2)) (fun ρ => ρ.1.1.2 → Bool × ρ.1.2) (fun ρ i => (!(ρ.2 i).1, (ρ.2 i).2)) (Transfer.Prog.push
                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Bool × ρ.2) q19 q42 y) q19 (fun i => ⟨⟨⟨PUnit.unit, q56 (q66.run i)⟩, q58 (q66.run i)⟩, q67 i⟩) q71 q76 :); (Transfer.doneBase q66.stage _ q77 :) :);
                 (Transfer.discharge _ _ q19 _ _ q65 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type 1) Type) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type 1) Type) q81 :)
               have q97 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Coin _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q95 := (fun
                 (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Tilt.m t) q2) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2
                 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * Tilt.m t) _ (fun i =>
                 Nat.cast 2 * q2 i) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ (fun i => Fin
                 (Nat.cast 2 * q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q93 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 Ω q4) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ q4 q11 q5 :);
                 have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Half Ω) _ (fun i => Bool × q4 i) q10 q13 :);
                 have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q92 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q2 (q16.run i)) → Bool × q4 (q16.run i))
                 (q18 : Rep q16.stage y q17) => have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
                 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ _ q2 q3 q16)) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * Tilt.m t) _ (fun i =>
                 Nat.cast 2 * q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) q50 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
                 (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q2 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ (fun i => q4 (q16.run i)) q53
                 (Rep.reidx q5 q16) :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q83) _ (@Transfer.Prog.models_push _ _ _ q19 q42 y _ q17 q54 q18) :); have q85 := (@Transfer.Prog.models_push q16.stage
                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Bool × ρ.2) q19 q42 (invert y) (fun i => ⟨⟨PUnit.unit, Fin (Nat.cast 2 * q2 (q16.run i))⟩, q4 (q16.run i)⟩) (fun i i_1 => (!(q17 i i_1).1, (q17 i i_1).2)) q54 q84 :);
                 have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q85 :); have q87 := (Transfer.tr_eq _ _ (invert (invert y)) _ _ _ q86 q18 :); have q90 := (fun (q88 : ShelfModel.Sample) => @q0 (q2 (q16.run q88))
                 (q4 (q16.run q88)) (q17 q88) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q87 q90) :) :); (Transfer.discharge _ _ q19 _ _ q15 q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                 (Type 1) Type) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q95 :)
               exact Transfer.doneClose _ _ q97); clear Ω invert_bij y; intro capture Ω y); funext; simp

theorem copies_add_invert (y : t.Key Ω) :
    copies y + copies (invert y) = 2*t.M := by
  rw [← t.count]
  unfold copies
  (suffices q0 : ∀ (i : NSA.Obj.El (Tilt.Col t)), @Eq (Scale.R G) ((if src (ieval y i) then 1 else 0) + if src (ieval (invert y) i) then 1 else 0) 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Tilt.Col t)) (q3 : Plot q2) => have q4 := (Plot.app (@legal_ieval_const (Tilt.Col t) (Half Ω) y q1) q3 :);
        (plot_ite (Plot.app (@legal_src Ω q1) q4) (@legal_auto _ _ _ (Scale.instAllLegalR G) 1 q1) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q1) :)
      have q7 := @legal_fun (NSA.Obj.El (Tilt.Col t)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Tilt.Col t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => if src
        (ieval y i) then 1 else 0) q6
      have q8 := @Tilt.instSmallCol G t
      have q9 := @Scale.small_hFinite _ _ q8
      have q10 := @testable_sub _ (HFinset.pred (HFinset.univ (Tilt.Col t))) (@Scale.Small.testable _ _ q8)
      have q11 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q10
      have q12 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q8)
      have q13 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Col t)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Tilt.Col t)))) (fun i => if src (ieval y i) then 1 else 0) q7
      have q19 := fun (q14 : Probe) (q15 : NSA.Obj.El q14.obj → NSA.Obj.El (Tilt.Col t)) (q16 : Plot q15) => have q17 := (@legal_ieval_const (Tilt.Col t) (Half Ω) (invert y) q14 :);
        (plot_ite (Plot.app (@legal_src Ω q14) (Plot.app q17 q16)) (@legal_auto _ _ _ (Scale.instAllLegalR G) 1 q14) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q14) :)
      have q20 := @legal_fun (NSA.Obj.El (Tilt.Col t)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Tilt.Col t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => if src
        (ieval (invert y) i) then 1 else 0) q19
      have q21 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Col t)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Tilt.Col t)))) (fun i => if src (ieval (invert y) i) then 1 else 0) q20
      have q22 := @instSupportCount (Tilt.Col t) (HFinset.univ (Tilt.Col t))
      have q23 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q12 _ q22
      have q24 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.add _ q13 q21) (@Display.one _ _ _ _ _ _ (@instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ G q9
        (@Scale.Small.testable _ _ q8) q12)) True.intro q0))
  intro i
  have e : src (invert y i) ↔ ¬ src (y i) := by unfold src; (suffices q0 : ∀ {Ω : Type} (capture : ℕ) (y : Fin (Nat.cast (nat_lit 2) * capture) → Bool × Ω) (i : Fin (Nat.cast (nat_lit 2) * capture)), ((fun (i : Fin (Nat.cast
                                                               (nat_lit 2) * capture)) => (!(y i).1, (y i).2)) i).1 = true ↔ ¬(y i).1 = true from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q4 := GermKit.U.standard Type
                                                                have q25 := @ieval._proof_1 (Tilt.Col t) (Half Ω) (invert y) i
                                                                let q48 := Arr (Tilt.Col t) (Half Ω)
                                                                have q63 := fun (q34 : ShelfModel.Stage) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Coin _ (fun i => Bool) (@Transfer.Prog.models_empty q34)
                                                                  (@Transfer.tr_std q34 Type Bool) :); have q61 := (fun (q35 : ShelfModel.Sample → Type) (q36 : Rep q34 (Tilt.Col t) q35) => have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Type) q4 _ (Tilt.Col t) _ q35 (@Transfer.Prog.models_empty q34) q36 :); have q59 := (fun (q37 : ShelfModel.Sample → Type) (q38 : Rep q34 Ω q37) =>
                                                                  have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Ω _ q37 q40 q38 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q41 :);
                                                                  have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Half Ω) _ (fun i => Bool × q37 i) q39 q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  ρ.1.2 → ρ.2) _ _ q43 :); have q58 := (fun (q45 : Reidx q34) (q46 : (i : ShelfModel.Sample) → q35 (q45.run i) → Bool × q37 (q45.run i)) (q47 : Rep q45.stage y q46) =>
                                                                  have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Tilt.Col t) _ (fun i => q35 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q36 q45) :);
                                                                  have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Ω _ (fun i => q37 (q45.run i)) q49 (Rep.reidx q38 q45) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  ρ.1.2 → Bool × ρ.2) q48 _ y _ q46 q50 q47 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Coin _ (fun i => Bool) (@Transfer.Prog.models_empty q45.stage)
                                                                  (@Transfer.tr_std q45.stage Type Bool) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Ω _ (fun i => q37 (q45.run i)) q52 (Rep.reidx q38 q45) :);
                                                                  have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Half Ω) _ (fun i => Bool × q37
                                                                  (q45.run i)) q49 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q57 := (@Transfer.Prog.fits q45.stage
                                                                  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool × ρ.2)) (fun ρ => ρ.1.1.2 → Bool × ρ.1.2) (fun ρ i => (!(ρ.2 i).1, (ρ.2 i).2)) (Transfer.Prog.push
                                                                  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Bool × ρ.2) q48 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Tilt.Col t)) Ω) y) q48 (fun i => ⟨⟨⟨PUnit.unit, q35 (q45.run i)⟩, q37 (q45.run i)⟩, q46 i⟩) q51 q56 :);
                                                                  (Transfer.doneBase q45.stage _ q57 :) :); (Transfer.discharge _ _ q48 _ _ q44 q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 1) Type) q59 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 1) Type) q61 :)
                                                                have q88 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Coin _ (fun i => Bool) (@Transfer.Prog.models_empty q1)
                                                                  (@Transfer.tr_std q1 Type Bool) :); have q86 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 Ω q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Type) q4 _ Ω _ q2 q11 q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q12 :); have q84 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1
                                                                  (Tilt.m t) q5) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q5
                                                                  (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q6) :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  ℕ) (fixed ℕ) _ (2 * Tilt.m t) _ (fun i => Nat.cast 2 * q5 i) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :);
                                                                  have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q5 i)) (@Transfer.Prog.models_empty q1) q9 :);
                                                                  have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Half Ω) _ (fun i => Bool × q2 i) q10 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  ρ.1.2 → ρ.2) _ _ q14 :); have q82 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q5 (q16.run i)) → Bool × q2 (q16.run i))
                                                                  (q18 : Rep q16.stage y q17) => have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ _ q5 q6 q16)) :);
                                                                  have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * Tilt.m t) _ (fun i => Nat.cast 2 * q5 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) q19 :);
                                                                  have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :); have q81 := (fun (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q5
                                                                  (q16.run (q22.run i)))) (q24 : Rep q22.stage i q23) => have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _
                                                                  (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std _ ℕ _))
                                                                  (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q5 q6 q16) q22)) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * Tilt.m t) _ (fun i => Nat.cast 2 * q5
                                                                  (q16.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :);
                                                                  have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q5 (q16.run (q22.run i))))
                                                                  (@Transfer.Prog.models_empty q22.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Coin _ (fun i => Bool) (@Transfer.Prog.models_empty q22.stage)
                                                                  (@Transfer.tr_std q22.stage Type Bool) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Ω _ (fun i => q2 (q16.run (q22.run i))) q30 (Rep.reidx
                                                                  (Rep.reidx q3 q16) q22) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                                                  (Half Ω) _ (fun i => Bool × q2 (q16.run (q22.run i))) q29 q32 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _
                                                                  (@Transfer.Prog.models_push _ _ _ q48 _ y _ _ (@Transfer.Prog.models_push _ _ _ q4 _ Ω _ _ q29 (Rep.reidx (Rep.reidx q3 q16) q22)) (@Rep.reidx _ _ _ y q17 q18 q22)) :);
                                                                  have q65 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q48 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                  Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Tilt.Col t)) (Half Ω)) (invert y) (fun i => ⟨⟨PUnit.unit, Fin (Nat.cast 2 * q5 (q16.run
                                                                  (q22.run i)))⟩, Bool × q2 (q16.run (q22.run i))⟩) (fun i i_1 => (!(q17 (q22.run i) i_1).1, (q17 (q22.run i) i_1).2)) q33 q64 :); have q66 := (Transfer.Prog.models_push _
                                                                  (fun ρ => ρ.1.1.2) (Tilt.Col t) _ i _ q23 q65 q24 :); have q67 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                                                                  (ProdObj Coin Ω) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Coin) Ω) (ieval
                                                                  (invert y) i) (fun i => ⟨⟨PUnit.unit, Bool⟩, q2 (q16.run (q22.run i))⟩) (fun i => (!(q17 (q22.run i) (q23 i)).1, (q17 (q22.run i) (q23 i)).2)) q31
                                                                  (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q66) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 Coin Ω (ieval (invert y) i)) _ q67 :);
                                                                  have q69 := (Transfer.tr_eq _ _ (ifst (ieval (invert y) i)) _ _ _ q68 (@Transfer.tr_std q22.stage Bool true) :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  ρ.1.2 → ρ.2) q48 _ y _ (fun i => q17 (q22.run i)) q33 (@Rep.reidx _ _ _ y q17 q18 q22) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                                                                  (Tilt.Col t) _ i _ q23 q70 q24 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Tilt.Col t) (Half Ω) y i) _ q71 :);
                                                                  have q73 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj Coin Ω) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                  (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Coin) Ω) (ieval y i) (fun i => ⟨⟨PUnit.unit, Bool⟩, q2 (q16.run (q22.run i))⟩)
                                                                  (fun i => q17 (q22.run i) (q23 i)) q31 q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 Coin Ω (ieval y i)) _ q73 :); have q75 := (Transfer.tr_eq _ _
                                                                  (ifst (ieval y i)) _ _ _ q74 (@Transfer.tr_std q22.stage Bool true) :); have q76 := (Transfer.tr_iff _ _ _ _ q69 (Transfer.tr_not _ _ q75) :); have q79 := (fun
                                                                  (q77 : ShelfModel.Sample) => @q0 (q2 (q16.run (q22.run q77))) (q5 (q16.run (q22.run q77))) (q17 (q22.run q77)) (q23 q77) :); (Transfer.doneBase q22.stage _
                                                                  (Transfer.finish _ _ q76 q79) :) :); (Transfer.discharge _ _ (Tilt.Col t) _ _ q21 q81 :) :); (Transfer.discharge _ _ (Tilt.Key t Ω) _ _ q15 q82 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q86 :)
                                                                exact Transfer.doneClose _ _ q88); clear Ω copies_add_invert y i; intro Ω capture y i); simp
  rw [if_congr e rfl rfl]
  split_ifs <;> ring

theorem copies_bound (y : t.Key Ω) : copies y ≤ 2*t.M := by
  rw [← t.count]
  unfold copies
  (suffices q0 : ∀ (i : NSA.Obj.El (Tilt.Col t)), @LE.le (Scale.R G) _ (if src (ieval y i) then 1 else 0) 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Tilt.Col t)) (q3 : Plot q2) => have q4 := (Plot.app (@legal_ieval_const (Tilt.Col t) (Half Ω) y q1) q3 :);
        (plot_ite (Plot.app (@legal_src Ω q1) q4) (@legal_auto _ _ _ (Scale.instAllLegalR G) 1 q1) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q1) :)
      have q7 := @legal_fun (NSA.Obj.El (Tilt.Col t)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Tilt.Col t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => if src
        (ieval y i) then 1 else 0) q6
      have q8 := @Tilt.instSmallCol G t
      have q9 := @Scale.small_hFinite _ _ q8
      have q10 := @testable_sub _ (HFinset.pred (HFinset.univ (Tilt.Col t))) (@Scale.Small.testable _ _ q8)
      have q11 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q10
      have q12 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q8)
      have q13 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Col t)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Tilt.Col t)))) (fun i => if src (ieval y i) then 1 else 0) q7
      have q14 := @instSupportCount (Tilt.Col t) (HFinset.univ (Tilt.Col t))
      have q15 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q12 _ q14
      have q16 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q13 (@Display.one _ _ _ _ _ _ (@instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ G q9
        (@Scale.Small.testable _ _ q8) q12)) True.intro q0)); intro; split_ifs <;> simp

private theorem below {I : NSA.Obj.{0}} [Testable I] [HFinite I] [Nonempty I] {f : I → G.R}
    (l : Legal f) {x} (h : ravg f ≤ x) : ∃ i, f i ≤ x := by
  obtain ⟨i,g⟩ := l.exists_min
  exact ⟨i, le_trans (by (suffices q0 : ∀ (i_1 : NSA.Obj.El I), f i ≤ f i_1 from (by
                             set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 qi3
                             have q1 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
                             have q2 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q1) (f i) rfl
                             have q6 := fun (q3 : Probe) (q4 : NSA.Obj.El q3.obj → NSA.Obj.El I) (q5 : Plot q4) => Plot.app (l q3) q5
                             have q7 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                               f i) q6
                             have q8 := @instModMassMeasure I G (HDist.unif I)
                             have q9 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => f i) q7
                             have q10 := @instSupportSupp I (HDist.measure (HDist.unif I))
                             have q11 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q1 q8 _ q10
                             have q12 := @Scale.instIsStrictOrderedRingR G
                             exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q2 q9 True.intro q0)); exact g) h⟩

variable [HFinite Ω] [Testable Ω] [Nonempty Ω] [Testable (t.Hand Ω)]
  [Testable (t.Key Ω)] [Testable (t.Hand (Draw Ω))]

omit [Testable Ω] in
set_option maxHeartbeats 4000000 in
theorem cost_split (L D : Ω → V.Sub) (lL : Legal L) (lD : Legal D) (A : t.Mat) :
    ravg (fun z : t.Hand (Draw Ω) =>
        cost (fold V A) (Sub.pi fun i => deal L D (z i))) =
      ravg (fun y => ravg (fun x => cost (fold V A) (joinDeal y L D x))) := by
  have b : Function.Bijective (fun p : t.Key Ω ×ᵢ t.Hand Ω => zip (ifst p) (isnd p)) := by
    unfold Function.Bijective Function.Injective Function.Surjective
    (suffices q0 : ∀ (capture : ℕ) {Ω : Type}, (∀ ⦃a₁ a₂ : (Fin (Nat.cast (nat_lit 2) * capture) → Bool × Ω) × (Fin (Nat.cast (nat_lit 2) * capture) → Ω)⦄, ((fun (i : Fin (Nat.cast (nat_lit 2) * capture)) => (a₁.1 i, a₁.2 i)) = fun (i : Fin
       (Nat.cast (nat_lit 2) * capture)) => (a₂.1 i, a₂.2 i)) → a₁ = a₂) ∧ ∀ (b : Fin (Nat.cast (nat_lit 2) * capture) → (Bool × Ω) × Ω), ∃ (a : (Fin (Nat.cast (nat_lit 2) * capture) → Bool × Ω) × (Fin (Nat.cast
       (nat_lit 2) * capture) → Ω)), (fun (i : Fin (Nat.cast (nat_lit 2) * capture)) => (a.1 i, a.2 i)) = b from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := GermKit.U.standard Type
        let q8 := 2 * Tilt.m t
        let q15 := Half Ω
        let q18 := Tilt.Key t Ω
        let q22 := Tilt.Hand t Ω
        let q26 := ProdObj q18 q22
        let q57 := Arr (Tilt.Col t) q15
        let q66 := Arr (Tilt.Col t) Ω
        let q72 := ProdObj q15 Ω
        let q75 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q6 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty
          (Tilt.Col t)) q15) Ω
        let q77 := Arr (Tilt.Col t) q72
        let q101 := ProdObj q57 q22
        let q107 := ProdObj q18 q66
        have q256 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Coin _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q254 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Tilt.m t) q2) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => Nat.cast 2 * q2 i)
          (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q2 i))
          (@Transfer.Prog.models_empty q1) q10 :); have q252 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 Ω q4) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ q4 q12 q5 :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i => Bool × q4 i) q11 q14 :); have q17 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q18 _ (fun i => Fin (Nat.cast 2 * q2 i) → Bool × q4 i) (@Transfer.Prog.models_empty q1) q17 :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ q4 q11 q5 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _
          (fun i => Fin (Nat.cast 2 * q2 i) → q4 i) q19 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q158 := (fun (q25 : NSA.Obj.El q26) (q27 : Reidx q1) (q28 : (i : ShelfModel.Sample) → (Fin
          (Nat.cast 2 * q2 (q27.run i)) → Bool × q4 (q27.run i)) × (Fin (Nat.cast 2 * q2 (q27.run i)) → q4 (q27.run i))) (q29 : Rep q27.stage q25 q28) => have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2
          (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ _ q2 q3 q27)) :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => Nat.cast 2 * q2 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q2 (q27.run i))) (@Transfer.Prog.models_empty q27.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ Coin _ (fun i => Bool) (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage Type Bool) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ (fun i => q4 (q27.run i)) q34
          (Rep.reidx q5 q27) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i => Bool × q4 (q27.run i)) q33 q36 :);
          have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q18 _ (fun i => Fin (Nat.cast 2 * q2 (q27.run i)) → Bool × q4 (q27.run i))
          (@Transfer.Prog.models_empty q27.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (Nat.cast 2 * q2 (q27.run i)) → q4 (q27.run i)) q39 (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ _ _ q6 _ Ω _ _ q33 (Rep.reidx q5 q27))) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q40 :); let q76 := (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2) q57 q75 (ifst q25) :); have q87 := (fun (q46 : ShelfModel.Stage) => have q85 := (fun (q47 : ShelfModel.Sample → Type) (q48 : Rep q46
          (Tilt.Col t) q47) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ q47 (@Transfer.Prog.models_empty q46) q48 :); have q83 := (fun (q49 : ShelfModel.Sample → Type) (q50 : Rep q46 q15 q49) =>
          have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ q49 q51 q50 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q82 := (fun (q54 : Reidx q46)
          (q55 : (i : ShelfModel.Sample) → q47 (q54.run i) → q49 (q54.run i)) (q56 : Rep q54.stage (ifst q25) q55) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ (fun i => q47 (q54.run i))
          (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q48 q54) :); have q80 := (fun (q58 : ShelfModel.Sample → Type) (q59 : Rep q54.stage Ω q58) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ q58 q60 q59 :);
          have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :); have q79 := (fun (q63 : Reidx q54.stage) (q64 : (i : ShelfModel.Sample) → q47 (q54.run (q63.run i)) → q58 (q63.run i)) (q65 : Rep q63.stage
          (isnd q25) q64) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ (fun i => q47 (q54.run (q63.run i))) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx (Rep.reidx q48 q54) q63) :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i => q49 (q54.run (q63.run i))) q67 (Rep.reidx (Rep.reidx q50 q54) q63) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ (fun i => q58
          (q63.run i)) q68 (Rep.reidx q59 q63) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) q57 _ (ifst q25) _ (fun i => q55 (q63.run i)) q69 (Rep.reidx q56 q63) :); have q71 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.1.2 → ρ.1.2) q66 _ (isnd q25) _ q64 q70 q65 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q72 _ (fun i => q49 (q54.run (q63.run i)) × q58 (q63.run i)) q67 (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ _ _ q6 _ Ω _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ q15 _ _ (@Transfer.Prog.models_empty q63.stage) (Rep.reidx (Rep.reidx q50 q54) q63)) (Rep.reidx q59 q63))) :);
          have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :); have q78 := (@Transfer.Prog.fits q63.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) × (ρ.1.1.1.2 → ρ.1.2))
          (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 × ρ.1.1.2) (fun ρ i => (ρ.1.2 i, ρ.2 i)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.2) q66 q76 (isnd q25)) q77
          (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q47 (q54.run (q63.run i))⟩, q49 (q54.run (q63.run i))⟩, q58 (q63.run i)⟩, q55 (q63.run i)⟩, q64 i⟩) q71 q74 :); (Transfer.doneBase q63.stage _ q78 :) :); (Transfer.discharge _ _ q66 _ _ q62 q79 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54.stage (Type 1) Type) q80 :) :); (Transfer.discharge _ _ q57 _ _ q53 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 1) Type) q83 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 1) Type) q85 :) :); have q156 := (fun (q42 : NSA.Obj.El q26) (q43 : Reidx q27.stage) (q44 : (i : ShelfModel.Sample) → (Fin (Nat.cast 2 * q2 (q27.run
          (q43.run i))) → Bool × q4 (q27.run (q43.run i))) × (Fin (Nat.cast 2 * q2 (q27.run (q43.run i))) → q4 (q27.run (q43.run i)))) (q45 : Rep q43.stage q42 q44) => have q88 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q43.stage) (@Transfer.tr_std _ ℕ _))
          (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q27) q43)) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => Nat.cast 2 * q2 (q27.run (q43.run i)))
          (@Transfer.Prog.models_empty q43.stage) q88 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q2
          (q27.run (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Coin _ (fun i => Bool) (@Transfer.Prog.models_empty q43.stage)
          (@Transfer.tr_std q43.stage Type Bool) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ (fun i => q4 (q27.run (q43.run i))) q92 (Rep.reidx (Rep.reidx q5 q27) q43) :); have q94 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 × ρ.2) _ _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i => Bool × q4 (q27.run (q43.run i))) q91 q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _
          (fun i => q4 (q27.run (q43.run i))) q95 (Rep.reidx (Rep.reidx q5 q27) q43) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q57 _ (fun i => Fin (Nat.cast 2 * q2 (q27.run (q43.run i))) → Bool × q4 (q27.run
          (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q95) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ (fun i => q4 (q27.run (q43.run i))) q91 (Rep.reidx
          (Rep.reidx q5 q27) q43) :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (Nat.cast 2 * q2 (q27.run
          (q43.run i))) → q4 (q27.run (q43.run i))) q97 q99 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q101 _ q25 _ (fun i => q28 (q43.run i)) q100 (Rep.reidx q29 q43) :);
          have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q57 q22 q25) _ q102 :); have q104 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2) q57 q75
          (ifst q25) (fun i => ⟨⟨⟨PUnit.unit, Fin (Nat.cast 2 * q2 (q27.run (q43.run i)))⟩, Bool × q4 (q27.run (q43.run i))⟩, q4 (q27.run (q43.run i))⟩) (fun i => (q28 (q43.run i)).1) q96 q103 :); have q105 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ q18 _ (fun i => Fin (Nat.cast 2 * q2 (q27.run (q43.run i))) → Bool × q4 (q27.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q95) :);
          have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q66 _ (fun i => Fin (Nat.cast 2 * q2 (q27.run (q43.run i))) → q4 (q27.run (q43.run i))) q105 q99 :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 × ρ.2) q107 _ q25 _ (fun i => q28 (q43.run i)) q106 (Rep.reidx q29 q43) :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 q18 q66 q25) _ q108 :); have q110 := (@Transfer.Prog.models_push q43.stage
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.2) q66 q76 (isnd q25) (fun i => ⟨⟨⟨⟨PUnit.unit, Fin (Nat.cast 2 * q2 (q27.run (q43.run i)))⟩, Bool × q4 (q27.run
          (q43.run i))⟩, q4 (q27.run (q43.run i))⟩, (q28 (q43.run i)).1⟩) (fun i => (q28 (q43.run i)).2) q104 q109 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q87) _ q110 :); let q138 := (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2) q57 q75 (ifst q42) :); have q148 := (fun (q112 : ShelfModel.Stage) => have q146 := (fun (q113 : ShelfModel.Sample → Type) (q114 : Rep q112
          (Tilt.Col t) q113) => have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ q113 (@Transfer.Prog.models_empty q112) q114 :); have q144 := (fun (q115 : ShelfModel.Sample → Type) (q116 : Rep q112 q15 q115) =>
          have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ q115 q117 q116 :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q118 :); have q143 := (fun (q120 : Reidx q112)
          (q121 : (i : ShelfModel.Sample) → q113 (q120.run i) → q115 (q120.run i)) (q122 : Rep q120.stage (ifst q42) q121) => have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ (fun i => q113 (q120.run i))
          (@Transfer.Prog.models_empty q120.stage) (Rep.reidx q114 q120) :); have q141 := (fun (q123 : ShelfModel.Sample → Type) (q124 : Rep q120.stage Ω q123) => have q126 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ Ω _ q123 q125 q124 :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q126 :); have q140 := (fun (q128 : Reidx q120.stage) (q129 : (i : ShelfModel.Sample) → q113 (q120.run (q128.run i)) → q123
          (q128.run i)) (q130 : Rep q128.stage (isnd q42) q129) => have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ (fun i => q113 (q120.run (q128.run i))) (@Transfer.Prog.models_empty q128.stage) (Rep.reidx
          (Rep.reidx q114 q120) q128) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i => q115 (q120.run (q128.run i))) q131 (Rep.reidx (Rep.reidx q116 q120) q128) :); have q133 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ Ω _ (fun i => q123 (q128.run i)) q132 (Rep.reidx q124 q128) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) q57 _ (ifst q42) _ (fun i => q121 (q128.run i)) q133
          (Rep.reidx q122 q128) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) q66 _ (isnd q42) _ q129 q134 q130 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q72 _ (fun i => q115 (q120.run
          (q128.run i)) × q123 (q128.run i)) q131 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ Ω _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ q15 _ _ (@Transfer.Prog.models_empty q128.stage)
          (Rep.reidx (Rep.reidx q116 q120) q128)) (Rep.reidx q124 q128))) :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q136 :); have q139 := (@Transfer.Prog.fits q128.stage
          ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) × (ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 × ρ.1.1.2) (fun ρ i => (ρ.1.2 i, ρ.2 i)) (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.2) q66 q138 (isnd q42)) q77 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q113 (q120.run (q128.run i))⟩, q115 (q120.run (q128.run i))⟩, q123
          (q128.run i)⟩, q121 (q128.run i)⟩, q129 i⟩) q135 q137 :); (Transfer.doneBase q128.stage _ q139 :) :); (Transfer.discharge _ _ q66 _ _ q127 q140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q120.stage
          (Type 1) Type) q141 :) :); (Transfer.discharge _ _ q57 _ _ q119 q143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q112 (Type 1) Type) q144 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q112
          (Type 1) Type) q146 :) :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q57 q22 q42) _ (@Transfer.Prog.models_push _ _ _ q101 _ q42 _ q44 q100 q45) :); have q150 := (@Transfer.Prog.models_push q43.stage
          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2) q57 q75 (ifst q42) (fun i => ⟨⟨⟨PUnit.unit, Fin (Nat.cast 2 * q2 (q27.run (q43.run i)))⟩, Bool × q4 (q27.run (q43.run i))⟩, q4 (q27.run (q43.run i))⟩)
          (fun i => (q44 i).1) q96 q149 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 q18 q66 q42) _ (@Transfer.Prog.models_push _ _ _ q107 _ q42 _ q44 q106 q45) :); have q152 := (@Transfer.Prog.models_push q43.stage
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.2) q66 q138 (isnd q42) (fun i => ⟨⟨⟨⟨PUnit.unit, Fin (Nat.cast 2 * q2 (q27.run (q43.run i)))⟩, Bool × q4 (q27.run
          (q43.run i))⟩, q4 (q27.run (q43.run i))⟩, (q44 i).1⟩) (fun i => (q44 i).2) q150 q151 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q148) _ q152 :); have q154 := (Transfer.tr_eq _ _ (zip (ifst q25)
          (isnd q25)) (zip (ifst q42) (isnd q42)) _ _ q111 q153 :); (Transfer.tr_arrow _ _ _ _ q154 (@Transfer.tr_eq _ q26 _ q25 q42 _ q44 (Rep.reidx q29 q43) q45) :) :); (@Transfer.tr_all q27.stage q26 (fun i => (Fin (Nat.cast 2 * q2
          (q27.run i)) → Bool × q4 (q27.run i)) × (Fin (Nat.cast 2 * q2 (q27.run i)) → q4 (q27.run i))) (fun ⦃a₂⦄ => zip (ifst q25) (isnd q25) = zip (ifst a₂) (isnd a₂) → q25 = a₂) (fun i ⦃a₂⦄ => ((fun i_1 =>
          ((q28 i).1 i_1, (q28 i).2 i_1)) = fun i_1 => (a₂.1 i_1, a₂.2 i_1)) → q28 i = a₂) q41 q156 :) :); have q159 := (@Transfer.tr_all q1 q26 (fun i => (Fin (Nat.cast 2 * q2 i) → Bool × q4 i) × (Fin (Nat.cast 2 * q2 i) → q4 i))
          (fun ⦃a₁⦄ => ∀ ⦃a₂ : NSA.Obj.El q26⦄, zip (ifst a₁) (isnd a₁) = zip (ifst a₂) (isnd a₂) → a₁ = a₂) (fun i ⦃a₁⦄ => ∀ ⦃a₂ : (Fin (Nat.cast 2 * q2 i) → Bool × q4 i) × (Fin (Nat.cast 2 * q2 i) → q4 i)⦄, ((fun i_1 =>
          (a₁.1 i_1, a₁.2 i_1)) = fun i_1 => (a₂.1 i_1, a₂.2 i_1)) → a₁ = a₂) q24 q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i => Bool × q4 i) (@Transfer.Prog.models_empty q1) q14 :);
          have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ q4 q160 q5 :); have q162 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q72 _
          (fun i => (Bool × q4 i) × q4 i) q11 q162 :); have q164 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q163 :); have q247 := (fun (q165 : NSA.Obj.El q77) (q166 : Reidx q1) (q167 : (i : ShelfModel.Sample) → Fin
          (Nat.cast 2 * q2 (q166.run i)) → (Bool × q4 (q166.run i)) × q4 (q166.run i)) (q168 : Rep q166.stage q165 q167) => have q169 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q166.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ _ q2 q3 q166)) :);
          have q170 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => Nat.cast 2 * q2 (q166.run i)) (@Transfer.Prog.models_empty q166.stage) q169 :); have q171 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q2 (q166.run i))) (@Transfer.Prog.models_empty q166.stage) q171 :);
          have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Coin _ (fun i => Bool) (@Transfer.Prog.models_empty q166.stage) (@Transfer.tr_std q166.stage Type Bool) :); have q174 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ Ω _ (fun i => q4 (q166.run i)) q173 (Rep.reidx q5 q166) :); have q175 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q174 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i =>
          Bool × q4 (q166.run i)) q172 q175 :); have q177 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q176 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q18 _ (fun i => Fin (Nat.cast 2 * q2
          (q166.run i)) → Bool × q4 (q166.run i)) (@Transfer.Prog.models_empty q166.stage) q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (Nat.cast 2 * q2 (q166.run i)) → q4 (q166.run i)) q178
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ Ω _ _ q172 (Rep.reidx q5 q166))) :); have q180 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q179 :); have q245 := (fun
          (q181 : NSA.Obj.El q26) (q182 : Reidx q166.stage) (q183 : (i : ShelfModel.Sample) → (Fin (Nat.cast 2 * q2 (q166.run (q182.run i))) → Bool × q4 (q166.run (q182.run i))) × (Fin (Nat.cast 2 * q2 (q166.run (q182.run i))) → q4
          (q166.run (q182.run i)))) (q184 : Rep q182.stage q181 q183) => let q211 := (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2) q57 q75 (ifst q181) :); have q221 := (fun
          (q185 : ShelfModel.Stage) => have q219 := (fun (q186 : ShelfModel.Sample → Type) (q187 : Rep q185 (Tilt.Col t) q186) => have q190 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ q186
          (@Transfer.Prog.models_empty q185) q187 :); have q217 := (fun (q188 : ShelfModel.Sample → Type) (q189 : Rep q185 q15 q188) => have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ q188 q190 q189 :);
          have q192 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q191 :); have q216 := (fun (q193 : Reidx q185) (q194 : (i : ShelfModel.Sample) → q186 (q193.run i) → q188 (q193.run i)) (q195 : Rep q193.stage
          (ifst q181) q194) => have q198 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ (fun i => q186 (q193.run i)) (@Transfer.Prog.models_empty q193.stage) (Rep.reidx q187 q193) :); have q214 := (fun
          (q196 : ShelfModel.Sample → Type) (q197 : Rep q193.stage Ω q196) => have q199 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ q196 q198 q197 :); have q200 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q199 :); have q213 := (fun (q201 : Reidx q193.stage) (q202 : (i : ShelfModel.Sample) → q186 (q193.run (q201.run i)) → q196 (q201.run i)) (q203 : Rep q201.stage (isnd q181) q202) =>
          have q204 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _ (fun i => q186 (q193.run (q201.run i))) (@Transfer.Prog.models_empty q201.stage) (Rep.reidx (Rep.reidx q187 q193) q201) :);
          have q205 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i => q188 (q193.run (q201.run i))) q204 (Rep.reidx (Rep.reidx q189 q193) q201) :); have q206 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _
          (fun i => q196 (q201.run i)) q205 (Rep.reidx q197 q201) :); have q207 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) q57 _ (ifst q181) _ (fun i => q194 (q201.run i)) q206 (Rep.reidx q195 q201) :);
          have q208 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.2) q66 _ (isnd q181) _ q202 q207 q203 :); have q209 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q72 _ (fun i => q188 (q193.run (q201.run i)) × q196
          (q201.run i)) q204 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ Ω _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ q15 _ _ (@Transfer.Prog.models_empty q201.stage) (Rep.reidx
          (Rep.reidx q189 q193) q201)) (Rep.reidx q197 q201))) :); have q210 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q209 :); have q212 := (@Transfer.Prog.fits q201.stage
          ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) × (ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 × ρ.1.1.2) (fun ρ i => (ρ.1.2 i, ρ.2 i)) (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.2) q66 q211 (isnd q181)) q77 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q186 (q193.run (q201.run i))⟩, q188 (q193.run (q201.run i))⟩, q196
          (q201.run i)⟩, q194 (q201.run i)⟩, q202 i⟩) q208 q210 :); (Transfer.doneBase q201.stage _ q212 :) :); (Transfer.discharge _ _ q66 _ _ q200 q213 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q193.stage
          (Type 1) Type) q214 :) :); (Transfer.discharge _ _ q57 _ _ q192 q216 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q185 (Type 1) Type) q217 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q185
          (Type 1) Type) q219 :) :); have q222 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q182.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q166) q182)) :); have q223 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => Nat.cast 2 * q2
          (q166.run (q182.run i))) (@Transfer.Prog.models_empty q182.stage) q222 :); have q224 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q223 :); have q225 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Tilt.Col t) _
          (fun i => Fin (Nat.cast 2 * q2 (q166.run (q182.run i)))) (@Transfer.Prog.models_empty q182.stage) q224 :); have q226 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Coin _ (fun i => Bool)
          (@Transfer.Prog.models_empty q182.stage) (@Transfer.tr_std q182.stage Type Bool) :); have q227 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ (fun i => q4 (q166.run (q182.run i))) q226 (Rep.reidx
          (Rep.reidx q5 q166) q182) :); have q228 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q227 :); have q229 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i => Bool × q4 (q166.run
          (q182.run i))) q225 q228 :); have q230 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ (fun i => q4 (q166.run (q182.run i))) q229 (Rep.reidx (Rep.reidx q5 q166) q182) :); have q231 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ q57 _ (fun i => Fin (Nat.cast 2 * q2 (q166.run (q182.run i))) → Bool × q4 (q166.run (q182.run i))) (@Transfer.Prog.models_empty q182.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q229) :);
          have q232 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ (fun i => q4 (q166.run (q182.run i))) q225 (Rep.reidx (Rep.reidx q5 q166) q182) :); have q233 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q232 :);
          have q234 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (Nat.cast 2 * q2 (q166.run (q182.run i))) → q4 (q166.run (q182.run i))) q231 q233 :); have q235 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 × ρ.2) q101 _ q181 _ q183 q234 q184 :); have q236 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q57 q22 q181) _ q235 :); have q237 := (@Transfer.Prog.models_push q182.stage
          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2) q57 q75 (ifst q181) (fun i => ⟨⟨⟨PUnit.unit, Fin (Nat.cast 2 * q2 (q166.run (q182.run i)))⟩, Bool × q4 (q166.run (q182.run i))⟩, q4 (q166.run
          (q182.run i))⟩) (fun i => (q183 i).1) q230 q236 :); have q238 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q18 _ (fun i => Fin (Nat.cast 2 * q2 (q166.run (q182.run i))) → Bool × q4 (q166.run (q182.run i)))
          (@Transfer.Prog.models_empty q182.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q229) :); have q239 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q66 _ (fun i => Fin (Nat.cast 2 * q2 (q166.run (q182.run i))) → q4 (q166.run
          (q182.run i))) q238 q233 :); have q240 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q107 _ q181 _ q183 q239 q184 :); have q241 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 q18 q66 q181) _ q240 :);
          have q242 := (@Transfer.Prog.models_push q182.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.2) q66 q211 (isnd q181) (fun i => ⟨⟨⟨⟨PUnit.unit, Fin (Nat.cast 2 * q2
          (q166.run (q182.run i)))⟩, Bool × q4 (q166.run (q182.run i))⟩, q4 (q166.run (q182.run i))⟩, (q183 i).1⟩) (fun i => (q183 i).2) q237 q241 :); have q243 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q221) _ q242 :);
          (Transfer.tr_eq _ _ (zip (ifst q181) (isnd q181)) _ _ _ q243 (@Rep.reidx _ q77 _ q165 q167 q168 q182) :) :); (@Transfer.tr_ex q166.stage q26 (fun i => (Fin (Nat.cast 2 * q2 (q166.run i)) → Bool × q4 (q166.run i)) × (Fin
          (Nat.cast 2 * q2 (q166.run i)) → q4 (q166.run i))) (fun a => zip (ifst a) (isnd a) = q165) (fun i a => (fun i_1 => (a.1 i_1, a.2 i_1)) = q167 i) q180 q245 :) :); have q248 := (@Transfer.tr_all q1 q77 (fun i => Fin
          (Nat.cast 2 * q2 i) → (Bool × q4 i) × q4 i) (fun b => ∃ a, zip (ifst a) (isnd a) = b) (fun (i : ShelfModel.Sample) (b : Fin (Nat.cast (nat_lit 2) * q2 i) → (Bool × q4 i) × q4 i) => ∃ (a : (Fin (Nat.cast
          (nat_lit 2) * q2 i) → Bool × q4 i) × (Fin (Nat.cast (nat_lit 2) * q2 i) → q4 i)), (fun (i_1 : Fin (Nat.cast (nat_lit 2) * q2 i)) => (a.1 i_1, a.2 i_1)) = b) q164 q247 :); have q250 := (fun (q249 : ShelfModel.Sample) => @q0
          (q2 q249) (q4 q249) :); have q251 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q159 q248) q250 :); (Transfer.doneBase q1 _ q251 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q252 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q254 :)
        exact Transfer.doneClose _ _ q256); rename_i qc4 qc3 qc2 qc1 qc0; clear Ω qc4 qc3 qc2 qc1 qc0 cost_split L D lL lD; intro capture Ω)
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ h; ext i <;> have := congrFun h i <;> simp_all
    · intro z; exact ⟨(fun i => (z i).1, fun i => (z i).2),rfl⟩
  rw [← ravg_reindex _ (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) × (ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 × ρ.1.1.2)
                             (fun ρ i => (ρ.1.2 i, ρ.2 i)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Transfer.Prog.plot_push
    ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tilt.Col t)) (Half Ω)) Ω) J) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Arr (Tilt.Col t) (Half Ω))) (Tilt.Hand t Ω)) J) a))) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tilt.Key t Ω)) (Arr (Tilt.Col t) Ω)) J) a)))) b
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J) (legal_auto (Tilt.Deck t V) J)) (legal_auto (Tilt.Goal t V) J)) (legal_auto (fold V A) J)) (Plot.app (Plot.app (Plot.app (Plot.app
    (Sub.legal_pi J) (legal_auto (Tilt.Col t) J)) (plot_proof fun i => Tilt.instSmallCol t)) (plot_fun fun J_1 r x a => legal_auto V J_1)) (plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (legal_deal J_1) (lL J_1)) (lD J_1))
    (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto (Tilt.Col t) J_1)) (legal_auto (Draw Ω) J_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)))), ravg_prod
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J) (legal_auto (Tilt.Deck t V) J)) (legal_auto (Tilt.Goal t V) J)) (legal_auto (fold V A) J)) (Plot.app (Plot.app (Plot.app (Plot.app
    (Sub.legal_pi J) (legal_auto (Tilt.Col t) J)) (plot_proof fun i => Tilt.instSmallCol t)) (plot_fun fun J_1 r x a => legal_auto V J_1)) (plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (legal_deal J_1) (lL J_1)) (lD J_1))
    (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto (Tilt.Col t) J_1)) (legal_auto (Draw Ω) J_1)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) × (ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 × ρ.1.1.2) (fun ρ i => (ρ.1.2 i, ρ.2 i)) (Transfer.Prog.plot_push
      ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2) (legal_auto
      (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty (Tilt.Col t)) (Half Ω)) Ω) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty (Arr (Tilt.Col t) (Half Ω))) (Tilt.Hand t Ω)) J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tilt.Key t Ω)) (Arr (Tilt.Col t) Ω)) J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
      (legal_ieval_const r J_1) (plot_id J_1)))))))) a_1))))]
  simp [zip_eq,deal,joinDeal]

/-- Keep source randomness. Freeze matrix and key,
with at least half the columns marked source. -/
theorem freeze [Testable t.Mat] {ε : G.R} (lS : Legal S) (lP : Legal P)
    (s : Stable (deal (hi S) (lo P)) ε)
    (p : Stable (deal (lo S) (hi P)) ε) :
    ∃ (A : t.Mat) (y : t.Key Ω), t.M ≤ copies y ∧
      ravg (damage S P A y) ≤ 4*(8*t.B*V.dim + 10*t.M*ε) := by
  let d (A : t.Mat) (y : t.Key Ω) := ravg (damage S P A y)
  have ld : Legal d := by unfold d; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (Tilt.Hand t Ω) J_1)) (plot_proof fun i => ‹Testable
                            (Tilt.Hand t Ω)›)) (plot_proof fun i => instHFiniteArr)) (plot_proof fun i => instNonemptyElArr)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_damage J_1) (lS J_1)) (lP J_1)) (Plot.app (Plot.asLegal a J_1)
    (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)
  let b := 8*t.B*V.dim + 10*t.M*ε
  have h : ravg (fun A => ravg (d A)) ≤ b + b := by
    unfold d damage
    refine Eq.mpr
             (id
               (congrFun'
                 (congrArg LE.le
                   (Eq.trans
                     (ravg.congr_simp
                       (fun A =>
                         ravg fun y =>
                           ravg fun x =>
                             cost (fold V A) (joinDeal y (hi S) (lo P) x) +
                               cost (fold V A) (joinDeal y (lo S) (hi P) x))
                       (fun A =>
                         (ravg fun i => ravg fun i_1 => cost (fold V A) (joinDeal i (hi S) (lo P) i_1)) +
                           ravg fun i => ravg fun i_1 => cost (fold V A) (joinDeal i (lo S) (hi P) i_1))
                       (funext fun A =>
                         Eq.trans
                           (ravg.congr_simp
                             (fun y =>
                               ravg fun x =>
                                 cost (fold V A) (joinDeal y (hi S) (lo P) x) +
                                   cost (fold V A) (joinDeal y (lo S) (hi P) x))
                             (fun y =>
                               (ravg fun i => cost (fold V A) (joinDeal y (hi S) (lo P) i)) +
                                 ravg fun i => cost (fold V A) (joinDeal y (lo S) (hi P) i))
                             (funext fun y =>
                               ravg_add
                                 (fun I =>
                                   plot_fun fun J r x a =>
                                     Plot.app
                                       (Plot.app
                                         (Plot.app (Plot.app (legal_cost J) (legal_auto (Tilt.Deck t V) J))
                                           (legal_auto (Tilt.Goal t V) J))
                                         (legal_auto (fold V A) J))
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app (Plot.app (legal_join J) (legal_auto y J))
                                             (Plot.app (legal_hi J) (lS J)))
                                           (Plot.app (legal_lo J) (lP J)))
                                         a))
                                 fun I =>
                                 plot_fun fun J r x a =>
                                   Plot.app
                                     (Plot.app
                                       (Plot.app (Plot.app (legal_cost J) (legal_auto (Tilt.Deck t V) J))
                                         (legal_auto (Tilt.Goal t V) J))
                                       (legal_auto (fold V A) J))
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app (Plot.app (legal_join J) (legal_auto y J))
                                           (Plot.app (legal_lo J) (lS J)))
                                         (Plot.app (legal_hi J) (lP J)))
                                       a)))
                           (ravg_add
                             (fun I =>
                               plot_fun fun J r x a =>
                                 Plot.app
                                   (Plot.app
                                     (Plot.app
                                       (Plot.app (Plot.app (legal_ravg J) (legal_auto (Tilt.Hand t Ω) J))
                                         (plot_proof fun i => ‹Testable (Tilt.Hand t Ω)›))
                                       (plot_proof fun i => instHFiniteArr))
                                     (plot_proof fun i => instNonemptyElArr))
                                   (plot_fun fun J_1 r x_1 a_1 =>
                                     Plot.app
                                       (Plot.app
                                         (Plot.app (Plot.app (legal_cost J_1) (legal_auto (Tilt.Deck t V) J_1))
                                           (legal_auto (Tilt.Goal t V) J_1))
                                         (legal_auto (fold V A) J_1))
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app
                                             (Plot.app (legal_join J_1)
                                               (Plot.app (Plot.asLegal a J_1)
                                                 (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                                             (Plot.app (legal_hi J_1) (lS J_1)))
                                           (Plot.app (legal_lo J_1) (lP J_1)))
                                         a_1)))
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
                                   Plot.app
                                     (Plot.app
                                       (Plot.app (Plot.app (legal_cost J_1) (legal_auto (Tilt.Deck t V) J_1))
                                         (legal_auto (Tilt.Goal t V) J_1))
                                       (legal_auto (fold V A) J_1))
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app (legal_join J_1)
                                             (Plot.app (Plot.asLegal a J_1)
                                               (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                                           (Plot.app (legal_lo J_1) (lS J_1)))
                                         (Plot.app (legal_hi J_1) (lP J_1)))
                                       a_1)))))
                     (ravg_add
                       (fun I =>
                         plot_fun fun J r x a =>
                           Plot.app
                             (Plot.app
                               (Plot.app
                                 (Plot.app (Plot.app (legal_ravg J) (legal_auto (Tilt.Key t Ω) J))
                                   (plot_proof fun i => ‹Testable (Tilt.Key t Ω)›))
                                 (plot_proof fun i => instHFiniteArr))
                               (plot_proof fun i => instNonemptyElArr))
                             (plot_fun fun J_1 r x_1 a_1 =>
                               Plot.app
                                 (Plot.app
                                   (Plot.app
                                     (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (Tilt.Hand t Ω) J_1))
                                       (plot_proof fun i => ‹Testable (Tilt.Hand t Ω)›))
                                     (plot_proof fun i => instHFiniteArr))
                                   (plot_proof fun i => instNonemptyElArr))
                                 (plot_fun fun J_2 r_1 x_2 a_2 =>
                                   Plot.app
                                     (Plot.app
                                       (Plot.app (Plot.app (legal_cost J_2) (legal_auto (Tilt.Deck t V) J_2))
                                         (legal_auto (Tilt.Goal t V) J_2))
                                       (Plot.app (Plot.app (legal_fold J_2) (legal_auto V J_2))
                                         (Plot.app (Plot.asLegal a J_2)
                                           (Plot.app (legal_ieval_const r J_2)
                                             (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app (legal_join J_2)
                                             (Plot.app (Plot.asLegal a_1 J_2)
                                               (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
                                           (Plot.app (legal_hi J_2) (lS J_2)))
                                         (Plot.app (legal_lo J_2) (lP J_2)))
                                       a_2))))
                       fun I =>
                       plot_fun fun J r x a =>
                         Plot.app
                           (Plot.app
                             (Plot.app
                               (Plot.app (Plot.app (legal_ravg J) (legal_auto (Tilt.Key t Ω) J))
                                 (plot_proof fun i => ‹Testable (Tilt.Key t Ω)›))
                               (plot_proof fun i => instHFiniteArr))
                             (plot_proof fun i => instNonemptyElArr))
                           (plot_fun fun J_1 r x_1 a_1 =>
                             Plot.app
                               (Plot.app
                                 (Plot.app
                                   (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (Tilt.Hand t Ω) J_1))
                                     (plot_proof fun i => ‹Testable (Tilt.Hand t Ω)›))
                                   (plot_proof fun i => instHFiniteArr))
                                 (plot_proof fun i => instNonemptyElArr))
                               (plot_fun fun J_2 r_1 x_2 a_2 =>
                                 Plot.app
                                   (Plot.app
                                     (Plot.app (Plot.app (legal_cost J_2) (legal_auto (Tilt.Deck t V) J_2))
                                       (legal_auto (Tilt.Goal t V) J_2))
                                     (Plot.app (Plot.app (legal_fold J_2) (legal_auto V J_2))
                                       (Plot.app (Plot.asLegal a J_2)
                                         (Plot.app (legal_ieval_const r J_2)
                                           (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))
                                   (Plot.app
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app (legal_join J_2)
                                           (Plot.app (Plot.asLegal a_1 J_2)
                                             (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
                                         (Plot.app (legal_lo J_2) (lS J_2)))
                                       (Plot.app (legal_hi J_2) (lP J_2)))
                                     a_2))))))
                 (b + b)))
             (?_ :
               ((ravg fun i =>
                     ravg fun i_1 => ravg fun i_2 => cost (fold V i) (joinDeal i_1 (hi S) (lo P) i_2)) +
                   ravg fun i =>
                     ravg fun i_1 => ravg fun i_2 => cost (fold V i) (joinDeal i_1 (lo S) (hi P) i_2)) ≤
                 b + b)
    apply add_le_add
    · have g := s.cost_bound (t := t)
      simpa only [cost_split (hi S) (lo P) (by exact fun I => Plot.app (legal_hi I) (lS I)) (by exact fun I => Plot.app (legal_lo I) (lP I))] using g
    · have g := p.cost_bound (t := t)
      simpa only [cost_split (lo S) (hi P) (by exact fun I => Plot.app (legal_lo I) (lS I)) (by exact fun I => Plot.app (legal_hi I) (lP I))] using g
  obtain ⟨A,hA⟩ := below (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto (Tilt.Key t Ω) J)) (plot_proof fun i => ‹Testable (Tilt.Key t Ω)›)) (plot_proof fun i =>
                               instHFiniteArr)) (plot_proof fun i => instNonemptyElArr)) (Plot.app (ld J) a)) h
  have q : ravg (fun y => d A y + d A (invert y)) ≤ 4*b := by
    rw [ravg_add (by exact fun I => Plot.app (ld I) (legal_auto A I)) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (ld J) (legal_auto A J)) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool × ρ.2)) (fun ρ => ρ.1.1.2 → Bool × ρ.1.2) (fun ρ i => (!(ρ.2 i).1, (ρ.2 i).2)) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Bool × ρ.2)
      (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tilt.Col t)) Ω) J) a))), ravg_reindex _
      (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool × ρ.2)) (fun ρ => ρ.1.1.2 → Bool × ρ.1.2) (fun ρ i => (!(ρ.2 i).1, (ρ.2 i).2)) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Bool × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty (Tilt.Col t)) Ω) J) a)) invert_bij (by exact fun I => Plot.app (ld I) (legal_auto A I))]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ qi2 _ _ _ _
     have q2 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) qi1
     have q3 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) q2
     have q4 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
     have q5 := @instNonemptyElArr (Tilt.Col t) _ (@instNonemptyElProdObj _ _ q4 qi2)
     let q6 := ravg (d A) + ravg (d A)
     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q8 := 4 * b
     have q9 := @Scale.instIsStrictOrderedRingR G
     let q10 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }
     let q11 := Tropic.Op.sub q10 q6 q8
     let q12 := Tropic.Op.sub q10 (ravg (d A)) (b + b)
     let q13 : (Tropic.Basis q10) := { base := 27, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => ravg (d A)) (Tropic.fork q10 1 (fun h => q6) fun h => q8)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => b) fun h => q11)
       (Tropic.fork q10 5 (fun h => b + b) fun h => q12)) }
     have q14 := Tropic.spot_intro q10 q13 0 (ravg (d A)) 27 rfl rfl
     have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ q14 _ _ (Tropic.spot_intro q10 q13 1 q6 27 rfl rfl) (@Eq.refl (Scale.R G) q6)
     have q16 := Tropic.Op.scaleMul q10 4 b q8 1 4 rfl (Tropic.Op.castRow q10 4)
     have q17 := Tropic.Lin.rscale q10 q13 q8 (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q10 q13 2 q8 27 rfl rfl) b (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q10 q13 3 b 27 rfl rfl) 1 4 q16
     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q10 q13 _ (@Tropic.Lin.radd q10 q13 b _ (Tropic.spot_intro q10 q13 3 b 27 rfl rfl) b _ (Tropic.spot_intro q10 q13 3 b 27 rfl rfl) _ _
       (@Tropic.spot_intro q10 q13 5 _ 27 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzTimes q10 q13 _ (@Tropic.Lin.radd q10 q13 q12 _ (@Tropic.spot_intro q10 q13 6 q12 27 rfl rfl) _ _ (@Tropic.spot_intro q10 q13 5 _ 27 rfl rfl) _ _ q14
       (@Tropic.Op.subRow q10 _ _)) 2)
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q13 _ (@Tropic.Lin.radd q10 q13 q11 _ (@Tropic.spot_intro q10 q13 4 q11 27 rfl rfl) q8 _ (Tropic.spot_intro q10 q13 2 q8 27 rfl rfl) q6 _
       (Tropic.spot_intro q10 q13 1 q6 27 rfl rfl) (@Tropic.Op.subRow q10 q6 q8))) _ q18
     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17) _ q19
     have q21 := @Iff.mp _ (Tropic.Good q10 true true q12) (Tropic.Op.leSub q10 (ravg (d A)) (b + b)) hA
     have q22 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q10 q13 6 q12 27 rfl rfl) q21
     have q23 := Tropic.Lin.times q10 q13 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q22 2
     have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q20) _ q23
     have q29 := fun (q1 : ¬q6 ≤ q8) => have q27 := (fun (q25 : Tropic.Good q10 true true q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q6 q8) q25) :);
       (Tropic.Lin.finish q10 q13 true q11 true (Tropic.Pack.spot (Nat.pow 27 4)) (@Tropic.spot_intro _ _ 4 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 27 3)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) 2)
          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 27 6))) 2)) q24 0 (@Tropic.checked q10 q13 _ 27 rfl rfl) q27 :)
     exact byContradiction q29)
  obtain ⟨y,hy⟩ := below (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (ld J) (legal_auto A J)) a)) (Plot.app (Plot.app (ld J) (legal_auto A J)) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool × ρ.2)) (fun ρ => ρ.1.1.2 → Bool × ρ.1.2) (fun ρ i => (!(ρ.2 i).1, (ρ.2 i).2)) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Bool × ρ.2)
    (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tilt.Col t)) Ω) J) a)))) q
  have n (y) : 0 ≤ d A y := by
    unfold d
    (suffices qqq0 : ∀ (i : NSA.Obj.El (Tilt.Hand t Ω)), 0 ≤ damage S P A y i from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 _ qqi2 qqi3 _ _ _ _
        let qq1 := Tilt.Hand t Ω
        have qq2 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qqi1
        have qq3 := @instNonemptyElArr (Tilt.Col t) _ qqi2
        let qq4 := HDist.measure (HDist.unif qq1)
        have qq5 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ qq4 qqi3)
        have qq13 := fun (qq6 : Probe) (qq7 : NSA.Obj.El qq6.obj → NSA.Obj.El qq1) (qq8 : Plot qq7) => have qq9 := (Plot.app (@legal_damage G κ C V t Ω qq6) (lS qq6) :); have qq10 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (Tilt.Mat t)) A qq6 :); have qq11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Key t Ω)) y qq6 :); have qq12 := (Plot.app (Plot.app (Plot.app qq9 (lP qq6)) qq10) qq11 :); (Plot.app qq12 qq8 :)
        have qq14 := @legal_fun (NSA.Obj.El qq1) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn qq1) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
          damage S P A y i) qq13
        have qq15 := @HMeasure.slim_of_testable _ qq4 qqi3
        have qq16 := @instModMassMeasure qq1 G (HDist.unif qq1)
        have qq17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq1) ravg (instSummatorRElReval qq4) (fun i => damage S P A y i) qq14
        have qq18 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq15 qq16 _ (@instSupportSupp qq1 qq4)
        have qq19 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (@Display.probability _ _ _ _ _ _ qq5 0 rfl) qq17 True.intro qqq0))
    exact fun _ => add_nonneg (cost_nonneg ..) (cost_nonneg ..)
  by_cases h : t.M ≤ copies y
  · exact ⟨A,y,h,(le_add_of_nonneg_right (n _)).trans hy⟩
  · exact ⟨A,invert y, by (set_option backward.isDefEq.respectTransparency false in
                           let qq2 := copies (invert y)
                           have qq3 := @Scale.instIsStrictOrderedRingR G
                           let qq4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq3 }
                           let qq5 := Tropic.Op.sub qq4 (Tilt.M t) qq2
                           let qq6 := Tropic.Op.sub qq4 (Tilt.M t) (copies y)
                           have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let qq8 : (Tropic.Basis qq4) := { base := 19, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq5) fun h => qq2) (Tropic.fork qq4 2 (fun h => Tilt.M t) fun h => qq6)) (Tropic.fork qq4 5
                             (Tropic.fork qq4 4 (fun h => copies y) fun h => copies y + qq2) (Tropic.fork qq4 6 (fun h => 2 * Tilt.M t) fun h => Tropic.Op.sub qq4 (copies y + qq2) (2 * Tilt.M t))) }
                           have qq9 := Tropic.spot_intro qq4 qq8 2 (Tilt.M t) 19 rfl rfl
                           have qq10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq8 0 qq5 19 rfl rfl) _ _ (Tropic.spot_intro qq4 qq8 1 qq2 19 rfl rfl) _ _ qq9 (Tropic.Op.subRow qq4 (Tilt.M t) qq2)
                           have qq11 := Tropic.spot_intro qq4 qq8 4 (copies y) 19 rfl rfl
                           have qq12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq8 3 qq6 19 rfl rfl) _ _ qq11 _ _ qq9 (Tropic.Op.subRow qq4 (Tilt.M t) (copies y))
                           have qq13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq10) _ (Tropic.Lin.rzNeg _ _ _ qq12)
                           have qq14 := Tropic.spot_intro qq4 qq8 5 (copies y + qq2) 19 rfl rfl
                           have qq15 := Tropic.Lin.radd _ _ _ _ qq11 _ _ (Tropic.spot_intro qq4 qq8 1 qq2 19 rfl rfl) _ _ qq14 rfl
                           have qq16 := Tropic.spot_intro qq4 qq8 6 (2 * Tilt.M t) 19 rfl rfl
                           have qq17 := Tropic.Op.scaleMul qq4 2 (Tilt.M t) (2 * Tilt.M t) 1 2 rfl (Tropic.Op.castRow qq4 2)
                           have qq18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ qq16 _ _ qq9 _ _ qq17) _ (@Tropic.Lin.rzNeg qq4 qq8 _ (@Tropic.Lin.radd qq4 qq8 _ _ (@Tropic.spot_intro qq4 qq8 7 _ 19 rfl rfl) _ _ qq16 _ _ qq14
                             (@Tropic.Op.subRow qq4 _ _)))
                           have qq19 := Tropic.Lin.rzPlus _ _ _ qq13 _ (Tropic.Lin.rzPlus _ _ _ qq15 _ qq18)
                           have qq22 := fun (qq20 : ¬Tropic.Good qq4 true false qq6) => Iff.mp (Iff.refl (¬Tilt.M t ≤ copies y)) h (@Iff.mpr _ _ (@Tropic.Op.leSub qq4 _ _) (@Tropic.Step.sign_cover qq4 qq6 qq20))
                           have qq23 := Tropic.Lin.ofGood qq4 qq8 true qq5 false qq6 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro qq4 qq8 3 qq6 19 rfl rfl) (byContradiction qq22)
                           have qq24 := Tropic.spot_intro qq4 qq8 7 (Tropic.Op.sub qq4 (copies y + qq2) (2 * Tilt.M t)) 19 rfl rfl
                           have qq25 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq4 _ _) (@copies_add_invert G t Ω y))
                           have qq26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) qq23 (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Lin.ofGood _ _ _ qq5 _ _ _ qq24 qq25)
                           have qq27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq5 _ qq19) _ qq26
                           have qq32 := fun (qq1 : ¬Tilt.M t ≤ qq2) => have qq30 := (fun (qq28 : Tropic.Good qq4 true true qq5) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq4 _ qq2) qq28) :);
                             (Tropic.Lin.finish qq4 qq8 true qq5 true (Tropic.Pack.spot (Nat.pow 19 0)) (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1)
                                (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 7)))) qq27 0 (@Tropic.checked qq4 qq8 _ 19 rfl rfl) qq30 :)
                           exact byContradiction qq32),
      (le_add_of_nonneg_left (n _)).trans hy⟩

end OAI.NumberTheory.RankCircuits.XTR.Dither
