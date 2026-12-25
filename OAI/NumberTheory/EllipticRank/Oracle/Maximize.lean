-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Oracle.Base
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

/-!
## Maximizing rewards

Exact optimization in the residue field, including simultaneous maximization
with internal selectors.
-/

variable {G : Scale} {I J : Obj} {f : I → G.R}

/-- Currying an internal relation. -/
theorem curry_pred {p : J → I → Prop}
    (hp : IsPredicate (fun z : J ×ᵢ I => p (ifst z) (isnd z))) :
    ∃ q : J ⟶ᵢ IPred I, p = fun j i => i ∈ q j := by
  obtain ⟨r,hr⟩ := hp
  refine ⟨(Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × ((delta% (delta% ρ.1).2) × (delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2) → Prop) (fun ρ j i => (delta% ρ.2)
    (j, i)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => (delta% (delta% ρ.1).2) × (delta% ρ.2) → Prop) (IPred (ProdObj J I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard
    (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty J) I) r) (Arr J (IPred I)) (by
              (set_option backward.isDefEq.respectTransparency false in
               have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 J q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _ q2
                 (@Transfer.Prog.models_empty q1) q3 :); have q23 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 I q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q4 q6 q5 :);
                 have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (ProdObj J I) _ (fun i => q2 i × q4 i)
                 (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q9 (@Transfer.tr_std q1 Type Prop) :);
                 have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q21 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) × q4 (q12.run i) → Prop) (q14 : Rep q12.stage r q13) =>
                 have q15 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :);
                 have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q4 (q12.run i)) q15 (Rep.reidx q5 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2 → Prop)
                 (IPred (ProdObj J I)) _ r _ q13 q16 q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (IPred I) _ (fun i => q4 (q12.run i) → Prop) q15 (@Transfer.Prog.rep_readType _ _ _ _ _
                 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q5 q12)) (@Transfer.tr_std _ Type Prop))) :);
                 have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q20 := (@Transfer.Prog.fits q12.stage ((ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × (ρ.1.2 × ρ.2 → Prop)) (fun ρ =>
                 ρ.1.1.2 → ρ.1.2 → Prop) (fun ρ j i => ρ.2 (j, i)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => ρ.1.2 × ρ.2 → Prop) (IPred (ProdObj J I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ =>
                 Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty J) I) r) (Arr J (IPred I)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run i)⟩, q4
                 (q12.run i)⟩, q13 i⟩) q17 q19 :); (Transfer.doneBase q12.stage _ q20 :) :); (Transfer.discharge _ _ (IPred (ProdObj J I)) _ _ q11 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _)
                 (Type _)) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q25 :)
               exact Transfer.doneClose _ _ q27))),funext fun j => funext fun i => propext ?_⟩
  have h := hr (ipair j i)
  simp only [ifst_ipair,isnd_ipair] at h
  rw [h]
  (suffices q0 : ∀ {J : Type u_1} {I : Type u_2} (r : J × I → Prop) (j : J) (i : I), r (j, i) ↔ (fun j i => r (j, i)) j i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := GermKit.U.standard (Type u_2)
      let q10 := ProdObj J I
      let q12 := fixed Prop
      let q18 := IPred q10
      let q38 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => ρ.1.2 × ρ.2 → Prop) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) Transfer.Prog.empty J) I) r
      have q64 := fun (q39 : ShelfModel.Stage) => have q62 := (fun (q40 : ShelfModel.Sample → Type u_1) (q41 : Rep q39 J q40) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ q40
        (@Transfer.Prog.models_empty q39) q41 :); have q60 := (fun (q42 : ShelfModel.Sample → Type u_2) (q43 : Rep q39 I q42) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q6 _ I _ q42 q44 q43 :);
        have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_2 u_1)) (GermKit.U.standard (Type (max u_2 u_1))) _ q10 _ (fun i => q40 i × q42 i)
        (@Transfer.Prog.models_empty q39) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => Prop) q47 (@Transfer.tr_std q39 Type Prop) :); have q49 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q59 := (fun (q50 : Reidx q39) (q51 : (i : ShelfModel.Sample) → q40 (q50.run i) × q42 (q50.run i) → Prop) (q52 : Rep q50.stage r q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q40 (q50.run i)) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q41 q50) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q6 _ I _ (fun i => q42
        (q50.run i)) q53 (Rep.reidx q43 q50) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2 → Prop) q18 _ r _ q51 q54 q52 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q6 _ (IPred I) _ (fun i => q42
        (q50.run i) → Prop) q53 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ q12 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ I _ _ (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q43 q50))
        (@Transfer.tr_std _ Type Prop))) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q58 := (@Transfer.Prog.fits q50.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × (ρ.1.2 × ρ.2 → Prop))
        (fun ρ => ρ.1.1.2 → ρ.1.2 → Prop) (fun ρ j i => ρ.2 (j, i)) q38 (Arr J (IPred I)) (fun i => ⟨⟨⟨PUnit.unit, q40 (q50.run i)⟩, q42 (q50.run i)⟩, q51 i⟩) q55 q57 :); (Transfer.doneBase q50.stage _ q58 :) :);
        (Transfer.discharge _ _ q18 _ _ q49 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 (Type (u_2 + 1)) (Type u_2)) q60 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 (Type (u_1 + 1)) (Type u_1)) q62 :)
      have q65 := Transfer.doneClose _ _ q64
      let q66 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × (ρ.1.2 × ρ.2 → Prop)) (fun ρ => ρ.1.1.2 → ρ.1.2 → Prop) (fun ρ j i => ρ.2 (j, i)) q38 (Arr J (IPred I)) q65
      let q67 := ieval q66 j
      have q94 := fun (q1 : ShelfModel.Stage) => have q92 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 J q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q90 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 I q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q6 _ I _ q4 q7 q5 :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_2 u_1)) (GermKit.U.standard (Type (max u_2 u_1))) _ q10 _ (fun i => q2 i × q4 i)
        (@Transfer.Prog.models_empty q1) q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => Prop) q11 (@Transfer.tr_std q1 Type Prop) :); have q14 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q89 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q2 (q15.run i) × q4 (q15.run i) → Prop) (q17 : Rep q15.stage r q16) => have q87 := (fun (q19 : Reidx q15.stage)
        (q20 : (i : ShelfModel.Sample) → q2 (q15.run (q19.run i))) (q21 : Rep q19.stage j q20) => have q85 := (fun (q22 : Reidx q19.stage) (q23 : (i : ShelfModel.Sample) → q4 (q15.run (q19.run (q22.run i)))) (q24 : Rep q22.stage i q23) =>
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q2 (q15.run (q19.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q15) q19) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q6 _ I _ (fun i => q4 (q15.run (q19.run (q22.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q19) q22) :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_2 u_1)) (GermKit.U.standard (Type (max u_2 u_1))) _ q10 _ (fun i => q2 (q15.run (q19.run
        (q22.run i))) × q4 (q15.run (q19.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => Prop) q28
        (@Transfer.tr_std q22.stage Type Prop) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q10 q12) _ r _ (fun i => q16 (q19.run (q22.run i))) q29 (@Rep.reidx _ q18 _ r _
        (@Rep.reidx _ q18 _ r q16 q17 q19) q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ (fun i => q20 (q22.run i)) q26 (Rep.reidx q21 q22) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) I _ i _ q23 q31 q24 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 J I j i) _ q32 :); have q34 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : (_ : PUnit.{1}) × Type
        (max u_2 u_1)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u_2 u_1)) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q10 q12) (Transfer.Prog.push ((_ : PUnit.{1}) × Type (max u_2 u_1))
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u_2 u_1)) (GermKit.U.standard (Type (max u_2 u_1))) Transfer.Prog.empty q10) q12) r) (ipair j i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run
        (q19.run (q22.run i))) × q4 (q15.run (q19.run (q22.run i)))⟩, Prop⟩, q16 (q19.run (q22.run i))⟩) (fun i => (q20 (q22.run i), q23 i)) q30 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q10 q12 r
        (ipair j i)) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Prop) q12 _ (ieval r (ipair j i)) _ (fun i => q16 (q19.run (q22.run i)) (q20 (q22.run i), q23 i)) (@Transfer.Prog.models_empty q22.stage) q35 :);
        have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q36 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q6 _ (IPred I) _ (fun i => q4 (q15.run (q19.run (q22.run i))) → Prop) q25
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ q12 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ I _ _ (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q19) q22))
        (@Transfer.tr_std q22.stage Type Prop))) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ q65 _ (@Transfer.Prog.models_push _ _ _ q18 _ r _ _ q26 (@Rep.reidx _ q18 _ r _ (@Rep.reidx _ q18 _ r q16 q17 q19) q22)) :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J (IPred I)) _ q66 _ (fun i j i_1 => q16 (q19.run (q22.run i)) (j, i_1)) q68 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ (fun i =>
        q20 (q22.run i)) q70 (Rep.reidx q21 q22) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (IPred I) q66 j) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q6 _ I _ (fun i => q4 (q15.run
        (q19.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q19) q22) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => Prop) q73
        (@Transfer.tr_std q22.stage Type Prop) :); have q75 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : PUnit.{1}) × Type u_2) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I q12) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ =>
        Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) q6 Transfer.Prog.empty I) q12) q67 (fun i => ⟨⟨PUnit.unit, q4 (q15.run (q19.run (q22.run i)))⟩, Prop⟩) (fun i i_1 => q16 (q19.run (q22.run i)) (q20
        (q22.run i), i_1)) q74 q72 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q23 q75 q24 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q12 q67 i) _ q76 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Prop) q12 _ (ieval q67 i) _ (fun i => q16 (q19.run (q22.run i)) (q20 (q22.run i), q23 i)) (@Transfer.Prog.models_empty q22.stage) q77 :); have q79 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.2) _ _ q78 :); have q80 := (Transfer.tr_iff (ipair j i ∈ r) (i ∈ q67) _ _ q37 q79 :); have q83 := (fun (q81 : ShelfModel.Sample) => @q0 (q2 (q15.run (q19.run (q22.run q81)))) (q4 (q15.run (q19.run (q22.run q81)))) (q16
        (q19.run (q22.run q81))) (q20 (q22.run q81)) (q23 q81) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q80 q83) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q15) q19) q85 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q3 q15) q87 :) :); (Transfer.discharge _ _ q18 _ _ q14 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q90 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q92 :)
      exact Transfer.doneClose _ _ q94); clear I J curry_pred p r hr j i h; intro J I r j i); rfl

namespace Oracle
variable {S : Site}

/-- Union of menus over a predicate. -/
def pool (m : I ⟶ᵢ Menu) (q : IPred I) : Menu :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) × ((delta% (delta% ρ.1).2) → (World → ℝ) → Prop)) (fun ρ => (World → ℝ) → Prop) (fun ρ r => ∃ i, (delta% (delta% ρ.1).2) i ∧ (delta% ρ.2) i r)
    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2) → (World → ℝ) → Prop) (Arr I Menu) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => (delta% ρ.2) → Prop) (IPred I)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) q) m) Menu (by
      (set_option backward.isDefEq.respectTransparency false in
       have qq37 := fun (qq1 : ShelfModel.Stage) => have qq35 := (fun (qq2 : ShelfModel.Sample → Type _) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ qq2
         (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq4 (@Transfer.tr_std qq1 Type Prop) :);
         have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq34 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → qq2 (qq7.run i) → Prop) (qq9 : Rep qq7.stage q qq8) =>
         have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => qq2 (qq7.run i)) (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx qq3 qq7) :); have qq11 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq7.stage) (@Transfer.tr_std qq7.stage Type World) :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq11 (@Transfer.tr_std qq7.stage Type ℝ) :); have qq13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq12 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq7.stage) qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
         Prop) qq14 (@Transfer.tr_std qq7.stage Type Prop) :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq15 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Menu _
         (fun i => (World → ℝ) → Prop) qq10 qq16 :); have qq18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq17 :); have qq32 := (fun (qq19 : Reidx qq7.stage) (qq20 : (i : ShelfModel.Sample) → qq2 (qq7.run
         (qq19.run i)) → (World → ℝ) → Prop) (qq21 : Rep qq19.stage m qq20) => have qq22 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => qq2 (qq7.run (qq19.run i)))
         (@Transfer.Prog.models_empty qq19.stage) (Rep.reidx (Rep.reidx qq3 qq7) qq19) :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq8 (qq19.run i)) qq22 (Rep.reidx qq9 qq19) :);
         have qq24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → (World → ℝ) → Prop) (Arr I Menu) _ m _ qq20 qq23 qq21 :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World)
         (@Transfer.Prog.models_empty qq19.stage) (@Transfer.tr_std qq19.stage Type World) :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq25
         (@Transfer.tr_std qq19.stage Type ℝ) :); have qq27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq26 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i =>
         World → ℝ) (@Transfer.Prog.models_empty qq19.stage) qq27 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq28 (@Transfer.tr_std qq19.stage Type Prop) :);
         have qq30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq29 :); have qq31 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ r => ∃ i, ρ.1.2 i ∧ ρ.2 i r) _ Menu _ qq24 qq30 :);
         (Transfer.doneBase qq19.stage _ qq31 :) :); (Transfer.discharge _ _ (Arr I Menu) _ _ qq18 qq32 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq6 qq34 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (_ + 1)) (Type _)) qq35 :)
       exact Transfer.doneClose _ _ qq37))

theorem mem_pool {m : I ⟶ᵢ Menu} {q : IPred I} {r : Read} :
    r ∈ pool m q ↔ ∃ i ∈ q, r ∈ m i := by (suffices qqq0 : ∀ {I : Type u_1} {q : I → Prop} {m : I → (World → ℝ) → Prop} {r : World → ℝ}, (fun r => ∃ i, q i ∧ m i r) r ↔ ∃ i, q i ∧ m i r from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              let qq5 := GermKit.U.standard Type
                                              let qq6 := fixed Prop
                                              let qq24 := Arr I Menu
                                              have qq65 := fun (qq30 : ShelfModel.Stage) => have qq31 := (@Transfer.tr_std qq30 (Type (u_1 + 1)) (Type u_1) :); have qq64 := (fun (qq32 : ShelfModel.Sample → Type u_1)
                                                (qq33 : Rep qq30 I qq32) => have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ qq32 (@Transfer.Prog.models_empty qq30) qq33 :);
                                                have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ qq6 _ (fun i => Prop) qq34 (@Transfer.tr_std qq30 Type Prop) :); have qq36 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                ρ.1.2 → ρ.2) _ _ qq35 :); have qq63 := (fun (qq37 : Reidx qq30) (qq38 : (i : ShelfModel.Sample) → qq32 (qq37.run i) → Prop) (qq39 : Rep qq37.stage q qq38) =>
                                                have qq40 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq32 (qq37.run i)) (@Transfer.Prog.models_empty qq37.stage)
                                                (Rep.reidx qq33 qq37) :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq37.stage)
                                                (@Transfer.tr_std qq37.stage Type World) :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ (fixed ℝ) _ (fun i => ℝ) qq41 (@Transfer.tr_std qq37.stage Type ℝ) :);
                                                have qq43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq42 :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Read _ (fun i => World → ℝ)
                                                (@Transfer.Prog.models_empty qq37.stage) qq43 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ qq6 _ (fun i => Prop) qq44 (@Transfer.tr_std qq37.stage Type Prop) :);
                                                have qq46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq45 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Menu _ (fun i =>
                                                (World → ℝ) → Prop) qq40 qq46 :); have qq48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq47 :); have qq62 := (fun (qq49 : Reidx qq37.stage)
                                                (qq50 : (i : ShelfModel.Sample) → qq32 (qq37.run (qq49.run i)) → (World → ℝ) → Prop) (qq51 : Rep qq49.stage m qq50) => have qq52 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq32 (qq37.run (qq49.run i))) (@Transfer.Prog.models_empty qq49.stage) (Rep.reidx (Rep.reidx qq33 qq37) qq49) :);
                                                have qq53 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq38 (qq49.run i)) qq52 (Rep.reidx qq39 qq49) :); have qq54 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ρ.1.2 → (World → ℝ) → Prop) qq24 _ m _ qq50 qq53 qq51 :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq49.stage)
                                                (@Transfer.tr_std qq49.stage Type World) :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ (fixed ℝ) _ (fun i => ℝ) qq55 (@Transfer.tr_std qq49.stage Type ℝ) :);
                                                have qq57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq56 :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Read _ (fun i => World → ℝ)
                                                (@Transfer.Prog.models_empty qq49.stage) qq57 :); have qq59 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ qq6 _ (fun i => Prop) qq58 (@Transfer.tr_std qq49.stage Type Prop) :);
                                                have qq60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq59 :); have qq61 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ r =>
                                                ∃ i, ρ.1.2 i ∧ ρ.2 i r) _ Menu _ qq54 qq60 :); (Transfer.doneBase qq49.stage _ qq61 :) :); (Transfer.discharge _ _ qq24 _ _ qq48 qq62 :) :); (Transfer.discharge _ _
                                                (IPred I) _ _ qq36 qq63 :) :); (Transfer.dischargeFixed _ _ _ _ _ qq31 qq64 :)
                                              have qq115 := fun (qq1 : ShelfModel.Stage) => have qq113 := (fun (qq2 : ShelfModel.Sample → Type u_1) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                (GermKit.U.standard (Type u_1)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ qq6 _ (fun i => Prop) qq4
                                                (@Transfer.tr_std qq1 Type Prop) :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq7 :); have qq112 := (fun (qq9 : Reidx qq1) (qq10 : (i : ShelfModel.Sample) → qq2
                                                (qq9.run i) → Prop) (qq11 : Rep qq9.stage q qq10) => have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq9.run i))
                                                (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx qq3 qq9) :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Worlds _ (fun i => World)
                                                (@Transfer.Prog.models_empty qq9.stage) (@Transfer.tr_std qq9.stage Type World) :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ (fixed ℝ) _ (fun i => ℝ) qq13
                                                (@Transfer.tr_std qq9.stage Type ℝ) :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq14 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Read _
                                                (fun i => World → ℝ) (@Transfer.Prog.models_empty qq9.stage) qq15 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ qq6 _ (fun i => Prop) qq16
                                                (@Transfer.tr_std qq9.stage Type Prop) :); have qq18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq17 :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Menu _
                                                (fun i => (World → ℝ) → Prop) qq12 qq18 :); have qq20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq19 :); have qq111 := (fun (qq21 : Reidx qq9.stage)
                                                (qq22 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq21.run i)) → (World → ℝ) → Prop) (qq23 : Rep qq21.stage m qq22) => have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Worlds _
                                                (fun i => World) (@Transfer.Prog.models_empty qq21.stage) (@Transfer.tr_std qq21.stage Type World) :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ (fixed ℝ) _ (fun i =>
                                                ℝ) qq25 (@Transfer.tr_std qq21.stage Type ℝ) :); have qq27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq26 :); have qq66 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq9.run (qq21.run i))) (@Transfer.Prog.models_empty qq21.stage) (Rep.reidx (Rep.reidx qq3 qq9) qq21) :);
                                                have qq67 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq10 (qq21.run i)) qq66 (Rep.reidx qq11 qq21) :); have qq68 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ρ.1.2 → (World → ℝ) → Prop) qq24 _ m _ qq22 qq67 qq23 :); have qq69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq65) _ qq68 :); have qq70 := (Transfer.Prog.models_push _
                                                (fun ρ => Type) qq5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq21.stage) qq27 :); have qq71 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ qq6 _ (fun i => Prop) qq70
                                                (@Transfer.tr_std qq21.stage Type Prop) :); have qq72 := (@Transfer.Prog.models_push qq21.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read qq6) (Transfer.Prog.push
                                                ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq5 Transfer.Prog.empty Read) qq6) (pool m q) (fun i => ⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩) (fun i r =>
                                                ∃ i_1, qq10 (qq21.run i) i_1 ∧ qq22 i i_1 r) qq71 qq69 :); have qq110 := (fun (qq28 : ShelfModel.Sample → World → ℝ) (qq29 : Rep qq21.stage r qq28) => have qq73 := (Transfer.Prog.models_push _
                                                (fun ρ => ρ.1.1.2) Read _ r _ qq28 qq72 qq29 :); have qq74 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read qq6 (pool m q) r) _ qq73 :); have qq75 := (Transfer.Prog.models_push _
                                                (fun ρ => Prop) qq6 _ (ieval (pool m q) r) _ (fun i => ∃ i_1, qq10 (qq21.run i) i_1 ∧ qq22 i i_1 (qq28 i)) (@Transfer.Prog.models_empty qq21.stage) qq74 :);
                                                have qq76 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq75 :); have qq104 := (fun (qq77 : Obj.El I) (qq78 : Reidx qq21.stage) (qq79 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq21.run
                                                (qq78.run i)))) (qq80 : Rep qq78.stage qq77 qq79) => have qq81 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq9) qq21) qq78 :); have qq82 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq9.run (qq21.run (qq78.run i)))) (@Transfer.Prog.models_empty qq78.stage) qq81 :); have qq83 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Type) qq5 _ qq6 _ (fun i => Prop) qq82 (@Transfer.tr_std qq78.stage Type Prop) :); have qq84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qq6) _ q _ (fun i => qq10 (qq21.run
                                                (qq78.run i))) qq83 (Rep.reidx (Rep.reidx qq11 qq21) qq78) :); have qq85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq77 _ qq79 qq84 qq80 :);
                                                have qq86 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq6 q qq77) _ qq85 :); have qq87 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq6 _ (ieval q qq77) _ (fun i => qq10
                                                (qq21.run (qq78.run i)) (qq79 i)) (@Transfer.Prog.models_empty qq78.stage) qq86 :); have qq88 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq87 :);
                                                have qq89 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq78.stage) (@Transfer.tr_std qq78.stage Type World) :);
                                                have qq90 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ (fixed ℝ) _ (fun i => ℝ) qq89 (@Transfer.tr_std qq78.stage Type ℝ) :); have qq91 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                ρ.1.2 → ρ.2) _ _ qq90 :); have qq92 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq78.stage) qq91 :);
                                                have qq93 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ qq6 _ (fun i => Prop) qq92 (@Transfer.tr_std qq78.stage Type Prop) :); have qq94 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Type) qq5 _ Menu _ (fun i => (World → ℝ) → Prop) qq82 (@Transfer.Prog.rep_readType _ _ _ _ _ qq93) :); have qq95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq24 _ m _ (fun i =>
                                                qq22 (qq78.run i)) qq94 (Rep.reidx qq23 qq78) :); have qq96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq77 _ qq79 qq95 qq80 :); have qq97 := (Transfer.Prog.rep_read _ _ _ _ _
                                                (@ieval._proof_1 I Menu m qq77) _ qq96 :); have qq98 := (@Transfer.Prog.models_push qq78.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read qq6) (Transfer.Prog.push
                                                ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq5 Transfer.Prog.empty Read) qq6) (ieval m qq77) (fun i => ⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩)
                                                (fun i => qq22 (qq78.run i) (qq79 i)) qq93 qq97 :); have qq99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ r _ (fun i => qq28 (qq78.run i)) qq98 (Rep.reidx qq29 qq78) :);
                                                have qq100 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read qq6 (ieval m qq77) r) _ qq99 :); have qq101 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq6 _ (ieval
                                                (ieval m qq77) r) _ (fun i => qq22 (qq78.run i) (qq79 i) (qq28 (qq78.run i))) (@Transfer.Prog.models_empty qq78.stage) qq100 :); have qq102 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                ρ.2) _ _ qq101 :); (Transfer.tr_and (qq77 ∈ q) (r ∈ ieval m qq77) _ _ qq88 qq102 :) :); have qq105 := (@Transfer.tr_ex qq21.stage I (fun i => qq2 (qq9.run (qq21.run i))) (fun i =>
                                                i ∈ q ∧ r ∈ ieval m i) (fun i i_1 => qq10 (qq21.run i) i_1 ∧ qq22 i i_1 (qq28 i)) (Rep.reidx (Rep.reidx qq3 qq9) qq21) qq104 :); have qq108 := (fun (qq106 : ShelfModel.Sample) => @qqq0 (qq2
                                                (qq9.run (qq21.run qq106))) (qq10 (qq21.run qq106)) (qq22 qq106) (qq28 qq106) :); have qq109 := (Transfer.finish _ _ (Transfer.tr_iff (r ∈ pool m q) _ _ _ qq76 qq105) qq108 :);
                                                (Transfer.doneBase qq21.stage _ qq109 :) :); (Transfer.dischargeFixed _ _ Read _ _ qq27 qq110 :) :); (Transfer.discharge _ _ qq24 _ _ qq20 qq111 :) :); (Transfer.discharge _ _
                                                (IPred I) _ _ qq8 qq112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq113 :)
                                              exact Transfer.doneClose _ _ qq115); clear I mem_pool m q r; intro I q m r); rfl

variable {m : I ⟶ᵢ Menu} {q : IPred I}

theorem viable_pool (o : ∀ i, Offers S (m i) (f i))
    (ne : ∃ i, i ∈ q) : Viable S G (pool m q) where
  safe r h :=
    let ⟨i,_,hi⟩ := mem_pool.mp h
    (o i).safe r hi
  upper r h :=
    let ⟨i,_,hi⟩ := mem_pool.mp h
    (o i).viable.upper r hi
  has :=
    let ⟨i,hi⟩ := ne
    let ⟨r,hr,b⟩ := (o i).viable.has
    ⟨r,mem_pool.mpr ⟨i,hi,hr⟩,b⟩

theorem offers_pool (o : ∀ i, Offers S (m i) (f i))
    {x : G.R} (le : ∀ i ∈ q, f i ≤ x) (eq : ∃ i ∈ q, f i = x) :
    Offers S (pool m q) x where
  safe r h :=
    let ⟨i,_,hi⟩ := mem_pool.mp h
    (o i).safe r hi
  le r h :=
    let ⟨i,g,hi⟩ := mem_pool.mp h
    ((o i).le r hi).trans (.of_le (le i g))
  attain := by
    obtain ⟨i,g,rfl⟩ := eq
    obtain ⟨r,h,e⟩ := (o i).attain
    exact ⟨r, mem_pool.mpr ⟨i,g,h⟩, e⟩

end Oracle

open Oracle

/-- Simultaneously maximize on internal fibers of a relation. -/
theorem Reward.maximize [Testable J] (hf : Reward f) (p : J → I → Prop)
    (ne : ∀ j, ∃ i, p j i)
    (hp : IsPredicate (fun z : J ×ᵢ I => p (ifst z) (isnd z))) :
    ∃ g : J ⟶ᵢ I, ∀ j, p j (g j) ∧ ∀ i, p j i → f i ≤ f (g j) := by
  obtain ⟨q,rfl⟩ := curry_pred hp
  obtain ⟨S,m,o⟩ := hf
  obtain ⟨n,en⟩ : IsInternal (fun j => pool m (q j)) := by (set_option backward.isDefEq.respectTransparency false in
                                                            let qq8 := GermKit.U.standard Type
                                                            have qq122 := fun (qq1 : ShelfModel.Stage) => have qq120 := (fun (qq2 : ShelfModel.Sample → Type u_1) (qq3 : Rep qq1 J qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type u_1) (GermKit.U.standard (Type u_1)) _ J _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq118 := (fun (qq4 : ShelfModel.Sample → Type u_2) (qq5 : Rep qq1 I qq4) =>
                                                              have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :);
                                                              have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _ (fun i => Prop) qq7 (@Transfer.tr_std qq1 Type Prop) :); have qq10 := (Transfer.Prog.rep_readType _
                                                              (fun ρ => ρ.1.2 → ρ.2) _ _ qq9 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (IPred I) _ (fun i =>
                                                              qq4 i → Prop) qq6 qq10 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq11 :); have qq116 := (fun (qq13 : Reidx qq1)
                                                              (qq14 : (i : ShelfModel.Sample) → qq2 (qq13.run i) → qq4 (qq13.run i) → Prop) (qq15 : Rep qq13.stage q qq14) => have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
                                                              (GermKit.U.standard (Type u_2)) _ I _ (fun i => qq4 (qq13.run i)) (@Transfer.Prog.models_empty qq13.stage) (Rep.reidx qq5 qq13) :); have qq17 := (Transfer.Prog.models_push _
                                                              (fun ρ => Type) qq8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq13.stage) (@Transfer.tr_std qq13.stage Type World) :); have qq18 := (Transfer.Prog.models_push _
                                                              (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq17 (@Transfer.tr_std qq13.stage Type ℝ) :); have qq19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq18 :);
                                                              have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq13.stage) qq19 :);
                                                              have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _ (fun i => Prop) qq20 (@Transfer.tr_std qq13.stage Type Prop) :);
                                                              have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq21 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Menu _ (fun i =>
                                                              (World → ℝ) → Prop) qq16 qq22 :); have qq24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq23 :); have qq114 := (fun (qq25 : Reidx qq13.stage)
                                                              (qq26 : (i : ShelfModel.Sample) → qq4 (qq13.run (qq25.run i)) → (World → ℝ) → Prop) (qq27 : Rep qq25.stage m qq26) => have qq28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => qq2 (qq13.run (qq25.run i))) (@Transfer.Prog.models_empty qq25.stage) (Rep.reidx (Rep.reidx qq3 qq13) qq25) :);
                                                              have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq25.stage) (@Transfer.tr_std qq25.stage Type World) :);
                                                              have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq29 (@Transfer.tr_std qq25.stage Type ℝ) :); have qq31 := (Transfer.Prog.rep_readType _
                                                              (fun ρ => ρ.1.2 → ρ.2) _ _ qq30 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq25.stage) qq31 :);
                                                              have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _ (fun i => Prop) qq32 (@Transfer.tr_std qq25.stage Type Prop) :);
                                                              have qq34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq33 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Menu _ (fun i =>
                                                              (World → ℝ) → Prop) qq28 qq34 :); have qq36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq35 :); have qq108 := (fun (qq37 : Obj.El (Arr J Menu))
                                                              (qq38 : Reidx qq25.stage) (qq39 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq25.run (qq38.run i))) → (World → ℝ) → Prop) (qq40 : Rep qq38.stage qq37 qq39) =>
                                                              have qq41 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq13) qq25) qq38 :); have qq83 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq13) qq25) qq38 :); have qq106 := (fun (qq42 : Obj.El J)
                                                              (qq43 : Reidx qq38.stage) (qq44 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq25.run (qq38.run (qq43.run i))))) (qq45 : Rep qq43.stage qq42 qq44) => have qq82 := (fun
                                                              (qq46 : ShelfModel.Stage) => have qq47 := (@Transfer.tr_std qq46 (Type (u_2 + 1)) (Type u_2) :); have qq81 := (fun (qq48 : ShelfModel.Sample → Type u_2)
                                                              (qq49 : Rep qq46 I qq48) => have qq50 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ qq48 (@Transfer.Prog.models_empty qq46) qq49 :);
                                                              have qq51 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _ (fun i => Prop) qq50 (@Transfer.tr_std qq46 Type Prop) :);
                                                              have qq52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq51 :); have qq80 := (fun (qq53 : Reidx qq46) (qq54 : (i : ShelfModel.Sample) → qq48 (qq53.run i) → Prop)
                                                              (qq55 : Rep qq53.stage (ieval q qq42) qq54) => have qq56 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => qq48 (qq53.run i))
                                                              (@Transfer.Prog.models_empty qq53.stage) (Rep.reidx qq49 qq53) :); have qq57 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _ (fun i => World)
                                                              (@Transfer.Prog.models_empty qq53.stage) (@Transfer.tr_std qq53.stage Type World) :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i =>
                                                              ℝ) qq57 (@Transfer.tr_std qq53.stage Type ℝ) :); have qq59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq58 :); have qq60 := (Transfer.Prog.models_push _
                                                              (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq53.stage) qq59 :); have qq61 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _
                                                              (fun i => Prop) qq60 (@Transfer.tr_std qq53.stage Type Prop) :); have qq62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq61 :);
                                                              have qq63 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Menu _ (fun i => (World → ℝ) → Prop) qq56 qq62 :); have qq64 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                              ρ.1.2 → ρ.2) _ _ qq63 :); have qq78 := (fun (qq65 : Reidx qq53.stage) (qq66 : (i : ShelfModel.Sample) → qq48 (qq53.run (qq65.run i)) → (World → ℝ) → Prop)
                                                              (qq67 : Rep qq65.stage m qq66) => have qq68 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => qq48 (qq53.run (qq65.run i)))
                                                              (@Transfer.Prog.models_empty qq65.stage) (Rep.reidx (Rep.reidx qq49 qq53) qq65) :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ (ieval q qq42) _
                                                              (fun i => qq54 (qq65.run i)) qq68 (Rep.reidx qq55 qq65) :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → (World → ℝ) → Prop) (Arr I Menu) _ m _ qq66 qq69 qq67 :);
                                                              have qq71 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq65.stage) (@Transfer.tr_std qq65.stage Type World) :);
                                                              have qq72 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq71 (@Transfer.tr_std qq65.stage Type ℝ) :); have qq73 := (Transfer.Prog.rep_readType _
                                                              (fun ρ => ρ.1.2 → ρ.2) _ _ qq72 :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq65.stage) qq73 :);
                                                              have qq75 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _ (fun i => Prop) qq74 (@Transfer.tr_std qq65.stage Type Prop) :);
                                                              have qq76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq75 :); have qq77 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ r =>
                                                              ∃ i, ρ.1.2 i ∧ ρ.2 i r) _ Menu _ qq70 qq76 :); (Transfer.doneBase qq65.stage _ qq77 :) :); (Transfer.discharge _ _ (Arr I Menu) _ _ qq64 qq78 :) :); (Transfer.discharge _ _
                                                              (IPred I) _ _ qq52 qq80 :) :); (Transfer.dischargeFixed _ _ _ _ _ qq47 qq81 :) :); have qq84 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                                                              (Type u_2)) _ I _ (fun i => qq4 (qq13.run (qq25.run (qq38.run (qq43.run i))))) (@Transfer.Prog.models_empty qq43.stage) (Rep.reidx qq83 qq43) :);
                                                              have qq85 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => qq2 (qq13.run (qq25.run (qq38.run (qq43.run i)))))
                                                              (@Transfer.Prog.models_empty qq43.stage) (Rep.reidx qq41 qq43) :); have qq86 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _ (fun i => Prop) qq84
                                                              (@Transfer.tr_std qq43.stage Type Prop) :); have qq87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq86 :); have qq88 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type u_2) (GermKit.U.standard (Type u_2)) _ (IPred I) _ (fun i => qq4 (qq13.run (qq25.run (qq38.run (qq43.run i)))) → Prop) qq85 qq87 :);
                                                              have qq89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J (IPred I)) _ q _ (fun i => qq14 (qq25.run (qq38.run (qq43.run i)))) qq88 (@Rep.reidx _ _ _ q _
                                                              (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q qq14 qq15 qq25) qq38) qq43) :); have qq90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ qq42 _ qq44 qq89 qq45 :);
                                                              have qq91 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (IPred I) q qq42) _ qq90 :); have qq92 := (@Transfer.Prog.models_push qq43.stage ((_ : PUnit.{1}) × Type u_2)
                                                              (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty I) (ieval q qq42) (fun i => ⟨PUnit.unit, qq4
                                                              (qq13.run (qq25.run (qq38.run (qq43.run i))))⟩) (fun i => qq14 (qq25.run (qq38.run (qq43.run i))) (qq44 i)) qq84 qq91 :); have qq93 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              ρ.1.2 → (World → ℝ) → Prop) (Arr I Menu) _ m _ (fun i => qq26 (qq38.run (qq43.run i))) qq92 (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m qq26 qq27 qq38) qq43) :);
                                                              have qq94 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq82) _ qq93 :); have qq95 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _ (fun i => World)
                                                              (@Transfer.Prog.models_empty qq43.stage) (@Transfer.tr_std qq43.stage Type World) :); have qq96 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i =>
                                                              ℝ) qq95 (@Transfer.tr_std qq43.stage Type ℝ) :); have qq97 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq96 :); have qq98 := (Transfer.Prog.models_push _
                                                              (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq43.stage) qq97 :); have qq99 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _
                                                              (fun i => Prop) qq98 (@Transfer.tr_std qq43.stage Type Prop) :); have qq100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq99 :);
                                                              have qq101 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Menu _ (fun i => (World → ℝ) → Prop) qq85 qq100 :); have qq102 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              ρ.1.2 → ρ.2) (Arr J Menu) _ qq37 _ (fun i => qq39 (qq43.run i)) qq101 (@Rep.reidx _ _ _ qq37 qq39 qq40 qq43) :); have qq103 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              ρ.1.1.2) J _ qq42 _ qq44 qq102 qq45 :); have qq104 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J Menu qq37 qq42) _ qq103 :); (Transfer.tr_eq _ _ (pool m (ieval q qq42))
                                                              (ieval qq37 qq42) _ _ qq94 qq104 :) :); (@Transfer.tr_all qq38.stage J (fun i => qq2 (qq13.run (qq25.run (qq38.run i)))) (fun i => pool m (ieval q i) = ieval qq37 i)
                                                              (fun i i_1 => (fun r => ∃ i_2, qq14 (qq25.run (qq38.run i)) i_1 i_2 ∧ qq26 (qq38.run i) i_2 r) = qq39 i i_1) qq41 qq106 :) :); have qq109 := (@Transfer.tr_ex qq25.stage
                                                              (Arr J Menu) (fun i => qq2 (qq13.run (qq25.run i)) → (World → ℝ) → Prop) (fun g => ∀ (i : Obj.El J), pool m (ieval q i) = ieval g i) (fun i g => ∀ (i_1 : qq2 (qq13.run
                                                              (qq25.run i))), (fun r => ∃ i_2, qq14 (qq25.run i) i_1 i_2 ∧ qq26 i i_2 r) = g i_1) qq36 qq108 :); have qq112 := (fun (qq110 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq13.run
                                                              (qq25.run qq110))) ((World → ℝ) → Prop) (fun i r => ∃ i_1, qq14 (qq25.run qq110) i i_1 ∧ qq26 qq110 i_1 r) :); (Transfer.doneBase qq25.stage _
                                                              (Transfer.finish _ _ qq109 qq112) :) :); (Transfer.discharge _ _ (Arr I Menu) _ _ qq24 qq114 :) :); (Transfer.discharge _ _ (Arr J (IPred I)) _ _ qq12 qq116 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_2 + 1)) (Type u_2)) qq118 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq120 :)
                                                            exact AutoInt.of_spec (Transfer.doneClose _ _ qq122))
  obtain ⟨s,hs⟩ := select n (fun j => by
    rw [← en]
    exact viable_pool o (ne j))
  rw [← en] at hs
  have h (j) := mem_pool.mp (hs j).mem
  obtain ⟨g,hg⟩ : ∃ g : J ⟶ᵢ I, ∀ j,
      g j ∈ q j ∧ s (pool m (q j)) ∈ m (g j) := by
    (suffices qqq0 : ∀ {J : Type u_1} {I : Type u_2} (q : J → I → Prop) (m : I → (World → ℝ) → Prop) (s : ((World → ℝ) → Prop) → World → ℝ), (∀ (j : J), ∃ (i : I), q j i ∧ m i (s fun (r : World → ℝ) =>
       ∃ (i : I), q j i ∧ m i r)) → ∃ (g : J → I), ∀ (j : J), q j (g j) ∧ m (g j) (s fun (r : World → ℝ) => ∃ (i : I), q j i ∧ m i r) from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq8 := GermKit.U.standard Type
        let qq9 := fixed Prop
        let qq29 := Arr I Menu
        have qq242 := fun (qq1 : ShelfModel.Stage) => have qq240 := (fun (qq2 : ShelfModel.Sample → Type u_1) (qq3 : Rep qq1 J qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq238 := (fun (qq4 : ShelfModel.Sample → Type u_2) (qq5 : Rep qq1 I qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ qq4
          (@Transfer.Prog.models_empty qq1) qq5 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq9 _ (fun i => Prop) qq7 (@Transfer.tr_std qq1 Type Prop) :); have qq11 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ qq10 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (IPred I) _ (fun i => qq4 i → Prop) qq6 qq11 :); have qq13 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ qq12 :); have qq236 := (fun (qq14 : Reidx qq1) (qq15 : (i : ShelfModel.Sample) → qq2 (qq14.run i) → qq4 (qq14.run i) → Prop) (qq16 : Rep qq14.stage q qq15) => have qq17 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => qq4 (qq14.run i)) (@Transfer.Prog.models_empty qq14.stage) (Rep.reidx qq5 qq14) :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _ (fun i =>
          World) (@Transfer.Prog.models_empty qq14.stage) (@Transfer.tr_std qq14.stage Type World) :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq18 (@Transfer.tr_std qq14.stage Type ℝ) :);
          have qq20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq19 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq14.stage) qq20 :);
          have qq22 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq9 _ (fun i => Prop) qq21 (@Transfer.tr_std qq14.stage Type Prop) :); have qq23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq22 :);
          have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Menu _ (fun i => (World → ℝ) → Prop) qq17 qq23 :); have qq25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq24 :); have qq235 := (fun
          (qq26 : Reidx qq14.stage) (qq27 : (i : ShelfModel.Sample) → qq4 (qq14.run (qq26.run i)) → (World → ℝ) → Prop) (qq28 : Rep qq26.stage m qq27) => have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _ (fun i =>
          World) (@Transfer.Prog.models_empty qq26.stage) (@Transfer.tr_std qq26.stage Type World) :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq30 (@Transfer.tr_std qq26.stage Type ℝ) :);
          have qq32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq31 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq26.stage) qq32 :);
          have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq9 _ (fun i => Prop) qq33 (@Transfer.tr_std qq26.stage Type Prop) :); have qq35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq34 :);
          have qq36 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Menu _ (fun i => (World → ℝ) → Prop) (@Transfer.Prog.models_empty qq26.stage) qq35 :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _
          (fun i => World → ℝ) qq36 qq32 :); have qq38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq37 :); have qq233 := (fun (qq39 : ShelfModel.Sample → ((World → ℝ) → Prop) → World → ℝ) (qq40 : Rep qq26.stage s qq39) =>
          have qq127 := (fun (qq41 : Obj.El J) (qq42 : Reidx qq26.stage) (qq43 : (i : ShelfModel.Sample) → qq2 (qq14.run (qq26.run (qq42.run i)))) (qq44 : Rep qq42.stage qq41 qq43) => have qq45 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq5 qq14) qq26) qq42 :); let qq50 := (ieval q qq41 :); have qq54 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq14) qq26) qq42 :); let qq65 := (ieval s (pool m qq50) :); have qq116 := (fun (qq81 : ShelfModel.Stage) =>
          have qq82 := (@Transfer.tr_std qq81 (Type (u_2 + 1)) (Type u_2) :); have qq115 := (fun (qq83 : ShelfModel.Sample → Type u_2) (qq84 : Rep qq81 I qq83) => have qq85 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
          (GermKit.U.standard (Type u_2)) _ I _ qq83 (@Transfer.Prog.models_empty qq81) qq84 :); have qq86 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq9 _ (fun i => Prop) qq85 (@Transfer.tr_std qq81 Type Prop) :);
          have qq87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq86 :); have qq114 := (fun (qq88 : Reidx qq81) (qq89 : (i : ShelfModel.Sample) → qq83 (qq88.run i) → Prop) (qq90 : Rep qq88.stage qq50 qq89) =>
          have qq91 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => qq83 (qq88.run i)) (@Transfer.Prog.models_empty qq88.stage) (Rep.reidx qq84 qq88) :);
          have qq92 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq88.stage) (@Transfer.tr_std qq88.stage Type World) :); have qq93 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq92 (@Transfer.tr_std qq88.stage Type ℝ) :); have qq94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq93 :); have qq95 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq88.stage) qq94 :); have qq96 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq9 _ (fun i => Prop) qq95 (@Transfer.tr_std qq88.stage Type Prop) :);
          have qq97 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq96 :); have qq98 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Menu _ (fun i => (World → ℝ) → Prop) qq91 qq97 :);
          have qq99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq98 :); have qq113 := (fun (qq100 : Reidx qq88.stage) (qq101 : (i : ShelfModel.Sample) → qq83 (qq88.run (qq100.run i)) → (World → ℝ) → Prop)
          (qq102 : Rep qq100.stage m qq101) => have qq103 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => qq83 (qq88.run (qq100.run i))) (@Transfer.Prog.models_empty qq100.stage)
          (Rep.reidx (Rep.reidx qq84 qq88) qq100) :); have qq104 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ qq50 _ (fun i => qq89 (qq100.run i)) qq103 (Rep.reidx qq90 qq100) :);
          have qq105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → (World → ℝ) → Prop) qq29 _ m _ qq101 qq104 qq102 :); have qq106 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _ (fun i => World)
          (@Transfer.Prog.models_empty qq100.stage) (@Transfer.tr_std qq100.stage Type World) :); have qq107 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq106 (@Transfer.tr_std qq100.stage Type ℝ) :);
          have qq108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq107 :); have qq109 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq100.stage) qq108 :);
          have qq110 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq9 _ (fun i => Prop) qq109 (@Transfer.tr_std qq100.stage Type Prop) :); have qq111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq110 :);
          have qq112 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ r => ∃ i, ρ.1.2 i ∧ ρ.2 i r) _ Menu _ qq105 qq111 :); (Transfer.doneBase qq100.stage _ qq112 :) :); (Transfer.discharge _ _ qq29 _ _ qq99 qq113 :) :);
          (Transfer.discharge _ _ (IPred I) _ _ qq87 qq114 :) :); (Transfer.dischargeFixed _ _ _ _ _ qq82 qq115 :) :); have qq125 := (fun (qq46 : Obj.El I) (qq47 : Reidx qq42.stage) (qq48 : (i : ShelfModel.Sample) → qq4 (qq14.run (qq26.run
          (qq42.run (qq47.run i))))) (qq49 : Rep qq47.stage qq46 qq48) => have qq51 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => qq4 (qq14.run (qq26.run (qq42.run (qq47.run i)))))
          (@Transfer.Prog.models_empty qq47.stage) (Rep.reidx qq45 qq47) :); have qq52 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq9 _ (fun i => Prop) qq51 (@Transfer.tr_std qq47.stage Type Prop) :);
          have qq53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq52 :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => qq2 (qq14.run (qq26.run (qq42.run
          (qq47.run i))))) (@Transfer.Prog.models_empty qq47.stage) (Rep.reidx qq54 qq47) :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (IPred I) _ (fun i => qq4 (qq14.run (qq26.run
          (qq42.run (qq47.run i)))) → Prop) qq55 qq53 :); have qq57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J (IPred I)) _ q _ (fun i => qq15 (qq26.run (qq42.run (qq47.run i)))) qq56 (@Rep.reidx _ _ _ q _
          (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q qq15 qq16 qq26) qq42) qq47) :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ qq41 _ (fun i => qq43 (qq47.run i)) qq57 (Rep.reidx qq44 qq47) :);
          have qq59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (IPred I) q qq41) _ qq58 :); have qq60 := (@Transfer.Prog.models_push qq47.stage ((_ : (_ : PUnit.{1}) × Type u_2) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I qq9)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ => Type) qq8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty I) qq9) qq50 (fun i => ⟨⟨PUnit.unit, qq4 (qq14.run
          (qq26.run (qq42.run (qq47.run i))))⟩, Prop⟩) (fun i => qq15 (qq26.run (qq42.run (qq47.run i))) (qq43 (qq47.run i))) qq52 qq59 :); have qq61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq46 _ qq48 qq60 qq49 :);
          have qq62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq9 qq50 qq46) _ qq61 :); have qq63 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq9 _ (ieval qq50 qq46) _ (fun i => qq15 (qq26.run (qq42.run (qq47.run i)))
          (qq43 (qq47.run i)) (qq48 i)) (@Transfer.Prog.models_empty qq47.stage) qq62 :); have qq64 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq63 :); have qq66 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _
          (fun i => World) (@Transfer.Prog.models_empty qq47.stage) (@Transfer.tr_std qq47.stage Type World) :); have qq67 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq66
          (@Transfer.tr_std qq47.stage Type ℝ) :); have qq68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq67 :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ)
          (@Transfer.Prog.models_empty qq47.stage) qq68 :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq9 _ (fun i => Prop) qq69 (@Transfer.tr_std qq47.stage Type Prop) :); have qq71 := (Transfer.Prog.models_push _
          (fun ρ => Type) qq8 _ Menu _ (fun i => (World → ℝ) → Prop) qq51 (@Transfer.Prog.rep_readType _ _ _ _ _ qq70) :); have qq72 := (Rep.reidx (@Rep.reidx _ qq29 _ m qq27 qq28 qq42) qq47 :); have qq73 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ρ.2) qq29 _ m _ (fun i => qq27 (qq42.run (qq47.run i))) qq71 qq72 :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq46 _ qq48 qq73 qq49 :); have qq75 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I Menu m qq46) _ qq74 :); have qq76 := (@Transfer.Prog.models_push qq47.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read qq9) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) qq8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq8 Transfer.Prog.empty Read) qq9) (ieval m qq46) (fun i => ⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩) (fun i => qq27 (qq42.run (qq47.run i)) (qq48 i)) qq70 qq75 :);
          have qq77 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Menu _ (fun i => (World → ℝ) → Prop) (@Transfer.Prog.models_empty qq47.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq70) :);
          have qq78 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) qq77 qq68 :); have qq79 := (Rep.reidx (@Rep.reidx _ _ _ s qq39 qq40 qq42) qq47 :); have qq80 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) (Arr Menu Read) _ s _ (fun i => qq39 (qq42.run (qq47.run i))) qq78 qq79 :); have qq117 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq116) _ (@Transfer.Prog.models_push _ _ _ qq29 _ m _ _
          (@Transfer.Prog.models_push _ _ _ _ _ qq50 _ _ qq51 qq59) qq72) :); have qq118 := (@Transfer.Prog.models_push qq47.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Menu (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Menu Read) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq8 Transfer.Prog.empty Menu) Read) s)
          (pool m qq50) (fun i => ⟨⟨⟨PUnit.unit, (World → ℝ) → Prop⟩, World → ℝ⟩, qq39 (qq42.run (qq47.run i))⟩) (fun i r => ∃ i_1, qq15 (qq26.run (qq42.run (qq47.run i))) (qq43 (qq47.run i)) i_1 ∧ qq27 (qq42.run
          (qq47.run i)) i_1 r) qq80 qq117 :); have qq119 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Menu Read s (pool m qq50)) _ qq118 :); have qq120 := (@Transfer.Prog.models_push qq47.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Read (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read qq9) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) qq8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq8 Transfer.Prog.empty Read) qq9) (ieval m qq46)) qq65 (fun i => ⟨⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩, qq27 (qq42.run (qq47.run i)) (qq48 i)⟩) (fun i => qq39 (qq42.run
          (qq47.run i)) fun r => ∃ i_1, qq15 (qq26.run (qq42.run (qq47.run i))) (qq43 (qq47.run i)) i_1 ∧ qq27 (qq42.run (qq47.run i)) i_1 r) qq76 qq119 :); have qq121 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read qq9
          (ieval m qq46) qq65) _ qq120 :); have qq122 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq9 _ (ieval (ieval m qq46) qq65) _ (fun i => qq27 (qq42.run (qq47.run i)) (qq48 i) (qq39 (qq42.run (qq47.run i)) fun r => ∃ i_1, qq15
          (qq26.run (qq42.run (qq47.run i))) (qq43 (qq47.run i)) i_1 ∧ qq27 (qq42.run (qq47.run i)) i_1 r)) (@Transfer.Prog.models_empty qq47.stage) qq121 :); have qq123 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq122 :);
          (Transfer.tr_and (qq46 ∈ qq50) (qq65 ∈ ieval m qq46) _ _ qq64 qq123 :) :); (@Transfer.tr_ex qq42.stage I (fun i => qq4 (qq14.run (qq26.run (qq42.run i)))) (fun i => i ∈ qq50 ∧ qq65 ∈ ieval m i) (fun i i_1 => qq15 (qq26.run
          (qq42.run i)) (qq43 i) i_1 ∧ qq27 (qq42.run i) i_1 (qq39 (qq42.run i) fun r => ∃ i_2, qq15 (qq26.run (qq42.run i)) (qq43 i) i_2 ∧ qq27 (qq42.run i) i_2 r)) qq45 qq125 :) :); have qq128 := (Transfer.tr_all _ _ (fun j =>
          ∃ i ∈ ieval q j, ieval s (pool m (ieval q j)) ∈ ieval m i) (fun i j => ∃ i_1, qq15 (qq26.run i) j i_1 ∧ qq27 i i_1 (qq39 i fun r => ∃ i_2, qq15 (qq26.run i) j i_2 ∧ qq27 i i_2 r)) (Rep.reidx (Rep.reidx qq3 qq14) qq26) qq127 :);
          have qq232 := (fun (qq129 : Reidx qq26.stage) (qq130 : ∀ (i : ShelfModel.Sample) (j : qq2 (qq14.run (qq26.run (qq129.run i)))), ∃ i_1, qq15 (qq26.run (qq129.run i)) j i_1 ∧ qq27 (qq129.run i) i_1 (qq39 (qq129.run i) fun r =>
          ∃ i_2, qq15 (qq26.run (qq129.run i)) j i_2 ∧ qq27 (qq129.run i) i_2 r)) => have qq131 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq14) qq26) qq129 :); have qq132 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
          (Type u_1)) _ J _ (fun i => qq2 (qq14.run (qq26.run (qq129.run i)))) (@Transfer.Prog.models_empty qq129.stage) qq131 :); have qq133 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq14) qq26) qq129 :);
          have qq134 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => qq4 (qq14.run (qq26.run (qq129.run i)))) qq132 qq133 :); have qq135 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ qq134 :); have qq227 := (fun (qq136 : Obj.El (Arr J I)) (qq137 : Reidx qq129.stage) (qq138 : (i : ShelfModel.Sample) → qq2 (qq14.run (qq26.run (qq129.run (qq137.run i)))) → qq4 (qq14.run (qq26.run (qq129.run
          (qq137.run i))))) (qq139 : Rep qq137.stage qq136 qq138) => have qq225 := (fun (qq140 : Obj.El J) (qq141 : Reidx qq137.stage) (qq142 : (i : ShelfModel.Sample) → qq2 (qq14.run (qq26.run (qq129.run (qq137.run (qq141.run i))))))
          (qq143 : Rep qq141.stage qq140 qq142) => let qq144 := (ieval q qq140 :); let qq145 := (ieval qq136 qq140 :); have qq146 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => qq4
          (qq14.run (qq26.run (qq129.run (qq137.run (qq141.run i)))))) (@Transfer.Prog.models_empty qq141.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ qq133 qq137) qq141) :); have qq147 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq8 _ qq9 _ (fun i => Prop) qq146 (@Transfer.tr_std qq141.stage Type Prop) :); have qq148 := (Rep.reidx (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q qq15 qq16 qq26) qq129) qq137) qq141 :);
          have qq149 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => qq2 (qq14.run (qq26.run (qq129.run (qq137.run (qq141.run i)))))) (@Transfer.Prog.models_empty qq141.stage)
          (@Rep.reidx _ _ _ J _ (Rep.reidx qq131 qq137) qq141) :); have qq150 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq147 :); have qq151 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
          (Type u_2)) _ (IPred I) _ (fun i => qq4 (qq14.run (qq26.run (qq129.run (qq137.run (qq141.run i))))) → Prop) qq149 qq150 :); have qq152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J (IPred I)) _ q _ (fun i => qq15
          (qq26.run (qq129.run (qq137.run (qq141.run i))))) qq151 qq148 :); have qq153 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ qq140 _ qq142 qq152 qq143 :); have qq154 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J
          (IPred I) q qq140) _ qq153 :); have qq155 := (@Transfer.Prog.models_push qq141.stage ((_ : (_ : PUnit.{1}) × Type u_2) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I qq9) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ => Type) qq8
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty I) qq9) qq144 (fun i => ⟨⟨PUnit.unit, qq4 (qq14.run (qq26.run (qq129.run (qq137.run (qq141.run i)))))⟩, Prop⟩) (fun i => qq15
          (qq26.run (qq129.run (qq137.run (qq141.run i)))) (qq142 i)) qq147 qq154 :); have qq156 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => qq4 (qq14.run (qq26.run (qq129.run
          (qq137.run (qq141.run i)))))) qq149 (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ qq133 qq137) qq141) :); have qq157 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J I) _ qq136 _ (fun i => qq138 (qq141.run i)) qq156
          (Rep.reidx qq139 qq141) :); have qq158 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ qq140 _ qq142 qq157 qq143 :); have qq159 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I qq136 qq140) _ qq158 :);
          have qq160 := (@Transfer.Prog.models_push qq141.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_2) × Type) (fun ρ => ρ.1.2 → ρ.2)
          (Arr I qq9) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ => Type) qq8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty I) qq9) qq144) qq145 (fun i =>
          ⟨⟨⟨PUnit.unit, qq4 (qq14.run (qq26.run (qq129.run (qq137.run (qq141.run i)))))⟩, Prop⟩, qq15 (qq26.run (qq129.run (qq137.run (qq141.run i)))) (qq142 i)⟩) (fun i => qq138 (qq141.run i) (qq142 i)) qq155 qq159 :);
          have qq161 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq9 qq144 qq145) _ qq160 :); have qq162 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq9 _ (ieval qq144 qq145) _ (fun i => qq15 (qq26.run (qq129.run (qq137.run
          (qq141.run i)))) (qq142 i) (qq138 (qq141.run i) (qq142 i))) (@Transfer.Prog.models_empty qq141.stage) qq161 :); have qq163 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq162 :); let qq164 := (ieval m qq145 :);
          let qq165 := (ieval s (pool m qq144) :); have qq166 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq141.stage) (@Transfer.tr_std qq141.stage Type World) :);
          have qq167 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq166 (@Transfer.tr_std qq141.stage Type ℝ) :); have qq168 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq167 :);
          have qq169 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq141.stage) qq168 :); have qq170 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq9 _ (fun i =>
          Prop) qq169 (@Transfer.tr_std qq141.stage Type Prop) :); have qq171 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Menu _ (fun i => (World → ℝ) → Prop) qq146 (@Transfer.Prog.rep_readType _ _ _ _ _ qq170) :);
          have qq172 := (Rep.reidx (@Rep.reidx _ qq29 _ m _ (@Rep.reidx _ qq29 _ m qq27 qq28 qq129) qq137) qq141 :); have qq173 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq29 _ m _ (fun i => qq27 (qq129.run (qq137.run
          (qq141.run i)))) qq171 qq172 :); have qq174 := (@Transfer.Prog.models_push qq141.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_2) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type u_2) × Type) (fun ρ => ρ.1.2 → ρ.2) qq29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ => Type) qq8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard
          (Type u_2)) Transfer.Prog.empty I) Menu) m) qq145 (fun i => ⟨⟨⟨PUnit.unit, qq4 (qq14.run (qq26.run (qq129.run (qq137.run (qq141.run i)))))⟩, (World → ℝ) → Prop⟩, qq27 (qq129.run (qq137.run (qq141.run i)))⟩) (fun i => qq138
          (qq141.run i) (qq142 i)) qq173 qq159 :); have qq175 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Menu m qq145) _ qq174 :); have qq176 := (@Transfer.Prog.models_push qq141.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
          (fun ρ => ρ.1.2 → ρ.2) (Arr Read qq9) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq8 Transfer.Prog.empty Read) qq9) qq164 (fun i =>
          ⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩) (fun i => qq27 (qq129.run (qq137.run (qq141.run i))) (qq138 (qq141.run i) (qq142 i))) qq170 qq175 :); have qq177 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Menu _ (fun i =>
          (World → ℝ) → Prop) (@Transfer.Prog.models_empty qq141.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq170) :); have qq178 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) qq177 qq168 :);
          have qq179 := (Rep.reidx (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s qq39 qq40 qq129) qq137) qq141 :); have qq180 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Menu Read) _ s _ (fun i => qq39 (qq129.run (qq137.run
          (qq141.run i)))) qq178 qq179 :); have qq216 := (fun (qq181 : ShelfModel.Stage) => have qq182 := (@Transfer.tr_std qq181 (Type (u_2 + 1)) (Type u_2) :); have qq215 := (fun (qq183 : ShelfModel.Sample → Type u_2)
          (qq184 : Rep qq181 I qq183) => have qq185 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ qq183 (@Transfer.Prog.models_empty qq181) qq184 :); have qq186 := (Transfer.Prog.models_push _
          (fun ρ => Type) qq8 _ qq9 _ (fun i => Prop) qq185 (@Transfer.tr_std qq181 Type Prop) :); have qq187 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq186 :); have qq214 := (fun (qq188 : Reidx qq181)
          (qq189 : (i : ShelfModel.Sample) → qq183 (qq188.run i) → Prop) (qq190 : Rep qq188.stage qq144 qq189) => have qq191 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => qq183
          (qq188.run i)) (@Transfer.Prog.models_empty qq188.stage) (Rep.reidx qq184 qq188) :); have qq192 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq188.stage)
          (@Transfer.tr_std qq188.stage Type World) :); have qq193 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq192 (@Transfer.tr_std qq188.stage Type ℝ) :); have qq194 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ qq193 :); have qq195 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq188.stage) qq194 :); have qq196 := (Transfer.Prog.models_push _
          (fun ρ => Type) qq8 _ qq9 _ (fun i => Prop) qq195 (@Transfer.tr_std qq188.stage Type Prop) :); have qq197 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq196 :); have qq198 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq8 _ Menu _ (fun i => (World → ℝ) → Prop) qq191 qq197 :); have qq199 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq198 :); have qq213 := (fun (qq200 : Reidx qq188.stage)
          (qq201 : (i : ShelfModel.Sample) → qq183 (qq188.run (qq200.run i)) → (World → ℝ) → Prop) (qq202 : Rep qq200.stage m qq201) => have qq203 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _
          (fun i => qq183 (qq188.run (qq200.run i))) (@Transfer.Prog.models_empty qq200.stage) (Rep.reidx (Rep.reidx qq184 qq188) qq200) :); have qq204 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ qq144 _ (fun i =>
          qq189 (qq200.run i)) qq203 (Rep.reidx qq190 qq200) :); have qq205 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → (World → ℝ) → Prop) qq29 _ m _ qq201 qq204 qq202 :); have qq206 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq200.stage) (@Transfer.tr_std qq200.stage Type World) :); have qq207 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq206
          (@Transfer.tr_std qq200.stage Type ℝ) :); have qq208 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq207 :); have qq209 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ)
          (@Transfer.Prog.models_empty qq200.stage) qq208 :); have qq210 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq9 _ (fun i => Prop) qq209 (@Transfer.tr_std qq200.stage Type Prop) :);
          have qq211 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq210 :); have qq212 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ r => ∃ i, ρ.1.2 i ∧ ρ.2 i r) _ Menu _ qq205 qq211 :);
          (Transfer.doneBase qq200.stage _ qq212 :) :); (Transfer.discharge _ _ qq29 _ _ qq199 qq213 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq187 qq214 :) :); (Transfer.dischargeFixed _ _ _ _ _ qq182 qq215 :) :);
          have qq217 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq216) _ (@Transfer.Prog.models_push _ _ _ qq29 _ m _ _ (@Transfer.Prog.models_push _ _ _ _ _ qq144 _ _ qq146 qq154) qq172) :);
          have qq218 := (@Transfer.Prog.models_push qq141.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Menu (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
          (Arr Menu Read) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq8 Transfer.Prog.empty Menu) Read) s) (pool m qq144) (fun i =>
          ⟨⟨⟨PUnit.unit, (World → ℝ) → Prop⟩, World → ℝ⟩, qq39 (qq129.run (qq137.run (qq141.run i)))⟩) (fun i r => ∃ i_1, qq15 (qq26.run (qq129.run (qq137.run (qq141.run i)))) (qq142 i) i_1 ∧ qq27 (qq129.run (qq137.run
          (qq141.run i))) i_1 r) qq180 qq217 :); have qq219 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Menu Read s (pool m qq144)) _ qq218 :); have qq220 := (@Transfer.Prog.models_push qq141.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Read (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read qq9) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) qq8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq8 Transfer.Prog.empty Read) qq9) qq164) qq165 (fun i => ⟨⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩, qq27 (qq129.run (qq137.run (qq141.run i))) (qq138 (qq141.run i)
          (qq142 i))⟩) (fun i => qq39 (qq129.run (qq137.run (qq141.run i))) fun r => ∃ i_1, qq15 (qq26.run (qq129.run (qq137.run (qq141.run i)))) (qq142 i) i_1 ∧ qq27 (qq129.run (qq137.run (qq141.run i))) i_1 r) qq176 qq219 :);
          have qq221 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read qq9 qq164 qq165) _ qq220 :); have qq222 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq9 _ (ieval qq164 qq165) _ (fun i => qq27 (qq129.run (qq137.run
          (qq141.run i))) (qq138 (qq141.run i) (qq142 i)) (qq39 (qq129.run (qq137.run (qq141.run i))) fun r => ∃ i_1, qq15 (qq26.run (qq129.run (qq137.run (qq141.run i)))) (qq142 i) i_1 ∧ qq27 (qq129.run (qq137.run (qq141.run i))) i_1 r))
          (@Transfer.Prog.models_empty qq141.stage) qq221 :); have qq223 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq222 :); (Transfer.tr_and (qq145 ∈ qq144) (qq165 ∈ qq164) _ _ qq163 qq223 :) :); (@Transfer.tr_all qq137.stage J
          (fun i => qq2 (qq14.run (qq26.run (qq129.run (qq137.run i))))) (fun j => ieval qq136 j ∈ ieval q j ∧ ieval s (pool m (ieval q j)) ∈ ieval m (ieval qq136 j)) (fun i j => qq15 (qq26.run (qq129.run (qq137.run i))) j
          (qq138 i j) ∧ qq27 (qq129.run (qq137.run i)) (qq138 i j) (qq39 (qq129.run (qq137.run i)) fun r => ∃ i_1, qq15 (qq26.run (qq129.run (qq137.run i))) j i_1 ∧ qq27 (qq129.run (qq137.run i)) i_1 r)) (Rep.reidx qq131 qq137) qq225 :) :);
          have qq228 := (@Transfer.tr_ex qq129.stage (Arr J I) (fun i => qq2 (qq14.run (qq26.run (qq129.run i))) → qq4 (qq14.run (qq26.run (qq129.run i)))) (fun g => ∀ (j : Obj.El J), ieval g j ∈ ieval q j ∧ ieval s (pool m
          (ieval q j)) ∈ ieval m (ieval g j)) (fun i g => ∀ (j : qq2 (qq14.run (qq26.run (qq129.run i)))), qq15 (qq26.run (qq129.run i)) j (g j) ∧ qq27 (qq129.run i) (g j) (qq39 (qq129.run i) fun r => ∃ i_1, qq15 (qq26.run
          (qq129.run i)) j i_1 ∧ qq27 (qq129.run i) i_1 r)) qq135 qq227 :); have qq230 := (fun (qq229 : ShelfModel.Sample) => qqq0 _ _ _ (qq130 qq229) :); (Transfer.doneBase qq129.stage _ (Transfer.finish _ _ qq228 qq230) :) :);
          (Transfer.dischargeProof _ _ _ h _ qq128 qq232 :) :); (Transfer.dischargeFixed _ _ (Arr Menu Read) _ _ qq38 qq233 :) :); (Transfer.discharge _ _ qq29 _ _ qq25 qq235 :) :); (Transfer.discharge _ _ (Arr J
          (IPred I)) _ _ qq13 qq236 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_2 + 1)) (Type u_2)) qq238 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq240 :)
        exact Transfer.doneClose _ _ qq242); rename_i qqc0; clear I J f maximize qqc0 q ne hp m o n en s hs h; intro J I q m s h)
    exact Classical.skolem.mp h
  refine ⟨g,fun j => ⟨(hg j).1,fun i hi => Scale.R.le_iff.mpr ?_⟩⟩
  obtain ⟨r,hr,e⟩ := (o i).attain
  exact (e.symm.le.trans ((hs j).beats r (mem_pool.mpr ⟨i,hi,hr⟩))).trans
    ((o _).le _ (hg j).2)

theorem Reward.exists_maxOn (hf : Reward f) (p : I → Prop)
    (ne : ∃ i, p i)
    (hp : IsPredicate p) :
    ∃ i, p i ∧ ∀ k, p k → f k ≤ f i := by
  obtain ⟨q,hq⟩ := hp
  have : p = fun i => i ∈ q := funext fun i => propext (hq i)
  subst p
  obtain ⟨g,hg⟩ := hf.maximize (hp := by (set_option backward.isDefEq.respectTransparency false in
                               let qq4 := GermKit.U.standard (Type u_1)
                               let qq6 := GermKit.U.standard Type
                               let qq7 := fixed Prop
                               let qq16 := ProdObj (fixed Unit) I
                               let qq21 := Arr qq16 qq7
                               have qq61 := fun (qq1 : ShelfModel.Stage) => have qq59 := (fun (qq2 : ShelfModel.Sample → Type u_1) (qq3 : Rep qq1 I qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq4 _ I _ qq2
                                 (@Transfer.Prog.models_empty qq1) qq3 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq7 _ (fun i => Prop) qq5 (@Transfer.tr_std qq1 Type Prop) :);
                                 have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq8 :); have qq58 := (fun (qq10 : Reidx qq1) (qq11 : (i : ShelfModel.Sample) → qq2 (qq10.run i) → Prop) (qq12 : Rep qq10.stage q qq11) =>
                                 have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (fixed Unit) _ (fun i => Unit) (@Transfer.Prog.models_empty qq10.stage) (@Transfer.tr_std qq10.stage Type Unit) :);
                                 have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq4 _ I _ (fun i => qq2 (qq10.run i)) qq13 (Rep.reidx qq3 qq10) :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                 ρ.1.2 × ρ.2) _ _ qq14 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq4 _ qq16 _ (fun i => Unit × qq2 (qq10.run i)) (@Transfer.Prog.models_empty qq10.stage) qq15 :);
                                 have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq7 _ (fun i => Prop) qq17 (@Transfer.tr_std qq10.stage Type Prop) :); have qq19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                 ρ.1.2 → ρ.2) _ _ qq18 :); have qq52 := (fun (qq20 : Obj.El qq21) (qq22 : Reidx qq10.stage) (qq23 : (i : ShelfModel.Sample) → Unit × qq2 (qq10.run (qq22.run i)) → Prop) (qq24 : Rep qq22.stage qq20 qq23) =>
                                 have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (fixed Unit) _ (fun i => Unit) (@Transfer.Prog.models_empty qq22.stage) (@Transfer.tr_std qq22.stage Type Unit) :);
                                 have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq4 _ I _ (fun i => qq2 (qq10.run (qq22.run i))) qq25 (Rep.reidx (Rep.reidx qq3 qq10) qq22) :); have qq27 := (Transfer.Prog.rep_readType _
                                 (fun ρ => ρ.1.2 × ρ.2) _ _ qq26 :); have qq50 := (fun (qq28 : Obj.El qq16) (qq29 : Reidx qq22.stage) (qq30 : (i : ShelfModel.Sample) → Unit × qq2 (qq10.run (qq22.run (qq29.run i))))
                                 (qq31 : Rep qq29.stage qq28 qq30) => have qq32 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq10) qq22) qq29 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq4 _ I _ (fun i => qq2 (qq10.run
                                 (qq22.run (qq29.run i)))) (@Transfer.Prog.models_empty qq29.stage) qq32 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq7 _ (fun i => Prop) qq33
                                 (@Transfer.tr_std qq29.stage Type Prop) :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qq7) _ q _ (fun i => qq11 (qq22.run (qq29.run i))) qq34 (Rep.reidx
                                 (Rep.reidx qq12 qq22) qq29) :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (fixed Unit) _ (fun i => Unit) (@Transfer.Prog.models_empty qq29.stage)
                                 (@Transfer.tr_std qq29.stage Type Unit) :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq4 _ I _ (fun i => qq2 (qq10.run (qq22.run (qq29.run i)))) qq36 qq32 :);
                                 have qq38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) qq16 _ qq28 _ qq30 qq37 qq31 :); have qq39 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (fixed Unit) I qq28) _ qq38 :);
                                 have qq40 := (@Transfer.Prog.models_push qq29.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type)
                                 (fun ρ => ρ.1.2 → ρ.2) (Arr I qq7) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) qq6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) qq4 Transfer.Prog.empty I) qq7) q) (isnd qq28)
                                 (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq10.run (qq22.run (qq29.run i)))⟩, Prop⟩, qq11 (qq22.run (qq29.run i))⟩) (fun i => (qq30 i).2) qq35 qq39 :); have qq41 := (Transfer.Prog.rep_read _ _ _ _ _
                                 (@ieval._proof_1 I qq7 q (isnd qq28)) _ qq40 :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq7 _ (ieval q (isnd qq28)) _ (fun i => qq11 (qq22.run (qq29.run i)) (qq30 i).2)
                                 (@Transfer.Prog.models_empty qq29.stage) qq41 :); have qq43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq42 :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq4 _ qq16 _ (fun i =>
                                 Unit × qq2 (qq10.run (qq22.run (qq29.run i)))) (@Transfer.Prog.models_empty qq29.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq37) :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq7 _
                                 (fun i => Prop) qq44 (@Transfer.tr_std qq29.stage Type Prop) :); have qq46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq21 _ qq20 _ (fun i => qq23 (qq29.run i)) qq45 (Rep.reidx qq24 qq29) :);
                                 have qq47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq16 _ qq28 _ qq30 qq46 qq31 :); have qq48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq16 qq7 qq20 qq28) _ qq47 :);
                                 (Transfer.tr_eq _ _ _ (ieval qq20 qq28) _ _ (Transfer.rep_truthData (isnd qq28 ∈ q) _ qq43) qq48 :) :); (Transfer.tr_all qq16 _ (fun i => truthData (isnd i ∈ q) = ieval qq20 i) (fun i i_1 => qq11
                                 (qq22.run i) i_1.2 = qq23 i i_1) qq27 qq50 :) :); have qq53 := (@Transfer.tr_ex qq10.stage qq21 (fun i => Unit × qq2 (qq10.run i) → Prop) (fun g => ∀ (i : Obj.El qq16), truthData (isnd i ∈ q) = ieval g i)
                                 (fun i g => ∀ (i_1 : Unit × qq2 (qq10.run i)), qq11 i i_1.2 = g i_1) qq19 qq52 :); have qq56 := (fun (qq54 : ShelfModel.Sample) => @AutoInt.solve (Unit × qq2 (qq10.run qq54)) Prop (fun i =>
                                 qq11 qq54 i.2) :); (Transfer.doneBase qq10.stage _ (Transfer.finish _ _ qq53 qq56) :) :); (Transfer.discharge _ _ (IPred I) _ _ qq9 qq58 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq59 :)
                               exact AutoInt.of_pred (AutoInt.of_spec (Transfer.doneClose _ _ qq61)))) (fun (_ : fixed Unit) i => i ∈ q) (fun _ => ne)
  exact ⟨_,hg (std ())⟩

set_option maxHeartbeats 4000000 in
theorem Reward.exists_max [Nonempty I] (hf : Reward f) : ∃ i, ∀ k, f k ≤ f i := by
  obtain ⟨i,_,h⟩ := hf.exists_maxOn (hp := by (set_option backward.isDefEq.respectTransparency false in
                                    have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                      (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                      (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q23 := (fun (q7 : Obj.El (Arr I (fixed Prop))) (q8 : Reidx q1)
                                      (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage q7 q9) => have q21 := (fun (q11 : Obj.El I) (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i)))
                                      (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.rep_truthData _ _ (@Transfer.tr_const q12.stage True) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                      (Type u_1)) _ I _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                      (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q16 (@Transfer.tr_std q12.stage Type Prop) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ q7 _
                                      (fun i => q9 (q12.run i)) q17 (Rep.reidx q10 q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q11 _ q13 q18 q14 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (@ieval._proof_1 I (fixed Prop) q7 q11) _ q19 :); (Transfer.tr_eq _ _ _ (ieval q7 q11) _ _ q15 q20 :) :); (Transfer.tr_all _ _ (fun i => truthData True = ieval q7 i) (fun i i_1 => True = q9 i i_1)
                                      (Rep.reidx q3 q8) q21 :) :); have q24 := (Transfer.tr_ex (Arr I (fixed Prop)) _ (fun g => ∀ (i : Obj.El I), truthData True = ieval g i) (fun i g => ∀ (i : q2 i), True = g i) q6 q23 :); have q26 := (fun
                                      (q25 : ShelfModel.Sample) => @AutoInt.solve (q2 q25) Prop (fun i => True) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q24 q26) :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q28 :)
                                    exact AutoInt.of_pred (AutoInt.of_spec (Transfer.doneClose _ _ q30)))) (fun _ => True) (by simp)
  exact ⟨i,fun k => h k trivial⟩

set_option maxHeartbeats 4000000 in
/-- Arbitrarily many internal tasks for a Global family. -/
theorem Global.maximize (hf : Global f) (p : J → I → Prop)
    (ne : ∀ j, ∃ i, p j i)
    (hp : IsPredicate (fun z : J ×ᵢ I => p (ifst z) (isnd z))) :
    ∃ g : J ⟶ᵢ I, ∀ j, p j (g j) ∧ ∀ i, p j i → f i ≤ f (g j) := by
  obtain ⟨q,rfl⟩ := curry_pred hp
  obtain ⟨r,hr⟩ := hf
  have b (i : I) : r i ≤ horizonH := by (set_option backward.isDefEq.respectTransparency false in
                                         let qq2 := ieval r i
                                         have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let qq4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                         let qq5 := Tropic.Step.one qq4
                                         let qq6 := qq2 - Scale.R.val (f i)
                                         have qq7 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) qq5 qq6) (@Iff.refl _) (hr i)
                                         let qq9 := Tropic.Op.sub qq4 qq2 horizonH
                                         let qq10 : (Tropic.Basis qq4) := { base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => qq5) fun h => horizonH)) (Tropic.fork qq4 3 (fun h => qq9)
                                           (Tropic.fork qq4 4 (fun h => qq2) fun h => Scale.R.val (f i))) }
                                         have qq11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq10 3 qq9 11 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 2 horizonH 11 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 4 qq2 11 rfl rfl)
                                           (Tropic.Op.subRow qq4 qq2 horizonH)
                                         have qq12 := Tropic.spot_intro qq4 qq10 5 (Scale.R.val (f i)) 11 rfl rfl
                                         have qq13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq10 0 qq6 11 rfl rfl) _ _ qq12 _ _ (Tropic.spot_intro qq4 qq10 4 qq2 11 rfl rfl) (Tropic.Op.subRow qq4 qq2 (Scale.R.val (f i)))
                                         have qq14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq11) _ qq13
                                         have qq22 := Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) horizonH
                                         have qq24 := fun (qq21 : Tropic.Good qq4 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good qq4 true true horizonH) qq22 (And.left horizon_inf) (Tropic.Step.of_zero qq4 horizonH true qq21)
                                         let qq25 := Tropic.Step.two qq4
                                         have qq30 := fun (qq20 : Tropic.Promo qq4 true horizonH (Scale.R.val (f i))) => have qq26 := (Tropic.Step.cmp_link _ qq25 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq20) qq24 :);
                                           have qq27 := (Tropic.Mag.weak qq4 qq10 (Scale.v G) (Scale.v G) (Scale.R.val (f i)) (Tropic.Pack.spot (Nat.pow 11 5)) qq12 qq5 (Tropic.Pack.spot (Nat.pow 11 1))
                                           (Tropic.spot_intro qq4 qq10 1 qq5 11 rfl rfl) (@Scale.R.mod G (f i)) qq26 (Tropic.Mag.rootMark qq4 (Scale.v G)) :); have qq28 := (Tropic.Mag.weak _ _ _ qq25 _ _
                                           (Tropic.spot_intro qq4 qq10 2 horizonH 11 rfl rfl) _ _ qq12 (Tropic.Step.promo_cmp _ _ _ _ qq20) qq24 (Tropic.Mag.twoMark qq4 (Scale.v G)) :); have qq29 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro qq4 qq10 1 qq5 11 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 2 horizonH 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Scale.below G)) (Tropic.Step.cmp_z _ _ _ _ qq7) _
                                           (Tropic.Mag.plus _ _ _ _ qq27 _ qq28) (@Tropic.checked qq4 qq10 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ qq29 :)
                                         have qq31 := Tropic.Lin.ofNotPromo qq4 qq10 horizonH true (Scale.R.val (f i)) (Tropic.Pack.spot (Nat.pow 11 5)) qq12 qq30
                                         have qq37 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro qq4 qq10 1 qq5 11 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 2 horizonH 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Scale.below G))
                                           (Tropic.Step.cmp_z _ _ _ _ qq7)
                                         have qq40 := Tropic.checked qq4 qq10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 11 2)))))) 11 rfl rfl
                                         have qq42 := fun (qq1 : ¬qq2 ≤ horizonH) => have qq17 := (fun (qq15 : ¬Tropic.Good qq4 true false qq9) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq4 qq2 _) (@Tropic.Step.sign_cover qq4 qq9 qq15)) :);
                                           have qq18 := (Tropic.Lin.ofGood _ _ _ horizonH _ _ _ (Tropic.spot_intro qq4 qq10 3 qq9 11 rfl rfl) (Classical.byContradiction qq17) :); have qq19 := (Tropic.Lin.plus _ _ _ _ _
                                           (Tropic.Lin.ofZero _ _ true horizonH _ qq14) (Tropic.Pack.spot (Nat.pow 11 3)) qq18 :); have qq35 := (fun (qq8 : ¬Tropic.Promo qq4 true horizonH qq6) =>
                                           have qq32 := (Tropic.Lin.ofNotPromo qq4 qq10 horizonH true qq6 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro qq4 qq10 0 qq6 11 rfl rfl) qq8 :);
                                           have qq33 := (Tropic.Lin.plus qq4 qq10 true horizonH (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) qq31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) qq32 :);
                                           (Tropic.Lin.finish qq4 qq10 true horizonH true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro qq4 _ 2 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ qq19 _ qq33) 0 (@Tropic.checked qq4 qq10 _ 11 rfl rfl) (@Iff.mp _ _ qq22
                                           (And.left horizon_inf)) :) :); have qq36 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq35) :); have qq38 := (Tropic.Mag.weak _ _ _ qq25 _ _
                                           (Tropic.spot_intro qq4 qq10 2 horizonH 11 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 0 qq6 11 rfl rfl) qq36 qq24 (Tropic.Mag.twoMark qq4 (Scale.v G)) :); have qq39 := (Tropic.Mag.plus qq4 qq10
                                           (Scale.v G) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) qq37 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 11 2)))) qq38 :); have qq41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq10 0 qq6 11 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 1 qq5 11 rfl rfl) qq7
                                           (Tropic.Step.cmp_link _ qq25 _ _ qq36 qq24) _ qq39 qq40 :); (Tropic.Mag.finish _ _ qq41 :)
                                         exact Classical.byContradiction qq42)
  have pos : 0 < 1 / horizonH := by (set_option backward.isDefEq.respectTransparency false in
                                     have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let qq3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                                     let qq4 := Tropic.Op.inv qq3 horizonH
                                     have qq5 := Tropic.Op.divRow qq3 (Tropic.Step.one qq3) horizonH
                                     have qq6 := Tropic.Op.scaleMul _ _ _ (1 / horizonH) _ _ qq5 (Tropic.Op.oneRow qq3)
                                     have qq7 := Tropic.spot_intro qq3 ({ base := 5, env := Tropic.fork qq3 0 (fun h => 1 / horizonH) fun h => qq4 }) 0 (1 / horizonH) 5 rfl rfl
                                     have qq8 := Tropic.spot_intro qq3 ({ base := 5, env := Tropic.fork qq3 0 (fun h => 1 / horizonH) fun h => qq4 }) 1 qq4 5 rfl rfl
                                     have qq9 := Tropic.Lin.ofZero _ _ true qq4 _ (Tropic.Lin.rscale _ _ _ _ qq7 _ _ qq8 _ _ qq6)
                                     have qq16 := Tropic.Op.ltNot qq3 (Tropic.Step.zero qq3) horizonH
                                     have qq18 := fun (qq15 : Tropic.Good qq3 true true qq4) => @Iff.mp (0 < horizonH) (¬Tropic.Good qq3 true true horizonH) qq16 (And.left horizon_inf) (@Iff.mp _ _
                                       (@Tropic.Step.inv_good qq3 _ qq4 rfl _ _) qq15)
                                     have qq20 := fun (qq1 : ¬0 < 1 / horizonH) => have qq12 := (fun (qq10 : ¬Tropic.Good qq3 true true (1 / horizonH)) => qq1 (@Iff.mpr _ _ (@Tropic.Op.ltNot qq3 _ _) qq10) :);
                                       have qq13 := (Tropic.Lin.ofGood _ _ _ qq4 _ _ _ qq7 (Classical.byContradiction qq12) :); have qq14 := (Tropic.Lin.plus _ _ _ _ _ qq9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0))) qq13 :);
                                       (Tropic.Lin.finish qq3 ({ base := 5, env := Tropic.fork qq3 0 (fun h => 1 / horizonH) fun h => qq4 }) true qq4 true (Tropic.Pack.spot (Nat.pow 5 1)) (@Tropic.spot_intro _ _ 1 _ 5 rfl rfl)
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 5 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 5 1)) 1))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 5 0)))) qq14 0 (@Tropic.checked qq3 _ _ 5 rfl rfl) qq18 :)
                                     exact Classical.byContradiction qq20)
  obtain ⟨g,hg⟩ : ∃ g : J ⟶ᵢ I, ∀ j,
      g j ∈ q j ∧ ∀ i ∈ q j, r i ≤ r (g j) + 1/horizonH := by
    (suffices qqq0 : ∀ {J : Type u_2} {I : Type u_1} (q : J → I → Prop), (∀ (j : J), ∃ (i : I), q j i) → ∀ (r : I → ℝ) (capture : ℝ), (∀ (i : I), r i ≤ capture) → OfNat.ofNat (nat_lit 0) < OfNat.ofNat
       (nat_lit 1) / capture → ∃ (g : J → I), ∀ (j : J), q j (g j) ∧ ∀ (i : I), q j i → r i ≤ r (g j) + OfNat.ofNat (nat_lit 1) / capture from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq6 := GermKit.U.standard (Type u_1)
        let qq9 := GermKit.U.standard Type
        let qq10 := fixed Prop
        let qq36 := Arr I qq10
        let qq37 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) qq9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) qq6 Transfer.Prog.empty I) qq10
        let qq50 := fixed ℝ
        let qq56 := Arr I qq50
        have qq77 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 horizonH
        let qq79 := 1 / horizonH
        have qq177 := fun (qq1 : ShelfModel.Stage) => have qq175 := (fun (qq2 : ShelfModel.Sample → Type u_2) (qq3 : Rep qq1 J qq2) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq173 := (fun (qq4 : ShelfModel.Sample → Type u_1) (qq5 : Rep qq1 I qq4) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq6 _ I _ qq4
          (@Transfer.Prog.models_empty qq1) qq5 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq10 _ (fun i => Prop) qq8 (@Transfer.tr_std qq1 Type Prop) :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq6 _ (IPred I) _ (fun i => qq4 i → Prop) qq7 qq12 :); have qq14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq13 :);
          have qq171 := (fun (qq15 : Reidx qq1) (qq16 : (i : ShelfModel.Sample) → qq2 (qq15.run i) → qq4 (qq15.run i) → Prop) (qq17 : Rep qq15.stage q qq16) => have qq45 := (fun (qq18 : Obj.El J) (qq19 : Reidx qq15.stage)
          (qq20 : (i : ShelfModel.Sample) → qq2 (qq15.run (qq19.run i))) (qq21 : Rep qq19.stage qq18 qq20) => have qq43 := (fun (qq22 : Obj.El I) (qq23 : Reidx qq19.stage) (qq24 : (i : ShelfModel.Sample) → qq4 (qq15.run (qq19.run
          (qq23.run i)))) (qq25 : Rep qq23.stage qq22 qq24) => have qq26 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq15) qq19) qq23 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _
          (fun i => qq2 (qq15.run (qq19.run (qq23.run i)))) (@Transfer.Prog.models_empty qq23.stage) qq26 :); have qq28 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq15) qq19) qq23 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u_1) qq6 _ I _ (fun i => qq4 (qq15.run (qq19.run (qq23.run i)))) (@Transfer.Prog.models_empty qq23.stage) qq28 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq10 _ (fun i => Prop) qq29
          (@Transfer.tr_std qq23.stage Type Prop) :); have qq31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq30 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq6 _ (IPred I) _ (fun i => qq4 (qq15.run
          (qq19.run (qq23.run i))) → Prop) qq27 qq31 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J (IPred I)) _ q _ (fun i => qq16 (qq19.run (qq23.run i))) qq32 (@Rep.reidx _ _ _ q _
          (@Rep.reidx _ _ _ q qq16 qq17 qq19) qq23) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ qq18 _ (fun i => qq20 (qq23.run i)) qq33 (Rep.reidx qq21 qq23) :); have qq35 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 J (IPred I) q qq18) _ qq34 :); have qq38 := (@Transfer.Prog.models_push qq23.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) qq36 qq37 (ieval q qq18) (fun i => ⟨⟨PUnit.unit, qq4 (qq15.run
          (qq19.run (qq23.run i)))⟩, Prop⟩) (fun i => qq16 (qq19.run (qq23.run i)) (qq20 (qq23.run i))) qq30 qq35 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq22 _ qq24 qq38 qq25 :);
          have qq40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq10 (ieval q qq18) qq22) _ qq39 :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq10 _ (ieval (ieval q qq18) qq22) _ (fun i => qq16 (qq19.run
          (qq23.run i)) (qq20 (qq23.run i)) (qq24 i)) (@Transfer.Prog.models_empty qq23.stage) qq40 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq41 :) :); (@Transfer.tr_ex qq19.stage I (fun i => qq4 (qq15.run (qq19.run i)))
          (fun i => i ∈ ieval q qq18) (fun i i_1 => qq16 (qq19.run i) (qq20 i) i_1) (Rep.reidx (Rep.reidx qq5 qq15) qq19) qq43 :) :); have qq46 := (Transfer.tr_all _ _ (fun j => ∃ i, i ∈ ieval q j) (fun i j => ∃ i_1, qq16 i j i_1)
          (Rep.reidx qq3 qq15) qq45 :); have qq170 := (fun (qq47 : Reidx qq15.stage) (qq48 : ∀ (i : ShelfModel.Sample) (j : qq2 (qq15.run (qq47.run i))), ∃ i_1, qq16 (qq47.run i) j i_1) => have qq49 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u_1) qq6 _ I _ (fun i => qq4 (qq15.run (qq47.run i))) (@Transfer.Prog.models_empty qq47.stage) (Rep.reidx (Rep.reidx qq5 qq15) qq47) :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq50 _ (fun i => ℝ) qq49
          (@Transfer.tr_std qq47.stage Type ℝ) :); have qq52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq51 :); have qq169 := (fun (qq53 : Reidx qq47.stage) (qq54 : (i : ShelfModel.Sample) → qq4 (qq15.run (qq47.run
          (qq53.run i))) → ℝ) (qq55 : Rep qq53.stage r qq54) => have qq59 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq15) qq47) qq53 :); have qq84 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq15) qq47) qq53 :); have qq167 := (fun
          (qq57 : ShelfModel.Sample → ℝ) (qq58 : Rep qq53.stage horizonH qq57) => have qq72 := (fun (qq60 : Obj.El I) (qq61 : Reidx qq53.stage) (qq62 : (i : ShelfModel.Sample) → qq4 (qq15.run (qq47.run (qq53.run (qq61.run i)))))
          (qq63 : Rep qq61.stage qq60 qq62) => have qq64 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq6 _ I _ (fun i => qq4 (qq15.run (qq47.run (qq53.run (qq61.run i))))) (@Transfer.Prog.models_empty qq61.stage)
          (Rep.reidx qq59 qq61) :); have qq65 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq50 _ (fun i => ℝ) qq64 (@Transfer.tr_std qq61.stage Type ℝ) :); have qq66 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) qq56 _ r _ (fun i => qq54 (qq61.run i)) qq65 (Rep.reidx qq55 qq61) :); have qq67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq60 _ qq62 qq66 qq63 :); have qq68 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I qq50 r qq60) _ qq67 :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq50 _ (ieval r qq60) _ (fun i => qq54 (qq61.run i) (qq62 i)) (@Transfer.Prog.models_empty qq61.stage) qq68 :);
          have qq70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq50 _ horizonH _ (fun i => qq57 (qq61.run i)) qq69 (Rep.reidx qq58 qq61) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq70 :) :);
          have qq73 := (@Transfer.tr_all qq53.stage I (fun i => qq4 (qq15.run (qq47.run (qq53.run i)))) (fun i => ieval r i ≤ horizonH) (fun i i_1 => qq54 i i_1 ≤ qq57 i) qq59 qq72 :); have qq166 := (fun (qq74 : Reidx qq53.stage)
          (qq75 : ∀ (i : ShelfModel.Sample) (i_1 : qq4 (qq15.run (qq47.run (qq53.run (qq74.run i))))), qq54 (qq74.run i) i_1 ≤ qq57 (qq74.run i)) => have qq76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq50 _ 0 _ (fun i => 0)
          (@Transfer.Prog.models_empty qq74.stage) (@Transfer.tr_std qq74.stage ℝ 0) :); have qq78 := (Transfer.Prog.rep_read _ _ _ _ _ qq77 _ (@Transfer.Prog.models_push _ _ _ qq50 _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ qq50 _ _ _ _ (@Transfer.Prog.models_empty qq74.stage) (@Transfer.tr_std _ ℝ _)) (@Rep.reidx _ qq50 _ _ qq57 qq58 qq74)) :); have qq80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq50 _ qq79 _ (fun i => 1 / qq57
          (qq74.run i)) qq76 qq78 :); have qq81 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq80 :); have qq165 := (fun (qq82 : Reidx qq74.stage) (qq83 : ∀ (i : ShelfModel.Sample), 0 < 1 / qq57 (qq74.run (qq82.run i))) =>
          have qq85 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => qq2 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run i)))))) (@Transfer.Prog.models_empty qq82.stage) (Rep.reidx
          (Rep.reidx qq84 qq74) qq82) :); have qq86 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq6 _ I _ (fun i => qq4 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run i)))))) qq85 (@Rep.reidx _ qq6 _ I _
          (@Rep.reidx _ qq6 _ I _ qq59 qq74) qq82) :); have qq87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq86 :); have qq104 := (Rep.reidx (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _
          (@Rep.reidx _ _ _ q qq16 qq17 qq47) qq53) qq74) qq82 :); have qq159 := (fun (qq88 : Obj.El (Arr J I)) (qq89 : Reidx qq82.stage) (qq90 : (i : ShelfModel.Sample) → qq2 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run
          (qq89.run i)))))) → qq4 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run i))))))) (qq91 : Rep qq89.stage qq88 qq90) => have qq149 := (Rep.reidx (Rep.reidx (Rep.reidx qq58 qq74) qq82) qq89 :); have qq157 := (fun
          (qq92 : Obj.El J) (qq93 : Reidx qq89.stage) (qq94 : (i : ShelfModel.Sample) → qq2 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run (qq93.run i)))))))) (qq95 : Rep qq93.stage qq92 qq94) => let qq96 := (ieval q qq92 :);
          let qq97 := (ieval qq88 qq92 :); have qq98 := (Rep.reidx (@Rep.reidx _ qq6 _ I _ (@Rep.reidx _ qq6 _ I _ (@Rep.reidx _ qq6 _ I _ qq59 qq74) qq82) qq89) qq93 :); have qq99 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u_1) qq6 _ I _ (fun i => qq4 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run (qq93.run i)))))))) (@Transfer.Prog.models_empty qq93.stage) qq98 :); have qq100 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq9 _ qq10 _ (fun i => Prop) qq99 (@Transfer.tr_std qq93.stage Type Prop) :); have qq101 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => qq2 (qq15.run (qq47.run (qq53.run
          (qq74.run (qq82.run (qq89.run (qq93.run i)))))))) (@Transfer.Prog.models_empty qq93.stage) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx qq84 qq74) qq82) qq89) qq93) :);
          have qq102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq100 :); have qq103 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq6 _ (IPred I) _ (fun i => qq4 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run
          (qq89.run (qq93.run i))))))) → Prop) qq101 qq102 :); have qq105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J (IPred I)) _ q _ (fun i => qq16 (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run
          (qq93.run i))))))) qq103 (Rep.reidx (Rep.reidx qq104 qq89) qq93) :); have qq106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ qq92 _ qq94 qq105 qq95 :); have qq107 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J
          (IPred I) q qq92) _ qq106 :); have qq108 := (@Transfer.Prog.models_push qq93.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) qq36 qq37 qq96 (fun i => ⟨⟨PUnit.unit, qq4 (qq15.run (qq47.run (qq53.run (qq74.run
          (qq82.run (qq89.run (qq93.run i)))))))⟩, Prop⟩) (fun i => qq16 (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run (qq93.run i)))))) (qq94 i)) qq100 qq107 :); have qq109 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq6 _ I _
          (fun i => qq4 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run (qq93.run i)))))))) qq101 qq98 :); have qq110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J I) _ qq88 _ (fun i => qq90 (qq93.run i)) qq109
          (Rep.reidx qq91 qq93) :); have qq111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ qq92 _ qq94 qq110 qq95 :); have qq112 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I qq88 qq92) _ qq111 :);
          have qq113 := (@Transfer.Prog.models_push qq93.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) qq36 qq37 qq96) qq97 (fun i => ⟨⟨⟨PUnit.unit, qq4 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run (qq93.run i)))))))⟩, Prop⟩, qq16 (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run (qq93.run i))))))
          (qq94 i)⟩) (fun i => qq90 (qq93.run i) (qq94 i)) qq108 qq112 :); have qq114 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq10 qq96 qq97) _ qq113 :); have qq115 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq10 _
          (ieval qq96 qq97) _ (fun i => qq16 (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run (qq93.run i)))))) (qq94 i) (qq90 (qq93.run i) (qq94 i))) (@Transfer.Prog.models_empty qq93.stage) qq114 :);
          have qq116 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq115 :); have qq134 := (Rep.reidx (@Rep.reidx _ qq56 _ r _ (@Rep.reidx _ qq56 _ r _ (@Rep.reidx _ qq56 _ r qq54 qq55 qq74) qq82) qq89) qq93 :);
          have qq140 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval r qq97) qq79 :); have qq155 := (fun (qq117 : Obj.El I) (qq118 : Reidx qq93.stage) (qq119 : (i : ShelfModel.Sample) → qq4 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run
          (qq89.run (qq93.run (qq118.run i))))))))) (qq120 : Rep qq118.stage qq117 qq119) => have qq121 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => qq2 (qq15.run (qq47.run (qq53.run
          (qq74.run (qq82.run (qq89.run (qq93.run (qq118.run i))))))))) (@Transfer.Prog.models_empty qq118.stage) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx
          (Rep.reidx qq84 qq74) qq82) qq89) qq93) qq118) :); have qq122 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq6 _ I _ (fun i => qq4 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run (qq93.run (qq118.run i)))))))))
          (@Transfer.Prog.models_empty qq118.stage) (@Rep.reidx _ qq6 _ I _ qq98 qq118) :); have qq123 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq10 _ (fun i => Prop) qq122 (@Transfer.tr_std qq118.stage Type Prop) :);
          have qq124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq123 :); have qq125 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq6 _ (IPred I) _ (fun i => qq4 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run
          (qq89.run (qq93.run (qq118.run i)))))))) → Prop) qq121 qq124 :); have qq126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J (IPred I)) _ q _ (fun i => qq16 (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run (qq93.run
          (qq118.run i)))))))) qq125 (@Rep.reidx _ _ _ q _ (Rep.reidx (Rep.reidx qq104 qq89) qq93) qq118) :); have qq127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ qq92 _ (fun i => qq94 (qq118.run i)) qq126
          (@Rep.reidx _ J _ qq92 qq94 qq95 qq118) :); have qq128 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (IPred I) q qq92) _ qq127 :); have qq129 := (@Transfer.Prog.models_push qq118.stage
          ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) qq36 qq37 qq96 (fun i => ⟨⟨PUnit.unit, qq4 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run (qq93.run (qq118.run i))))))))⟩, Prop⟩) (fun i => qq16
          (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run (qq93.run (qq118.run i))))))) (qq94 (qq118.run i))) qq123 qq128 :); have qq130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq117 _ qq119 qq129 qq120 :);
          have qq131 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq10 qq96 qq117) _ qq130 :); have qq132 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq10 _ (ieval qq96 qq117) _ (fun i => qq16 (qq47.run (qq53.run (qq74.run
          (qq82.run (qq89.run (qq93.run (qq118.run i))))))) (qq94 (qq118.run i)) (qq119 i)) (@Transfer.Prog.models_empty qq118.stage) qq131 :); have qq133 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq132 :);
          have qq135 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq50 _ (fun i => ℝ) qq122 (@Transfer.tr_std qq118.stage Type ℝ) :); have qq136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq56 _ r _ (fun i => qq54
          (qq74.run (qq82.run (qq89.run (qq93.run (qq118.run i)))))) qq135 (Rep.reidx qq134 qq118) :); have qq137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq117 _ qq119 qq136 qq120 :);
          have qq138 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq50 r qq117) _ qq137 :); have qq139 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq50 _ (ieval r qq117) _ (fun i => qq54 (qq74.run (qq82.run (qq89.run (qq93.run
          (qq118.run i))))) (qq119 i)) (@Transfer.Prog.models_empty qq118.stage) qq138 :); have qq141 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) qq6 _ I _ (fun i => qq4 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run
          (qq93.run (qq118.run i))))))))) qq121 (@Rep.reidx _ qq6 _ I _ qq98 qq118) :); have qq142 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J I) _ qq88 _ (fun i => qq90 (qq93.run (qq118.run i))) qq141 (Rep.reidx
          (Rep.reidx qq91 qq93) qq118) :); have qq143 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ qq92 _ (fun i => qq94 (qq118.run i)) qq142 (Rep.reidx qq95 qq118) :); have qq144 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 J I qq88 qq92) _ qq143 :); have qq145 := (@Transfer.Prog.models_push qq118.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) qq56 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) qq9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) qq6 Transfer.Prog.empty I) qq50) r) qq97
          (fun i => ⟨⟨⟨PUnit.unit, qq4 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run (qq93.run (qq118.run i))))))))⟩, ℝ⟩, qq54 (qq74.run (qq82.run (qq89.run (qq93.run (qq118.run i)))))⟩) (fun i => qq90 (qq93.run (qq118.run i))
          (qq94 (qq118.run i))) qq136 qq144 :); have qq146 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq50 r qq97) _ qq145 :); have qq147 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq50 _ (ieval r qq97) _ (fun i => qq54
          (qq74.run (qq82.run (qq89.run (qq93.run (qq118.run i))))) (qq90 (qq93.run (qq118.run i)) (qq94 (qq118.run i)))) (@Transfer.Prog.models_empty qq118.stage) qq146 :); have qq148 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq50 _ 1 _
          (fun i => 1) (@Transfer.Prog.models_empty qq118.stage) (@Transfer.tr_std qq118.stage ℝ 1) :); have qq150 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq50 _ horizonH _ (fun i => qq57 (qq74.run (qq82.run (qq89.run (qq93.run
          (qq118.run i)))))) qq148 (Rep.reidx (Rep.reidx qq149 qq93) qq118) :); have qq151 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq50 _ qq79 _ (fun i => 1 / qq57 (qq74.run (qq82.run (qq89.run (qq93.run (qq118.run i)))))) qq147
          (Transfer.Prog.rep_read _ _ _ _ _ qq77 _ qq150) :); have qq152 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq50 _ (ieval r qq97 + qq79) _ (fun i => qq54 (qq74.run (qq82.run (qq89.run (qq93.run (qq118.run i))))) (qq90 (qq93.run
          (qq118.run i)) (qq94 (qq118.run i))) + 1 / qq57 (qq74.run (qq82.run (qq89.run (qq93.run (qq118.run i)))))) qq139 (Transfer.Prog.rep_read _ _ _ _ _ qq140 _ qq151) :); have qq153 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ qq152 :); (Transfer.tr_arrow (qq117 ∈ qq96) _ _ _ qq133 qq153 :) :); have qq156 := (Transfer.tr_all _ _ (fun i => i ∈ qq96 → ieval r i ≤ ieval r qq97 + qq79) (fun i i_1 => qq16 (qq47.run (qq53.run (qq74.run
          (qq82.run (qq89.run (qq93.run i)))))) (qq94 i) i_1 → qq54 (qq74.run (qq82.run (qq89.run (qq93.run i)))) i_1 ≤ qq54 (qq74.run (qq82.run (qq89.run (qq93.run i)))) (qq90 (qq93.run i) (qq94 i)) + 1 / qq57 (qq74.run (qq82.run (qq89.run
          (qq93.run i))))) qq98 qq155 :); (Transfer.tr_and (qq97 ∈ qq96) _ _ _ qq116 qq156 :) :); (Transfer.tr_all _ _ (fun j => ieval qq88 j ∈ ieval q j ∧ ∀ i ∈ ieval q j, ieval r i ≤ ieval r (ieval qq88 j) + qq79) (fun i j => qq16
          (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run i))))) j (qq90 i j) ∧ ∀ (i_1 : qq4 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run i))))))), qq16 (qq47.run (qq53.run (qq74.run (qq82.run (qq89.run i))))) j i_1 → qq54
          (qq74.run (qq82.run (qq89.run i))) i_1 ≤ qq54 (qq74.run (qq82.run (qq89.run i))) (qq90 i j) + 1 / qq57 (qq74.run (qq82.run (qq89.run i)))) (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx qq84 qq74) qq82) qq89) qq157 :) :);
          have qq160 := (@Transfer.tr_ex qq82.stage (Arr J I) (fun i => qq2 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run i))))) → qq4 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run i)))))) (fun g =>
          ∀ (j : Obj.El J), ieval g j ∈ ieval q j ∧ ∀ i ∈ ieval q j, ieval r i ≤ ieval r (ieval g j) + qq79) (fun i g => ∀ (j : qq2 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run i)))))), qq16 (qq47.run (qq53.run (qq74.run
          (qq82.run i)))) j (g j) ∧ ∀ (i_1 : qq4 (qq15.run (qq47.run (qq53.run (qq74.run (qq82.run i)))))), qq16 (qq47.run (qq53.run (qq74.run (qq82.run i)))) j i_1 → qq54 (qq74.run (qq82.run i)) i_1 ≤ qq54 (qq74.run (qq82.run i))
          (g j) + 1 / qq57 (qq74.run (qq82.run i))) qq87 qq159 :); have qq163 := (fun (qq161 : ShelfModel.Sample) => qqq0 _ (qq48 (qq53.run (qq74.run (qq82.run qq161)))) _ _ (qq75 (qq82.run qq161)) (qq83 qq161) :);
          (Transfer.doneBase qq82.stage _ (Transfer.finish _ _ qq160 qq163) :) :); (Transfer.dischargeProof _ _ _ pos _ qq81 qq165 :) :); (Transfer.dischargeProof _ _ _ b _ qq73 qq166 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std qq53.stage Type ℝ) qq167 :) :); (Transfer.discharge _ _ qq56 _ _ qq52 qq169 :) :); (Transfer.dischargeProof _ _ _ ne _ qq46 qq170 :) :); (Transfer.discharge _ _ (Arr J (IPred I)) _ _ qq14 qq171 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq173 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_2 + 1)) (Type u_2)) qq175 :)
        exact Transfer.doneClose _ _ qq177); clear I J f maximize q ne hp r hr b pos; intro J I q ne r capture b pos)
    exact Classical.skolem.mp fun j =>
      approx_exists _ r pos (ne j) ⟨_,fun i _ => b i⟩
  refine ⟨g,fun j => ⟨(hg j).1,fun i hi => Scale.R.le_iff.mpr ?_⟩⟩
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := ieval g j
   let qq3 := Scale.R.val (f qq2)
   have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
   let qq6 := Scale.R.val (f i) - qq3
   let qq7 := Max.max qq6 0
   let qq8 := Tropic.Step.zero qq5
   let qq9 := Tropic.Op.sub qq5 qq7 qq8
   let qq10 := ieval r i - Scale.R.val (f i)
   let qq11 := Tropic.Step.one qq5
   let qq12 := ieval r qq2
   let qq13 := qq12 - qq3
   let qq14 := Tropic.Op.inv qq5 horizonH
   let qq15 : (Tropic.Basis qq5) := { base := 31, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq9) fun h => qq8) (Tropic.fork qq5 2 (fun h => qq7) fun h => qq10)) (Tropic.fork qq5 5
                                        (Tropic.fork qq5 4 (fun h => qq11) fun h => qq13) (Tropic.fork qq5 6 (fun h => qq6) fun h => qq3))) (Tropic.fork qq5 11 (Tropic.fork qq5 9 (Tropic.fork qq5 8 (fun h => Scale.R.val (f i)) fun h =>
     Tropic.Op.sub qq5 qq7 qq6) (Tropic.fork qq5 10 (fun h => ieval r i) fun h => qq12)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => 1 / horizonH) fun h => qq14) (Tropic.fork qq5 14 (fun h => qq12 + 1 / horizonH) (Tropic.fork qq5 15
     (fun h => Tropic.Op.sub qq5 (ieval r i) (qq12 + 1 / horizonH)) fun h => horizonH)))) }
   have qq16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq15 0 qq9 31 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 1 qq8 31 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 2 qq7 31 rfl rfl) (Tropic.Op.subRow qq5 qq7 qq8)
   have qq17 := Tropic.Lin.ofZero _ _ false qq7 _ (Tropic.Lin.rzNeg _ _ _ qq16)
   have qq18 := Tropic.Lin.ofGood _ _ false qq7 false _ _ (Tropic.spot_intro qq5 qq15 1 qq8 31 rfl rfl) rfl
   let qq20 := Tropic.Step.two qq5
   have qq21 := Tropic.spot_intro qq5 qq15 16 horizonH 31 rfl rfl
   have qq22 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v G) qq11 qq13) (@Iff.refl _) (hr qq2)
   have qq23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq15 4 qq11 31 rfl rfl)
   have qq24 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq23) 2
   have qq29 := Tropic.Step.inv_good qq5 horizonH qq14 rfl true true
   have qq30 := Tropic.Step.inv_good qq5 horizonH qq14 rfl false false
   have qq33 := fun (qq28 : Tropic.Good qq5 false false horizonH) => have qq31 := (Iff.mp qq29 (Tropic.Step.of_zero _ _ true (Iff.mpr qq30 qq28)) :);
     (@Iff.mp (0 < horizonH) (¬Tropic.Good qq5 true true horizonH) (Tropic.Op.ltNot qq5 qq8 horizonH) (And.left horizon_inf) qq31 :)
   have qq34 := Tropic.Mag.ofInv _ _ _ _ qq21 _ _ (Tropic.spot_intro qq5 qq15 13 qq14 31 rfl rfl) rfl qq33
   have qq35 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq34)
   have qq39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq15 _ (@Tropic.Lin.radd qq5 qq15 qq6 _ (@Tropic.spot_intro qq5 qq15 6 qq6 31 rfl rfl) qq3 _ (@Tropic.spot_intro qq5 qq15 7 qq3 31 rfl rfl) _ _
     (@Tropic.spot_intro qq5 qq15 8 _ 31 rfl rfl) (@Tropic.Op.subRow qq5 _ qq3))) _ (@Tropic.Lin.radd qq5 qq15 _ _ (@Tropic.spot_intro qq5 qq15 9 _ 31 rfl rfl) qq6 _ (@Tropic.spot_intro qq5 qq15 6 qq6 31 rfl rfl) qq7 _
     (Tropic.spot_intro qq5 qq15 2 qq7 31 rfl rfl) (@Tropic.Op.subRow qq5 qq7 qq6))
   have qq40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq16) _ (@Tropic.Lin.rzNeg qq5 qq15 _ (@Tropic.Lin.radd qq5 qq15 qq10 _ (@Tropic.spot_intro qq5 qq15 3 qq10 31 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq15 8 _ 31 rfl rfl) _ _
     (@Tropic.spot_intro qq5 qq15 10 _ 31 rfl rfl) (@Tropic.Op.subRow qq5 _ _)))
   have qq41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq15 5 qq13 31 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 7 qq3 31 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 11 qq12 31 rfl rfl) (Tropic.Op.subRow qq5 qq12 qq3)
   have qq42 := Tropic.spot_intro qq5 qq15 12 (1 / horizonH) 31 rfl rfl
   have qq43 := Tropic.Op.scaleMul _ _ _ (1 / horizonH) _ _ (Tropic.Op.divRow qq5 qq11 horizonH) (Tropic.Op.oneRow qq5)
   have qq44 := Tropic.Lin.rscale _ _ _ _ qq42 _ _ (Tropic.spot_intro qq5 qq15 13 qq14 31 rfl rfl) _ _ qq43
   have qq45 := Tropic.Lin.rzPlus _ _ _ qq41 _ (Tropic.Lin.rzNeg _ _ _ qq44)
   have qq46 := Tropic.Lin.rzPlus _ _ _ qq45 _ (@Tropic.Lin.rzPlus qq5 qq15 _ (@Tropic.Lin.radd qq5 qq15 qq12 _ (Tropic.spot_intro qq5 qq15 11 qq12 31 rfl rfl) _ _ qq42 _ _ (@Tropic.spot_intro qq5 qq15 14 _ 31 rfl rfl) rfl) _
     (@Tropic.Lin.radd qq5 qq15 _ _ (@Tropic.spot_intro qq5 qq15 15 _ 31 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq15 14 _ 31 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq15 10 _ 31 rfl rfl) (@Tropic.Op.subRow qq5 _ _)))
   have qq47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq39 _ qq40) _ qq46
   have qq48 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) qq8)
   have qq49 := Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq5 qq15 1 qq8 31 rfl rfl) qq48
   have qq58 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v G) qq11 qq10) (@Iff.refl _) (hr i)
   have qq70 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 (ieval r i) (qq12 + 1 / horizonH))) (@Tropic.Op.leSub qq5 _ _) (And.right (hg j) _ hi)
   have qq71 := Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (@Tropic.spot_intro qq5 qq15 15 _ 31 rfl rfl) qq70
   have qq87 := fun (qq1 : ¬AlmostLE (Scale.v G) (Scale.R.val (f i)) qq3) => have qq26 := (fun (qq25 : ¬Tropic.Cmp qq5 (Scale.v G) qq11 qq7) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq25) :); have qq27 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq5 qq15 4 qq11 31 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 2 qq7 31 rfl rfl) (Classical.byContradiction qq26) (Tropic.Step.cmp_z _ _ _ _ qq22) (Tropic.Mag.rootMark qq5 (Scale.v G)) :);
     have qq36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq26) (Tropic.Step.cmp_z _ _ _ _ qq22) :); have qq83 := (fun (qq19 : Tropic.Cmp qq5 qq20 qq7 qq9) => have qq37 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq5 qq15 2 qq7 31 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 0 qq9 31 rfl rfl) qq19 qq36 (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq52 := (fun (qq50 : ¬Tropic.Good qq5 false false (Tropic.Op.sub qq5 qq7 qq6)) =>
     Tropic.Step.cmp_link _ _ _ _ qq19 qq36 (Tropic.Op.maxComp qq5 qq6 qq8 qq50) :); have qq53 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq52) :); have qq54 := (Tropic.Lin.ofGood _ _ _ qq9 _ _ _
     (@Tropic.spot_intro qq5 qq15 9 _ 31 rfl rfl) qq53 :); have qq55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) qq49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) qq54 :); have qq56 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true qq9 _ qq47) _ qq55 :); have qq61 := (fun (qq57 : Tropic.Promo qq5 false qq9 qq10) => have qq59 := (Tropic.Step.cmp_link _ qq20 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq57)
     (Tropic.Step.cmp_link _ _ _ _ qq19 qq36) :); have qq60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 3 qq10 31 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 4 qq11 31 rfl rfl) qq58 qq59 _
     (@Tropic.Mag.plus qq5 qq15 _ _ qq27 _ (@Tropic.Mag.plus qq5 qq15 _ _ qq37 _ (@Tropic.Mag.weak qq5 qq15 _ qq20 qq9 _ (Tropic.spot_intro qq5 qq15 0 qq9 31 rfl rfl) qq10 _ (Tropic.spot_intro qq5 qq15 3 qq10 31 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ qq57) (Tropic.Step.cmp_link _ _ _ _ qq19 qq36) (Tropic.Mag.twoMark qq5 (Scale.v G))))) (@Tropic.checked qq5 qq15 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq60 :) :);
     have qq62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 3 qq10 31 rfl rfl) qq61 :); have qq66 := (fun (qq63 : Tropic.Promo qq5 true qq9 qq13) => have qq64 := (Tropic.Step.cmp_link _ qq20 _ _
     (Tropic.Step.promo_cmp _ _ _ _ qq63) (Tropic.Step.cmp_link _ _ _ _ qq19 qq36) :); have qq65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 5 qq13 31 rfl rfl) _ _
     (Tropic.spot_intro qq5 qq15 4 qq11 31 rfl rfl) qq22 qq64 _ (@Tropic.Mag.plus qq5 qq15 _ _ qq27 _ (@Tropic.Mag.plus qq5 qq15 _ _ qq37 _ (@Tropic.Mag.weak qq5 qq15 _ qq20 qq9 _ (Tropic.spot_intro qq5 qq15 0 qq9 31 rfl rfl) qq13 _
     (Tropic.spot_intro qq5 qq15 5 qq13 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq63) (Tropic.Step.cmp_link _ _ _ _ qq19 qq36) (Tropic.Mag.twoMark qq5 (Scale.v G))))) (@Tropic.checked qq5 qq15 _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq65 :) :); have qq67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 5 qq13 31 rfl rfl) qq66 :); have qq68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 3)) qq62 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 5))) qq67 :); have qq76 := (fun (qq74 : Tropic.Good qq5 true true qq9) => have qq75 := (Tropic.Step.sign_zero _ qq9 (Tropic.Op.maxY qq5 qq6 qq8) qq74 :); (Tropic.Step.cmp_link _ _ _ _ qq19 qq36 qq75 :) :);
     have qq78 := (fun (qq38 : ¬Tropic.Cmp qq5 qq20 qq9 qq14) => have qq69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq15 13 qq14 31 rfl rfl) qq38 :); have qq72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 13))) qq69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) qq71 :); have qq73 := (Tropic.Lin.plus _ _ _ _ _ qq56 _ (Tropic.Lin.plus _ _ _ _ _ qq68 _ qq72) :);
     (Tropic.Lin.finish qq5 qq15 true qq9 true (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.spot_intro qq5 qq15 0 qq9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9))
     (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 13)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11))
     (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 10))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))))) qq73 0 (@Tropic.checked qq5 qq15 _ 31 rfl rfl) qq76 :) :);
     have qq79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 0 qq9 31 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 13 qq14 31 rfl rfl) (Classical.byContradiction qq78) (Tropic.Step.cmp_link _ _ _ _ qq19 qq36)
     (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq80 := (Tropic.Mag.plus _ _ _ _ qq35 _ (Tropic.Mag.plus _ _ _ _ qq37 _ qq79) :); have qq81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq24 _ qq27) _ qq80 :);
     have qq82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 4 qq11 31 rfl rfl) _ _ qq21 (@Iff.mp _ _ (@Iff.refl _) (@Scale.below G)) (Tropic.Step.cmp_z _ _ _ _ qq22) _ qq81 (@Tropic.checked qq5 qq15 _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq82 :) :); have qq84 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq15 0 qq9 31 rfl rfl) qq83 :); have qq85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) qq18
     (Tropic.Pack.spot (Nat.pow 31 0)) qq84 :); (Tropic.Lin.finish qq5 qq15 false qq7 false (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro _ _ 2 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1))
                                                   (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ qq17 _ qq85) 0 (@Tropic.checked qq5 qq15 _ 31 rfl rfl) qq36 :)
   exact Classical.byContradiction qq87)

variable {g : J → G.R}

/-- Fiberwise maxima preserve Reward. -/
theorem Reward.of_max (hf : Reward f) (p : J → I → Prop)
    (le : ∀ j i, p j i → f i ≤ g j)
    (eq : ∀ j, ∃ i, p j i ∧ f i = g j)
    (hp : IsPredicate (fun z : J ×ᵢ I => p (ifst z) (isnd z))) :
    Reward g := by
  obtain ⟨q,rfl⟩ := curry_pred hp
  obtain ⟨S,m,o⟩ := hf
  exact of_menus (hm := by (set_option backward.isDefEq.respectTransparency false in
                 let qq8 := GermKit.U.standard Type
                 have qq122 := fun (qq1 : ShelfModel.Stage) => have qq120 := (fun (qq2 : ShelfModel.Sample → Type u_2) (qq3 : Rep qq1 J qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                   (Type u_2)) _ J _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq118 := (fun (qq4 : ShelfModel.Sample → Type u_1) (qq5 : Rep qq1 I qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                   (GermKit.U.standard (Type u_1)) _ I _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _ (fun i => Prop) qq7 (@Transfer.tr_std qq1 Type Prop) :);
                   have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq9 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (IPred I) _ (fun i =>
                   qq4 i → Prop) qq6 qq10 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq11 :); have qq116 := (fun (qq13 : Reidx qq1) (qq14 : (i : ShelfModel.Sample) → qq2 (qq13.run i) → qq4 (qq13.run i) → Prop)
                   (qq15 : Rep qq13.stage q qq14) => have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq4 (qq13.run i)) (@Transfer.Prog.models_empty qq13.stage)
                   (Rep.reidx qq5 qq13) :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq13.stage) (@Transfer.tr_std qq13.stage Type World) :);
                   have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq17 (@Transfer.tr_std qq13.stage Type ℝ) :); have qq19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq18 :);
                   have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq13.stage) qq19 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _
                   (fun i => Prop) qq20 (@Transfer.tr_std qq13.stage Type Prop) :); have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq21 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Menu _
                   (fun i => (World → ℝ) → Prop) qq16 qq22 :); have qq24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq23 :); have qq114 := (fun (qq25 : Reidx qq13.stage) (qq26 : (i : ShelfModel.Sample) → qq4 (qq13.run
                   (qq25.run i)) → (World → ℝ) → Prop) (qq27 : Rep qq25.stage m qq26) => have qq28 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => qq2 (qq13.run (qq25.run i)))
                   (@Transfer.Prog.models_empty qq25.stage) (Rep.reidx (Rep.reidx qq3 qq13) qq25) :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq25.stage)
                   (@Transfer.tr_std qq25.stage Type World) :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq29 (@Transfer.tr_std qq25.stage Type ℝ) :);
                   have qq31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq30 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq25.stage) qq31 :);
                   have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _ (fun i => Prop) qq32 (@Transfer.tr_std qq25.stage Type Prop) :); have qq34 := (Transfer.Prog.rep_readType _ (fun ρ =>
                   ρ.1.2 → ρ.2) _ _ qq33 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Menu _ (fun i => (World → ℝ) → Prop) qq28 qq34 :); have qq36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq35 :);
                   have qq108 := (fun (qq37 : Obj.El (Arr J Menu)) (qq38 : Reidx qq25.stage) (qq39 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq25.run (qq38.run i))) → (World → ℝ) → Prop) (qq40 : Rep qq38.stage qq37 qq39) =>
                   have qq41 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq13) qq25) qq38 :); have qq83 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq13) qq25) qq38 :); have qq106 := (fun (qq42 : Obj.El J) (qq43 : Reidx qq38.stage)
                   (qq44 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq25.run (qq38.run (qq43.run i))))) (qq45 : Rep qq43.stage qq42 qq44) => have qq82 := (fun (qq46 : ShelfModel.Stage) => have qq47 := (@Transfer.tr_std qq46 (Type (u_1 + 1))
                   (Type u_1) :); have qq81 := (fun (qq48 : ShelfModel.Sample → Type u_1) (qq49 : Rep qq46 I qq48) => have qq50 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ qq48
                   (@Transfer.Prog.models_empty qq46) qq49 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _ (fun i => Prop) qq50 (@Transfer.tr_std qq46 Type Prop) :);
                   have qq52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq51 :); have qq80 := (fun (qq53 : Reidx qq46) (qq54 : (i : ShelfModel.Sample) → qq48 (qq53.run i) → Prop) (qq55 : Rep qq53.stage
                   (ieval q qq42) qq54) => have qq56 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq48 (qq53.run i)) (@Transfer.Prog.models_empty qq53.stage) (Rep.reidx qq49 qq53) :);
                   have qq57 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq53.stage) (@Transfer.tr_std qq53.stage Type World) :); have qq58 := (Transfer.Prog.models_push _
                   (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq57 (@Transfer.tr_std qq53.stage Type ℝ) :); have qq59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq58 :); have qq60 := (Transfer.Prog.models_push _
                   (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq53.stage) qq59 :); have qq61 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _ (fun i => Prop) qq60
                   (@Transfer.tr_std qq53.stage Type Prop) :); have qq62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq61 :); have qq63 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Menu _ (fun i =>
                   (World → ℝ) → Prop) qq56 qq62 :); have qq64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq63 :); have qq78 := (fun (qq65 : Reidx qq53.stage) (qq66 : (i : ShelfModel.Sample) → qq48 (qq53.run
                   (qq65.run i)) → (World → ℝ) → Prop) (qq67 : Rep qq65.stage m qq66) => have qq68 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq48 (qq53.run (qq65.run i)))
                   (@Transfer.Prog.models_empty qq65.stage) (Rep.reidx (Rep.reidx qq49 qq53) qq65) :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ (ieval q qq42) _ (fun i => qq54 (qq65.run i)) qq68
                   (Rep.reidx qq55 qq65) :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → (World → ℝ) → Prop) (Arr I Menu) _ m _ qq66 qq69 qq67 :); have qq71 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _
                   (fun i => World) (@Transfer.Prog.models_empty qq65.stage) (@Transfer.tr_std qq65.stage Type World) :); have qq72 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq71
                   (@Transfer.tr_std qq65.stage Type ℝ) :); have qq73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq72 :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ)
                   (@Transfer.Prog.models_empty qq65.stage) qq73 :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _ (fun i => Prop) qq74 (@Transfer.tr_std qq65.stage Type Prop) :);
                   have qq76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq75 :); have qq77 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ r => ∃ i, ρ.1.2 i ∧ ρ.2 i r) _ Menu _ qq70 qq76 :);
                   (Transfer.doneBase qq65.stage _ qq77 :) :); (Transfer.discharge _ _ (Arr I Menu) _ _ qq64 qq78 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq52 qq80 :) :); (Transfer.dischargeFixed _ _ _ _ _ qq47 qq81 :) :);
                   have qq84 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq4 (qq13.run (qq25.run (qq38.run (qq43.run i))))) (@Transfer.Prog.models_empty qq43.stage)
                   (Rep.reidx qq83 qq43) :); have qq85 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => qq2 (qq13.run (qq25.run (qq38.run (qq43.run i)))))
                   (@Transfer.Prog.models_empty qq43.stage) (Rep.reidx qq41 qq43) :); have qq86 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _ (fun i => Prop) qq84 (@Transfer.tr_std qq43.stage Type Prop) :);
                   have qq87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq86 :); have qq88 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (IPred I) _ (fun i => qq4 (qq13.run (qq25.run
                   (qq38.run (qq43.run i)))) → Prop) qq85 qq87 :); have qq89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J (IPred I)) _ q _ (fun i => qq14 (qq25.run (qq38.run (qq43.run i)))) qq88 (@Rep.reidx _ _ _ q _
                   (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q qq14 qq15 qq25) qq38) qq43) :); have qq90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ qq42 _ qq44 qq89 qq45 :); have qq91 := (Transfer.Prog.rep_read _ _ _ _ _
                   (@ieval._proof_1 J (IPred I) q qq42) _ qq90 :); have qq92 := (@Transfer.Prog.models_push qq43.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1)
                   (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (ieval q qq42) (fun i => ⟨PUnit.unit, qq4 (qq13.run (qq25.run (qq38.run (qq43.run i))))⟩) (fun i => qq14 (qq25.run (qq38.run (qq43.run i))) (qq44 i)) qq84 qq91 :);
                   have qq93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → (World → ℝ) → Prop) (Arr I Menu) _ m _ (fun i => qq26 (qq38.run (qq43.run i))) qq92 (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m qq26 qq27 qq38) qq43) :);
                   have qq94 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq82) _ qq93 :); have qq95 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq43.stage)
                   (@Transfer.tr_std qq43.stage Type World) :); have qq96 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq95 (@Transfer.tr_std qq43.stage Type ℝ) :);
                   have qq97 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq96 :); have qq98 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq43.stage) qq97 :);
                   have qq99 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed Prop) _ (fun i => Prop) qq98 (@Transfer.tr_std qq43.stage Type Prop) :); have qq100 := (Transfer.Prog.rep_readType _ (fun ρ =>
                   ρ.1.2 → ρ.2) _ _ qq99 :); have qq101 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Menu _ (fun i => (World → ℝ) → Prop) qq85 qq100 :); have qq102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                   (Arr J Menu) _ qq37 _ (fun i => qq39 (qq43.run i)) qq101 (@Rep.reidx _ _ _ qq37 qq39 qq40 qq43) :); have qq103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ qq42 _ qq44 qq102 qq45 :);
                   have qq104 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J Menu qq37 qq42) _ qq103 :); (Transfer.tr_eq _ _ (pool m (ieval q qq42)) (ieval qq37 qq42) _ _ qq94 qq104 :) :); (@Transfer.tr_all qq38.stage J (fun i =>
                   qq2 (qq13.run (qq25.run (qq38.run i)))) (fun i => pool m (ieval q i) = ieval qq37 i) (fun i i_1 => (fun r => ∃ i_2, qq14 (qq25.run (qq38.run i)) i_1 i_2 ∧ qq26 (qq38.run i) i_2 r) = qq39 i i_1) qq41 qq106 :) :);
                   have qq109 := (@Transfer.tr_ex qq25.stage (Arr J Menu) (fun i => qq2 (qq13.run (qq25.run i)) → (World → ℝ) → Prop) (fun g => ∀ (i : Obj.El J), pool m (ieval q i) = ieval g i) (fun i g => ∀ (i_1 : qq2 (qq13.run
                   (qq25.run i))), (fun r => ∃ i_2, qq14 (qq25.run i) i_1 i_2 ∧ qq26 i i_2 r) = g i_1) qq36 qq108 :); have qq112 := (fun (qq110 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq13.run (qq25.run qq110))) ((World → ℝ) → Prop)
                   (fun i r => ∃ i_1, qq14 (qq25.run qq110) i i_1 ∧ qq26 qq110 i_1 r) :); (Transfer.doneBase qq25.stage _ (Transfer.finish _ _ qq109 qq112) :) :); (Transfer.discharge _ _ (Arr I Menu) _ _ qq24 qq114 :) :);
                   (Transfer.discharge _ _ (Arr J (IPred I)) _ _ qq12 qq116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq118 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_2 + 1)) (Type u_2)) qq120 :)
                 exact AutoInt.of_spec (Transfer.doneClose _ _ qq122))) S (fun j => pool m (q j)) (fun j => offers_pool o (le j) (eq j))

theorem Global.of_max (hf : Global f) (p : J → I → Prop)
    (le : ∀ j i, p j i → f i ≤ g j)
    (eq : ∀ j, ∃ i, p j i ∧ f i = g j)
    (hp : IsPredicate (fun z : J ×ᵢ I => p (ifst z) (isnd z))) :
    Global g := by
  obtain ⟨s,h⟩ := hf.maximize p (fun j => (eq j).imp (fun _ => And.left)) hp
  refine (hf.pull (hu := by (set_option backward.isDefEq.respectTransparency false in
                  have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type u_2) (q3 : Rep q1 J q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q41 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                    (Type u_1)) _ I _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i))
                    (q11 : Rep q9.stage s q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                    have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : Obj.El (Arr J I)) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) =>
                    have q32 := (fun (q19 : Obj.El J) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
                    (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :); have q24 := (Transfer.Prog.models_push _
                    (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.2 → ρ.2) (Arr J I) _ s _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q19 _ q21 q25 q22 :);
                    have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I s q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J I) _ q15 _ (fun i => q17 (q20.run i)) q24
                    (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I q15 q19) _ q29 :);
                    (Transfer.tr_eq _ _ (ieval s q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i => ieval s i = ieval q15 i) (fun i i_1 => q10 (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :);
                    have q35 := (@Transfer.tr_ex q9.stage (Arr J I) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g => ∀ (i : Obj.El J), ieval s i = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :);
                    have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _
                    (Arr J I) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q43 :)
                  exact AutoInt.of_spec (Transfer.doneClose _ _ q45))) s).congr fun j => le_antisymm (le j _ (h j).1) ?_
  obtain ⟨i,hi,e⟩ := eq j
  exact e ▸ (h j).2 i hi

end OAI.NumberTheory.RankCircuits.NSA
