-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Oracle.Blend
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

/-!
## Reward and Global preserved by slim moderate sums

Stated here as rules: easiest used by goal type, e.g.
`refine Reward.sum ?_`, then goal is the joint Reward property
on pairs (further arguments may be needed for elaboration).
-/

open Oracle HMeasure

variable {G : Scale} {I J : Obj} {f : I → J → G.R}

theorem Global.reval {μ : I → HMeasure J}
    [∀ i, G.ModMass (μ i)] [∀ i, SlimSupport (μ i)]
    (hf : Global (fun z : I ×ᵢ J => f (ifst z) (isnd z)))
    (hμ : IsInternal μ) :
    Global (fun i => reval (μ i) (f i)) := by
  obtain ⟨μ,rfl⟩ := hμ
  obtain ⟨r,hr⟩ := hf
  refine of_approx (hr := by (set_option backward.isDefEq.respectTransparency false in
                   let q17 := ProdObj I J
                   let q19 := fixed ℝ
                   have q87 := fun (q1 : ShelfModel.Stage) => have q85 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q83 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q4
                     (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _
                     (HMeasure J) _ (fun i => FMeasure (q4 i)) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q81 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2
                     (q11.run i) → FMeasure (q4 (q11.run i))) (q13 : Rep q11.stage μ q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run i))
                     (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q11.run i)) q14 (Rep.reidx q5 q11) :);
                     have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ q17 _ (fun i => q2
                     (q11.run i) × q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ (fun i => ℝ) q18
                     (@Transfer.tr_std q11.stage Type ℝ) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q80 := (fun (q22 : Reidx q11.stage) (q23 : (i : ShelfModel.Sample) → q2 (q11.run
                     (q22.run i)) × q4 (q11.run (q22.run i)) → ℝ) (q24 : Rep q22.stage r q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run (q22.run i)))
                     (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q11) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ (fun i => ℝ) q25
                     (@Transfer.tr_std q22.stage Type ℝ) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q74 := (fun (q28 : Obj.El (Arr I q19)) (q29 : Reidx q22.stage)
                     (q30 : (i : ShelfModel.Sample) → q2 (q11.run (q22.run (q29.run i))) → ℝ) (q31 : Rep q29.stage q28 q30) =>
                     have q72 : (∀ (q32 : Obj.El I) (q33 : Reidx q29.stage) (q34 : (i : ShelfModel.Sample) → q2 (q11.run (q22.run (q29.run (q33.run i))))), Rep q33.stage (α := fun (i : ShelfModel.Sample) => q2 (q11.run (q22.run (q29.run
                       (q33.run i))))) q32 q34 → Transfer.Tr q33.stage ((heval (ieval μ q32) fun (j : Obj.El J) => ieval r (ipair q32 j)) = ieval q28 q32) fun (i : ShelfModel.Sample) => FMeasure.eval.{u_2} (I := (Sigma.mk (β := fun
                       (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × FMeasure (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => FMeasure (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd
                       (β := fun (x : PUnit.{1}) => Type u_2) → ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => FMeasure (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit
                       (q4 (q11.run (q22.run (q29.run (q33.run i)))))) (q12 (q22.run (q29.run (q33.run i))) (q34 i))) fun (j : Sigma.snd (β := fun (x : PUnit.{1}) => Type u_2) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) =>
                       FMeasure (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => FMeasure (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.mk (β := fun (x : PUnit.{1}) =>
                       Type u_2) PUnit.unit (q4 (q11.run (q22.run (q29.run (q33.run i)))))) (q12 (q22.run (q29.run (q33.run i))) (q34 i))))) => q23 (q29.run (q33.run i)) (q34 i, j)).1.1.2) (Sigma.mk (β := fun
                       (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × FMeasure (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => FMeasure (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd
                       (β := fun (x : PUnit.{1}) => Type u_2) → ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => FMeasure (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit
                       (q4 (q11.run (q22.run (q29.run (q33.run i)))))) (q12 (q22.run (q29.run (q33.run i))) (q34 i))) fun (j : Sigma.snd (β := fun (x : PUnit.{1}) => Type u_2) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) =>
                       FMeasure (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => FMeasure (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.mk (β := fun (x : PUnit.{1}) =>
                       Type u_2) PUnit.unit (q4 (q11.run (q22.run (q29.run (q33.run i)))))) (q12 (q22.run (q29.run (q33.run i))) (q34 i))))) => q23 (q29.run (q33.run i)) (q34 i, j)).1.2 (Sigma.mk (β := fun
                       (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × FMeasure (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => FMeasure (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd
                       (β := fun (x : PUnit.{1}) => Type u_2) → ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => FMeasure (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit
                       (q4 (q11.run (q22.run (q29.run (q33.run i)))))) (q12 (q22.run (q29.run (q33.run i))) (q34 i))) fun (j : Sigma.snd (β := fun (x : PUnit.{1}) => Type u_2) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) =>
                       FMeasure (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => FMeasure (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.mk (β := fun (x : PUnit.{1}) =>
                       Type u_2) PUnit.unit (q4 (q11.run (q22.run (q29.run (q33.run i)))))) (q12 (q22.run (q29.run (q33.run i))) (q34 i))))) => q23 (q29.run (q33.run i)) (q34 i, j)).2 = (Sigma.mk (β := fun
                       (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type))) => ρ.fst (β := fun
                       (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type)).fst (β := fun
                       (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun
                       (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_1) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type u_1) () (q2 (q11.run (q22.run (q29.run
                       (q33.run i)))))) ℝ) (q30 (q33.run i))) (q34 i) : (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun
                       (ρ : (_ : Unit) × Type u_1) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun
                       (ρ : (_ : Unit) × Type u_1) => Type)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type) × (ρ.fst (β := fun
                       (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun
                       (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) =>
                       Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) =>
                       Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_1) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type u_1) () (q2 (q11.run (q22.run (q29.run (q33.run i)))))) ℝ) (q30 (q33.run i))) (q34 i)).2) := (fun (q32 : Obj.El I)
                     (q33 : Reidx q29.stage) (q34 : (i : ShelfModel.Sample) → q2 (q11.run (q22.run (q29.run (q33.run i))))) (q35 : Rep q33.stage q32 q34) => let q36 := (opackOn (HFinset.pred (supp (ieval μ q32))) fun j => ieval r
                     (ipair q32 j) :); have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q22) q29) q33 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4
                     (q11.run (q22.run (q29.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q37 :); have q39 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q22) q29) q33 :); have q40 := (Transfer.Prog.models_push _
                     (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run (q22.run (q29.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
                     FMeasure ρ.2) _ _ q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HMeasure J) _ (fun i => FMeasure (q4 (q11.run (q22.run (q29.run (q33.run i)))))) q40 q41 :);
                     have q43 := (Rep.reidx (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ q12 q13 q22) q29) q33 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (HMeasure J)) _ μ _ (fun i => q12 (q22.run (q29.run
                     (q33.run i)))) q42 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q32 _ q34 q44 q35 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (HMeasure J) μ q32) _ q45 :);
                     have q47 := (@Transfer.Prog.models_push q33.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => FMeasure ρ.2) (HMeasure J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard
                     (Type u_2)) Transfer.Prog.empty J) (ieval μ q32) (fun i => ⟨PUnit.unit, q4 (q11.run (q22.run (q29.run (q33.run i))))⟩) (fun i => q12 (q22.run (q29.run (q33.run i))) (q34 i)) q38 q46 :); have q63 := (fun (q48 : Obj.El J)
                     (q49 : Reidx q33.stage) (q50 : (i : ShelfModel.Sample) → q4 (q11.run (q22.run (q29.run (q33.run (q49.run i)))))) (q51 : Rep q49.stage q48 q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                     (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run (q22.run (q29.run (q33.run (q49.run i)))))) (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx _ _ _ I _ q39 q49) :); have q53 := (Transfer.Prog.models_push _
                     (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q11.run (q22.run (q29.run (q33.run (q49.run i)))))) q52 (Rep.reidx q37 q49) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ =>
                     ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ q17 _ (fun i => q2 (q11.run (q22.run (q29.run (q33.run (q49.run i))))) × q4
                     (q11.run (q22.run (q29.run (q33.run (q49.run i)))))) (@Transfer.Prog.models_empty q49.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ (fun i => ℝ) q55
                     (@Transfer.tr_std q49.stage Type ℝ) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q17 q19) _ r _ (fun i => q23 (q29.run (q33.run (q49.run i)))) q56 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _
                     (@Rep.reidx _ _ _ r q23 q24 q29) q33) q49) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q32 _ (fun i => q34 (q49.run i)) q53 (@Rep.reidx _ I _ q32 q34 q35 q49) :);
                     have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q48 _ q50 q58 q51 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I J q32 q48) _ q59 :); have q61 := (@Transfer.Prog.models_push q49.stage
                     ((ρ : (_ : (_ : PUnit.{1}) × Type (max u_1 u_2)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q17 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u_1 u_2)) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q17 q19)
                     (Transfer.Prog.push ((_ : PUnit.{1}) × Type (max u_1 u_2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type
                     (max u_1 u_2))) Transfer.Prog.empty q17) q19) r) (ipair q32 q48) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q22.run (q29.run (q33.run (q49.run i))))) × q4 (q11.run (q22.run (q29.run (q33.run (q49.run i)))))⟩, ℝ⟩, q23
                     (q29.run (q33.run (q49.run i)))⟩) (fun i => (q34 (q49.run i), q50 i)) q57 q60 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q17 q19 r (ipair q32 q48)) _ q61 :) :); have q64 := (opackOn_rep _ _ (fun j => ieval r
                     (ipair q32 j)) _ _ (fun i j => q23 (q29.run (q33.run i)) (q34 i, j)) q37 (@Transfer.tr_std q33.stage Type ℝ) q63 (HFinset.pred (supp (ieval μ q32))) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ)
                     (Arr J q19) _ q36 _ (fun i j => q23 (q29.run (q33.run i)) (q34 i, j)) q47 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 J (ieval μ q32) q36) _ q65 :); have q67 := (Transfer.Prog.models_push _
                     (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ (fun i => ℝ) q40 (@Transfer.tr_std q33.stage Type ℝ) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q19) _ q28 _ (fun i => q30
                     (q33.run i)) q67 (Rep.reidx q31 q33) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q32 _ q34 q68 q35 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q19 q28 q32) _ q69 :);
                     (Transfer.tr_eq _ _ (heval (ieval μ q32) fun j => ieval r (ipair q32 j)) (ieval q28 q32) _ _ q66 q70 :) :); (@Transfer.tr_all q29.stage I (fun i => q2 (q11.run (q22.run (q29.run i)))) (fun i => (heval (ieval μ i)
                     fun j => ieval r (ipair i j)) = ieval q28 i) (fun i i_1 => ((q12 (q22.run (q29.run i)) i_1).eval fun j => q23 (q29.run i) (i_1, j)) = q30 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q22) q29) q72 :) :);
                     have q75 := (@Transfer.tr_ex q22.stage (Arr I q19) (fun i => q2 (q11.run (q22.run i)) → ℝ) (fun g => ∀ (i : Obj.El I), (heval (ieval μ i) fun j => ieval r (ipair i j)) = ieval g i) (fun i g => ∀ (i_1 : q2 (q11.run
                     (q22.run i))), ((q12 (q22.run i) i_1).eval fun j => q23 i (i_1, j)) = g i_1) q27 q74 :); have q78 := (fun (q76 : ShelfModel.Sample) => @AutoInt.solve (q2 (q11.run (q22.run q76))) ℝ (fun i => (q12 (q22.run q76) i).eval
                     fun j => q23 q76 (i, j)) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q75 q78) :) :); (Transfer.discharge _ _ (Arr q17 q19) _ _ q21 q80 :) :); (Transfer.discharge _ _ (Arr I (HMeasure J)) _ _ q10 q81 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q85 :)
                   exact AutoInt.of_spec (Transfer.doneClose _ _ q87))) (fun i => heval (μ i) (fun j => r (ipair i j))) (fun i => ?_)
  exact reval_approx _ (by exact fun I_1 => plot_fun fun J_1 r_1 x a => Plot.app (legal_ieval_const r J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2)
    (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => ρ.1.2) I
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) J) i) J_1) ‹Plot x›)))
    (fun j => by simpa using hr (ipair i j))

theorem Reward.reval {μ : I → HMeasure J}
    [∀ i, G.ModMass (μ i)] [∀ i, SlimSupport (μ i)]
    (hf : Reward (fun z : I ×ᵢ J => f (ifst z) (isnd z)))
    (hμ : IsInternal μ) :
    Reward (fun i => reval (μ i) (f i)) := by
  obtain ⟨μ,rfl⟩ := hμ
  obtain ⟨S,m,o⟩ := hf
  obtain ⟨n,en⟩ : ∃ n : I ⟶ᵢ J ⟶ᵢ Menu, ∀ i j, n i j = m (ipair i j) := by
    (suffices q0 : ∀ {I : Type u_1} {J : Type u_2} (m : I × J → (World → ℝ) → Prop), ∃ (n : I → J → (World → ℝ) → Prop), ∀ (i : I) (j : J), n i j = m (i, j) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := ProdObj I J
        let q11 := GermKit.U.standard Type
        let q33 := Arr J Menu
        have q92 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed ℝ) _ (fun i => ℝ) q12 (@Transfer.tr_std q1 Type ℝ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :);
          have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed Prop) _ (fun i => Prop) q15
          (@Transfer.tr_std q1 Type Prop) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q90 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q7 := (Transfer.Prog.models_push _
          (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q88 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 J q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard
          (Type (max u_1 u_2))) _ q6 _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Menu _ (fun i => (World → ℝ) → Prop) q10 q17 :);
          have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q87 := (fun (q20 : Reidx q1) (q21 : (i : ShelfModel.Sample) → q2 (q20.run i) × q4 (q20.run i) → (World → ℝ) → Prop) (q22 : Rep q20.stage m q21) =>
          have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q3 q20) :); have q24 := (Transfer.Prog.models_push _
          (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q5 q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Worlds _ (fun i =>
          World) (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage Type World) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed ℝ) _ (fun i => ℝ) q25 (@Transfer.tr_std q20.stage Type ℝ) :);
          have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q20.stage) q27 :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed Prop) _ (fun i => Prop) q28 (@Transfer.tr_std q20.stage Type Prop) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Menu _ (fun i => (World → ℝ) → Prop) q24 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q34 := (Transfer.Prog.models_push _
          (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ q33 _ (fun i => q4 (q20.run i) → (World → ℝ) → Prop) q23 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q81 := (fun (q36 : Obj.El
          (Arr I q33)) (q37 : Reidx q20.stage) (q38 : (i : ShelfModel.Sample) → q2 (q20.run (q37.run i)) → q4 (q20.run (q37.run i)) → (World → ℝ) → Prop) (q39 : Rep q37.stage q36 q38) => have q79 := (fun (q40 : Obj.El I)
          (q41 : Reidx q37.stage) (q42 : (i : ShelfModel.Sample) → q2 (q20.run (q37.run (q41.run i)))) (q43 : Rep q41.stage q40 q42) => have q77 := (fun (q44 : Obj.El J) (q45 : Reidx q41.stage) (q46 : (i : ShelfModel.Sample) → q4 (q20.run
          (q37.run (q41.run (q45.run i))))) (q47 : Rep q45.stage q44 q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q45.stage)
          (@Transfer.tr_std q45.stage Type World) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed ℝ) _ (fun i => ℝ) q48 (@Transfer.tr_std q45.stage Type ℝ) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q45.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _
          (fixed Prop) _ (fun i => Prop) q51 (@Transfer.tr_std q45.stage Type Prop) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q54 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q20) q37) q41) q45 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q20.run (q37.run (q41.run (q45.run i)))))
          (@Transfer.Prog.models_empty q45.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Menu _ (fun i => (World → ℝ) → Prop) q55 q53 :); have q57 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q20) q37) q41) q45 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q20.run (q37.run (q41.run (q45.run i)))))
          (@Transfer.Prog.models_empty q45.stage) q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ q33 _
          (fun i => q4 (q20.run (q37.run (q41.run (q45.run i)))) → (World → ℝ) → Prop) q58 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q33) _ q36 _ (fun i => q38 (q41.run (q45.run i))) q60
          (@Rep.reidx _ _ _ q36 _ (@Rep.reidx _ _ _ q36 q38 q39 q41) q45) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q40 _ (fun i => q42 (q45.run i)) q61 (Rep.reidx q43 q45) :);
          have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q33 q36 q40) _ q62 :); have q64 := (@Transfer.Prog.models_push q45.stage ((_ : (_ : PUnit.{1}) × Type u_2) × Type) (fun ρ => ρ.1.2 → ρ.2) q33 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type u_2) (fun ρ => Type) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) Menu) (ieval q36 q40) (fun i => ⟨⟨PUnit.unit, q4 (q20.run (q37.run (q41.run
          (q45.run i))))⟩, (World → ℝ) → Prop⟩) (fun i => q38 (q41.run (q45.run i)) (q42 (q45.run i))) q56 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q44 _ q46 q64 q47 :);
          have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J Menu (ieval q36 q40) q44) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ q6 _ (fun i =>
          q2 (q20.run (q37.run (q41.run (q45.run i)))) × q4 (q20.run (q37.run (q41.run (q45.run i))))) (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ J _ _ q58 q54)) :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Menu _ (fun i => (World → ℝ) → Prop) q67 q53 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q6 Menu) _ m _ (fun i => q21 (q37.run (q41.run
          (q45.run i)))) q68 (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m q21 q22 q37) q41) q45) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q20.run
          (q37.run (q41.run (q45.run i))))) q58 q54 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q40 _ (fun i => q42 (q45.run i)) q70 (Rep.reidx q43 q45) :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) J _ q44 _ q46 q71 q47 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I J q40 q44) _ q72 :); have q74 := (@Transfer.Prog.models_push q45.stage ((ρ : (_ : (_ : PUnit.{1}) × Type
          (max u_1 u_2)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q6 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u_1 u_2)) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q6 Menu) (Transfer.Prog.push ((_ : PUnit.{1}) × Type (max u_1 u_2))
          (fun ρ => Type) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) Transfer.Prog.empty q6) Menu) m) (ipair q40 q44) (fun i => ⟨⟨⟨PUnit.unit, q2 (q20.run (q37.run (q41.run
          (q45.run i)))) × q4 (q20.run (q37.run (q41.run (q45.run i))))⟩, (World → ℝ) → Prop⟩, q21 (q37.run (q41.run (q45.run i)))⟩) (fun i => (q42 (q45.run i), q46 i)) q69 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q6 Menu m (ipair q40 q44)) _ q74 :); (Transfer.tr_eq _ _ (ieval (ieval q36 q40) q44) (ieval m (ipair q40 q44)) _ _ q66 q75 :) :); (Transfer.tr_all _ _ (fun j => ieval (ieval q36 q40) j = ieval m (ipair q40 j))
          (fun i j => q38 (q41.run i) (q42 i) j = q21 (q37.run (q41.run i)) (q42 i, j)) (Rep.reidx (Rep.reidx (Rep.reidx q5 q20) q37) q41) q77 :) :); (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El J), ieval (ieval q36 i) j = ieval m
          (ipair i j)) (fun i i_1 => ∀ (j : q4 (q20.run (q37.run i))), q38 i i_1 j = q21 (q37.run i) (i_1, j)) (Rep.reidx (Rep.reidx q3 q20) q37) q79 :) :); have q82 := (@Transfer.tr_ex q20.stage (Arr I q33) (fun i => q2 (q20.run i) → q4
          (q20.run i) → (World → ℝ) → Prop) (fun n => ∀ (i : Obj.El I) (j : Obj.El J), ieval (ieval n i) j = ieval m (ipair i j)) (fun i n => ∀ (i_1 : q2 (q20.run i)) (j : q4 (q20.run i)), n i_1 j = q21 i (i_1, j)) q35 q81 :);
          have q85 := (fun (q83 : ShelfModel.Sample) => @q0 (q2 (q20.run q83)) (q4 (q20.run q83)) (q21 q83) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q82 q85) :) :); (Transfer.discharge _ _ (Arr q6 Menu) _ _ q19 q87 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q90 :)
        exact Transfer.doneClose _ _ q92); rename_i qc1 qc0; clear I J f reval μ qc1 qc0 m o; intro I J m)
    exact ⟨_,fun _ _ => rfl⟩
  refine of_menus (hm := by (set_option backward.isDefEq.respectTransparency false in
                  let q7 := HMeasure J
                  let q17 := GermKit.U.standard Type
                  let q26 := Arr J Menu
                  have q151 := fun (q1 : ShelfModel.Stage) => have q149 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q147 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 J q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q4
                    (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ q7 _
                    (fun i => FMeasure (q4 i)) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q146 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) → FMeasure (q4
                    (q12.run i))) (q14 : Rep q12.stage μ q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage)
                    (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q5 q12) :);
                    have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage Type World) :); have q19 := (Transfer.Prog.models_push _
                    (fun ρ => Type) q17 _ (fixed ℝ) _ (fun i => ℝ) q18 (@Transfer.tr_std q12.stage Type ℝ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type) q17 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q12.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed Prop) _ (fun i => Prop) q21
                    (@Transfer.tr_std q12.stage Type Prop) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Menu _ (fun i =>
                    (World → ℝ) → Prop) q16 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ q26 _ (fun i =>
                    q4 (q12.run i) → (World → ℝ) → Prop) q15 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q145 := (fun (q29 : Reidx q12.stage) (q30 : (i : ShelfModel.Sample) → q2 (q12.run
                    (q29.run i)) → q4 (q12.run (q29.run i)) → (World → ℝ) → Prop) (q31 : Rep q29.stage n q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q12.run
                    (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q3 q12) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Worlds _ (fun i => World)
                    (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std q29.stage Type World) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed ℝ) _ (fun i => ℝ) q33 (@Transfer.tr_std q29.stage Type ℝ) :);
                    have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q29.stage) q35 :);
                    have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed Prop) _ (fun i => Prop) q36 (@Transfer.tr_std q29.stage Type Prop) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :);
                    have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Menu _ (fun i => (World → ℝ) → Prop) q32 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q139 := (fun (q41 : Obj.El
                    (Arr I Menu)) (q42 : Reidx q29.stage) (q43 : (i : ShelfModel.Sample) → q2 (q12.run (q29.run (q42.run i))) → (World → ℝ) → Prop) (q44 : Rep q42.stage q41 q43) =>
                    have q137 : (∀ (q45 : Obj.El I) (q46 : Reidx q42.stage) (q47 : (i : ShelfModel.Sample) → q2 (q12.run (q29.run (q42.run (q46.run i))))), Rep q46.stage (α := fun (i : ShelfModel.Sample) => q2 (q12.run (q29.run (q42.run
                      (q46.run i))))) q45 q47 → Transfer.Tr q46.stage (mix (ieval μ q45) (ieval n q45) = ieval q41 q45) fun (i : ShelfModel.Sample) => Eq (α := (World → ℝ) → Prop) (fun (s : World → ℝ) => ∃ (r : q4 (q12.run (q29.run (q42.run
                      (q46.run i)))) → World → ℝ), (∀ i_1 ∈ FMeasure.supp (q13 (q29.run (q42.run (q46.run i))) (q47 i)), q30 (q42.run (q46.run i)) (q47 i) i_1 (r i_1)) ∧ (fun (w : World) => (q13 (q29.run (q42.run (q46.run i))) (q47 i)).eval
                      fun (i : q4 (q12.run (q29.run (q42.run (q46.run i))))) => r i w) = s) ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun
                      (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun
                      (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1)) (Sigma.mk (β := fun
                      (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type)) (Sigma.mk (β := fun
                      (ρ : (_ : Unit) × Type u_1) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type u_1) () (q2 (q12.run (q29.run (q42.run (q46.run i)))))) ((World → ℝ) → Prop)) (q43 (q46.run i)))
                      (q47 i) : (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type))) × ρ.fst
                      (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type)).fst (β := fun
                      (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun
                      (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun
                      (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1)) (Sigma.mk (β := fun
                      (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type)) (Sigma.mk (β := fun
                      (ρ : (_ : Unit) × Type u_1) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type u_1) () (q2 (q12.run (q29.run (q42.run (q46.run i)))))) ((World → ℝ) → Prop)) (q43 (q46.run i))) (q47 i)).2)) := (fun (q45 : Obj.El I)
                    (q46 : Reidx q42.stage) (q47 : (i : ShelfModel.Sample) → q2 (q12.run (q29.run (q42.run (q46.run i))))) (q48 : Rep q46.stage q45 q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Worlds _ (fun i =>
                    World) (@Transfer.Prog.models_empty q46.stage) (@Transfer.tr_std q46.stage Type World) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed ℝ) _ (fun i => ℝ) q49
                    (@Transfer.tr_std q46.stage Type ℝ) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q56 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q12) q29) q42) q46 :);
                    let q71 := (ieval μ q45 :); have q125 := (fun (q52 : Obj.El Read) (q53 : Reidx q46.stage) (q54 : ShelfModel.Sample → World → ℝ) (q55 : Rep q53.stage q52 q54) => have q57 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q12.run (q29.run (q42.run (q46.run (q53.run i)))))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q56 q53) :); have q58 := (Transfer.Prog.models_push _
                    (fun ρ => Type) q17 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q53.stage) (@Transfer.tr_std q53.stage Type World) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed ℝ) _ (fun i =>
                    ℝ) q58 (@Transfer.tr_std q53.stage Type ℝ) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Read _ (fun i =>
                    World → ℝ) q57 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :); have q77 := (Rep.reidx (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ q13 q14 q29) q42) q46) q53 :);
                    have q123 := (fun (q63 : Obj.El (Arr J Read)) (q64 : Reidx q53.stage) (q65 : (i : ShelfModel.Sample) → q4 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run i)))))) → World → ℝ) (q66 : Rep q64.stage q63 q65) =>
                    have q94 := (Rep.reidx (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n q30 q31 q42) q46) q53) q64 :);
                    have q111 : (∀ (q67 : Obj.El J) (q68 : Reidx q64.stage) (q69 : (i : ShelfModel.Sample) → q4 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i)))))))), Rep q68.stage (α := fun (i : ShelfModel.Sample) => q4
                      (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i)))))))) q67 q69 → Transfer.Tr q68.stage (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
                      Type u_2))) × ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd (β := fun (x : PUnit.{1}) => Type u_2)) (fun
                      (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) × ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd
                      (β := fun (x : PUnit.{1}) => Type u_2)) => ρ.snd (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset
                      (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd (β := fun (x : PUnit.{1}) => Type u_2)) ∈ ρ.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) => ρ.fst
                      (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd (β := fun (x : PUnit.{1}) => Type u_2)).snd (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun
                      (x : PUnit.{1}) => Type u_2)))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun
                      (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd (β := fun (x : PUnit.{1}) => Type u_2)) J (Transfer.Prog.push
                      ((_ : PUnit.{1}) × Type u_2) (fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type u_2)
                      (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) (supp q71)) q67) → ieval q63 q67 ∈ ieval (ieval n q45) q67) fun (i : ShelfModel.Sample) => Membership.mem.{u_2, u_2} (α := Sigma.snd (β := fun (x : PUnit.{1}) =>
                      Type u_2) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun
                      (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd (β := fun (x : PUnit.{1}) => Type u_2)) (Sigma.mk (β := fun
                      (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd (β := fun
                      (x : PUnit.{1}) => Type u_2)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit (q4 (q12.run
                      (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i))))))))) (FMeasure.supp (q13 (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i)))))) (q47 (q53.run (q64.run (q68.run i))))))) (q69 i))))) (γ := Finset
                      (Sigma.snd (β := fun (x : PUnit.{1}) => Type u_2) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.fst (β := fun
                      (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd (β := fun
                      (x : PUnit.{1}) => Type u_2)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd
                      (β := fun (x : PUnit.{1}) => Type u_2))).snd (β := fun (x : PUnit.{1}) => Type u_2)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.mk (β := fun
                      (x : PUnit.{1}) => Type u_2) PUnit.unit (q4 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i))))))))) (FMeasure.supp (q13 (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i)))))) (q47 (q53.run
                      (q64.run (q68.run i))))))) (q69 i)))))) (Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.fst (β := fun
                      (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd (β := fun
                      (x : PUnit.{1}) => Type u_2)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd
                      (β := fun (x : PUnit.{1}) => Type u_2))).snd (β := fun (x : PUnit.{1}) => Type u_2)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.mk (β := fun
                      (x : PUnit.{1}) => Type u_2) PUnit.unit (q4 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i))))))))) (FMeasure.supp (q13 (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i)))))) (q47 (q53.run
                      (q64.run (q68.run i))))))) (q69 i))) : Finset (Sigma.snd (β := fun (x : PUnit.{1}) => Type u_2) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.fst
                      (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd
                      (β := fun (x : PUnit.{1}) => Type u_2)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset
                      (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd (β := fun (x : PUnit.{1}) => Type u_2)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.mk
                      (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit (q4 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i))))))))) (FMeasure.supp (q13 (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i)))))) (q47
                      (q53.run (q64.run (q68.run i))))))) (q69 i)))))) (Sigma.snd (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun
                      (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd (β := fun (x : PUnit.{1}) => Type u_2)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun
                      (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd (β := fun (x : PUnit.{1}) => Type u_2)) (Sigma.mk (β := fun
                      (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit (q4 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run
                      (q68.run i))))))))) (FMeasure.supp (q13 (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i)))))) (q47 (q53.run (q64.run (q68.run i))))))) (q69 i)) : Sigma.snd (β := fun (x : PUnit.{1}) => Type u_2) (Sigma.fst
                      (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
                      Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd (β := fun (x : PUnit.{1}) => Type u_2)) (Sigma.mk (β := fun
                      (ρ : (ρ : (_ : PUnit.{1}) × Type u_2) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))).snd (β := fun
                      (x : PUnit.{1}) => Type u_2)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u_2) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type u_2))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type u_2) PUnit.unit (q4 (q12.run
                      (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i))))))))) (FMeasure.supp (q13 (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i)))))) (q47 (q53.run (q64.run (q68.run i))))))) (q69 i))))) → Sigma.snd
                      (β := fun (ρ : Unit) => Prop) (Sigma.mk (β := fun (ρ : Unit) => Prop) () (q30 (q42.run (q46.run (q53.run (q64.run (q68.run i))))) (q47 (q53.run (q64.run (q68.run i)))) (q69 i) (q65 (q68.run i) (q69 i))))) := (fun
                    (q67 : Obj.El J) (q68 : Reidx q64.stage) (q69 : (i : ShelfModel.Sample) → q4 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i)))))))) (q70 : Rep q68.stage q67 q69) => have q72 := (Rep.reidx
                    (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q29) q42) q46) q53) q64) q68 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                    (Type u_1)) _ I _ (fun i => q2 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i)))))))) (@Transfer.Prog.models_empty q68.stage) q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
                    (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i)))))))) (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _
                    (Rep.reidx q56 q53) q64) q68) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ q7 _
                    (fun i => FMeasure (q4 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i))))))))) q73 q75 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q7) _ μ _ (fun i => q13 (q29.run
                    (q42.run (q46.run (q53.run (q64.run (q68.run i))))))) q76 (Rep.reidx (Rep.reidx q77 q64) q68) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q45 _ (fun i => q47 (q53.run (q64.run (q68.run i)))) q78
                    (@Rep.reidx _ I _ q45 _ (@Rep.reidx _ I _ q45 _ (@Rep.reidx _ I _ q45 q47 q48 q53) q64) q68) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 μ q45) _ q79 :);
                    have q81 := (@Transfer.Prog.models_push q68.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => FMeasure ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) q71
                    (fun i => ⟨PUnit.unit, q4 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i)))))))⟩) (fun i => q13 (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i)))))) (q47 (q53.run (q64.run
                    (q68.run i))))) q74 q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 J q71) _ q81 :); have q83 := (@Transfer.Prog.models_push q68.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => Finset ρ.2) (HFinset J)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) (supp q71) (fun i => ⟨PUnit.unit, q4 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i)))))))⟩)
                    (fun i => FMeasure.supp (q13 (q29.run (q42.run (q46.run (q53.run (q64.run (q68.run i)))))) (q47 (q53.run (q64.run (q68.run i)))))) q74 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.2) J _ q67 _ q69 q83 q70 :); have q85 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q84 :); let q86 := (ieval (ieval n q45) q67 :); have q87 := (@ieval._proof_1 Read (fixed Prop) q86 (ieval q63 q67) :);
                    have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q68.stage) (@Transfer.tr_std q68.stage Type World) :); have q89 := (Transfer.Prog.models_push _
                    (fun ρ => Type) q17 _ (fixed ℝ) _ (fun i => ℝ) q88 (@Transfer.tr_std q68.stage Type ℝ) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type) q17 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q68.stage) q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed Prop) _ (fun i => Prop) q91
                    (@Transfer.tr_std q68.stage Type Prop) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ q26 _ (fun i => q4 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run
                    (q68.run i))))))) → (World → ℝ) → Prop) q73 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q17 _ _ _ _ q74 (@Transfer.Prog.rep_readType _ _ _ _ _ q92))) :);
                    have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q26) _ n _ (fun i => q30 (q42.run (q46.run (q53.run (q64.run (q68.run i)))))) q93 (Rep.reidx q94 q68) :); have q96 := (Transfer.Prog.models_push _
                    (fun ρ => ρ.1.1.2) I _ q45 _ (fun i => q47 (q53.run (q64.run (q68.run i)))) q95 (@Rep.reidx _ I _ q45 _ (@Rep.reidx _ I _ q45 _ (@Rep.reidx _ I _ q45 q47 q48 q53) q64) q68) :);
                    have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q26 n q45) _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Menu _ (fun i => (World → ℝ) → Prop) q74
                    (@Transfer.Prog.rep_readType _ _ _ _ _ q92) :); have q99 := (@Transfer.Prog.models_push q68.stage ((_ : (_ : PUnit.{1}) × Type u_2) × Type) (fun ρ => ρ.1.2 → ρ.2) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2)
                    (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) Menu) (ieval n q45) (fun i => ⟨⟨PUnit.unit, q4 (q12.run (q29.run (q42.run (q46.run (q53.run
                    (q64.run (q68.run i)))))))⟩, (World → ℝ) → Prop⟩) (fun i => q30 (q42.run (q46.run (q53.run (q64.run (q68.run i))))) (q47 (q53.run (q64.run (q68.run i))))) q98 q97 :); have q100 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.1.2) J _ q67 _ q69 q99 q70 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J Menu (ieval n q45) q67) _ q100 :); have q102 := (@Transfer.Prog.models_push q68.stage
                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Type) q17 Transfer.Prog.empty Read) (fixed Prop)) q86 (fun i => ⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩) (fun i => q30 (q42.run (q46.run (q53.run (q64.run (q68.run i))))) (q47 (q53.run (q64.run (q68.run i))))
                    (q69 i)) q92 q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Read _ (fun i => World → ℝ) q74 q90 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J Read) _ q63 _
                    (fun i => q65 (q68.run i)) q103 (Rep.reidx q66 q68) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q67 _ q69 q104 q70 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@ieval._proof_1 J Read q63 q67) _ q105 :); have q107 := (@Transfer.Prog.models_push q68.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Read (Transfer.Prog.push
                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Type) q17 Transfer.Prog.empty Read) (fixed Prop)) q86) (ieval q63 q67) (fun i => ⟨⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩, q30 (q42.run (q46.run (q53.run (q64.run (q68.run i))))) (q47 (q53.run (q64.run (q68.run i)))) (q69 i)⟩)
                    (fun i => q65 (q68.run i) (q69 i)) q102 q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q86 (ieval q63 q67)) _ (fun i => q30 (q42.run (q46.run (q53.run (q64.run (q68.run i)))))
                    (q47 (q53.run (q64.run (q68.run i)))) (q69 i) (q65 (q68.run i) (q69 i))) (@Transfer.Prog.models_empty q68.stage) (Transfer.Prog.rep_read _ _ _ _ _ q87 _ q107) :); have q109 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                    ρ.2) _ _ q108 :); (Transfer.tr_arrow _ (ieval q63 q67 ∈ q86) _ _ q85 q109 :) :); have q112 := (Transfer.tr_all _ _ (fun i => i ∈ supp q71 → ieval q63 i ∈ ieval (ieval n q45) i) (fun i i_1 => i_1 ∈ FMeasure.supp (q13
                    (q29.run (q42.run (q46.run (q53.run (q64.run i))))) (q47 (q53.run (q64.run i)))) → q30 (q42.run (q46.run (q53.run (q64.run i)))) (q47 (q53.run (q64.run i))) i_1 (q65 i i_1)) (@Rep.reidx _ _ _ J _
                    (Rep.reidx q56 q53) q64) q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run i)))))))
                    (@Transfer.Prog.models_empty q64.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q29) q42) q46) q53) q64) :); have q114 := (Transfer.Prog.models_push _
                    (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ q7 _ (fun i => FMeasure (q4 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run i)))))))) q113 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                    (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q64.stage) (@Rep.reidx _ _ _ J _ (Rep.reidx q56 q53) q64))) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q7) _ μ _ (fun i => q13
                    (q29.run (q42.run (q46.run (q53.run (q64.run i)))))) q114 (Rep.reidx q77 q64) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q45 _ (fun i => q47 (q53.run (q64.run i))) q115 (@Rep.reidx _ I _ q45 _
                    (@Rep.reidx _ I _ q45 q47 q48 q53) q64) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 μ q45) _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                    (Type u_2)) _ J _ (fun i => q4 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run i))))))) (@Transfer.Prog.models_empty q64.stage) (@Rep.reidx _ _ _ J _ (Rep.reidx q56 q53) q64) :);
                    have q119 := (@Transfer.Prog.models_push q64.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => FMeasure ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) q71
                    (fun i => ⟨PUnit.unit, q4 (q12.run (q29.run (q42.run (q46.run (q53.run (q64.run i))))))⟩) (fun i => q13 (q29.run (q42.run (q46.run (q53.run (q64.run i))))) (q47 (q53.run (q64.run i)))) q118 q117 :);
                    have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → World → ℝ) (Arr J Read) _ q63 _ q65 q119 q66 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@blend._proof_1 J q71 q63) _ q120 :);
                    have q122 := (Transfer.tr_eq _ _ (blend q71 q63) _ _ _ q121 (Rep.reidx q55 q64) :); (Transfer.tr_and _ _ _ _ q112 q122 :) :); have q124 := (@Transfer.tr_ex q53.stage (Arr J Read) (fun i => q4 (q12.run (q29.run (q42.run
                    (q46.run (q53.run i))))) → World → ℝ) (fun r => (∀ i ∈ supp q71, ieval r i ∈ ieval (ieval n q45) i) ∧ blend q71 r = q52) (fun i r => (∀ i_1 ∈ FMeasure.supp (q13 (q29.run (q42.run (q46.run (q53.run i)))) (q47
                    (q53.run i))), q30 (q42.run (q46.run (q53.run i))) (q47 (q53.run i)) i_1 (r i_1)) ∧ (fun w => (q13 (q29.run (q42.run (q46.run (q53.run i)))) (q47 (q53.run i))).eval fun i => r i w) = q54 i) q62 q123 :);
                    (Transfer.rep_truthData _ _ q124 :) :); have q126 := (opack_rep Read _ (fun s => truthData (∃ r, (∀ i ∈ supp q71, ieval r i ∈ ieval (ieval n q45) i) ∧ blend q71 r = s)) _ _ (fun (i : ShelfModel.Sample) (s : World → ℝ) =>
                    ∃ (r : q4 (q12.run (q29.run (q42.run (q46.run i)))) → World → ℝ), (∀ i_1 ∈ FMeasure.supp (q13 (q29.run (q42.run (q46.run i))) (q47 i)), q30 (q42.run (q46.run i)) (q47 i) i_1 (r i_1)) ∧ (fun (w : World) => (q13 (q29.run
                    (q42.run (q46.run i))) (q47 i)).eval fun (i : q4 (q12.run (q29.run (q42.run (q46.run i))))) => r i w) = s) q51 (@Transfer.tr_std q46.stage Type Prop) q125 :); have q127 := (Rep.reidx (Rep.reidx (Rep.reidx
                    (Rep.reidx q3 q12) q29) q42) q46 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q12.run (q29.run (q42.run (q46.run i)))))
                    (@Transfer.Prog.models_empty q46.stage) q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q46.stage) q51 :);
                    have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed Prop) _ (fun i => Prop) q129 (@Transfer.tr_std q46.stage Type Prop) :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    ρ.1.2 → ρ.2) _ _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Menu _ (fun i => (World → ℝ) → Prop) q128 q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                    (Arr I Menu) _ q41 _ (fun i => q43 (q46.run i)) q132 (@Rep.reidx _ _ _ q41 q43 q44 q46) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q45 _ q47 q133 q48 :);
                    have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Menu q41 q45) _ q134 :); (Transfer.tr_eq _ _ (mix q71 (ieval n q45)) (ieval q41 q45) _ _ q126 q135 :) :); (@Transfer.tr_all q42.stage I (fun i => q2
                    (q12.run (q29.run (q42.run i)))) (fun i => mix (ieval μ i) (ieval n i) = ieval q41 i) (fun (i : ShelfModel.Sample) (i_1 : q2 (q12.run (q29.run (q42.run i)))) => (fun (s : World → ℝ) => ∃ (r : q4 (q12.run (q29.run
                    (q42.run i))) → World → ℝ), (∀ i_2 ∈ FMeasure.supp (q13 (q29.run (q42.run i)) i_1), q30 (q42.run i) i_1 i_2 (r i_2)) ∧ (fun (w : World) => (q13 (q29.run (q42.run i)) i_1).eval fun (i : q4 (q12.run (q29.run
                    (q42.run i)))) => r i w) = s) = q43 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q29) q42) q137 :) :); have q140 := (Transfer.tr_ex (Arr I Menu) _ (fun g => ∀ (i : Obj.El I), mix (ieval μ i) (ieval n i) = ieval g i)
                    (fun (i : ShelfModel.Sample) (g : q2 (q12.run (q29.run i)) → (World → ℝ) → Prop) => ∀ (i_1 : q2 (q12.run (q29.run i))), (fun (s : World → ℝ) => ∃ (r : q4 (q12.run (q29.run i)) → World → ℝ), (∀ i_2 ∈ FMeasure.supp (q13
                    (q29.run i) i_1), q30 i i_1 i_2 (r i_2)) ∧ (fun (w : World) => (q13 (q29.run i) i_1).eval fun (i : q4 (q12.run (q29.run i))) => r i w) = s) = g i_1) q40 q139 :); have q143 := (fun (q141 : ShelfModel.Sample) =>
                    @AutoInt.solve (q2 (q12.run (q29.run q141))) ((World → ℝ) → Prop) (fun (i : q2 (q12.run (q29.run q141))) (s : World → ℝ) => ∃ (r : q4 (q12.run (q29.run q141)) → World → ℝ), (∀ i_1 ∈ FMeasure.supp (q13
                    (q29.run q141) i), q30 q141 i i_1 (r i_1)) ∧ (fun (w : World) => (q13 (q29.run q141) i).eval fun (i : q4 (q12.run (q29.run q141))) => r i w) = s) :); (Transfer.doneBase q29.stage _ (Transfer.finish _ _ q140 q143) :) :);
                    (Transfer.discharge _ _ (Arr I q26) _ _ q28 q145 :) :); (Transfer.discharge _ _ (Arr I q7) _ _ q11 q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q147 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q149 :)
                  exact AutoInt.of_spec (Transfer.doneClose _ _ q151))) S (fun i => Oracle.mix (μ i) (n i)) (fun i => offers_mix _ (fun j _ => ?_))
  rw [en]
  simpa using o (ipair i j)

theorem Global.rexpect {P : I → HDist J}
    [∀ i, SlimSupport (HDist.measure (P i))]
    (hf : Global (fun z : I ×ᵢ J => f (ifst z) (isnd z)))
    (hP : IsInternal P) :
    Global (fun i => rexpect (P i) (f i)) := by
  obtain ⟨P,rfl⟩ := hP
  exact .reval (hμ := by (set_option backward.isDefEq.respectTransparency false in
               have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
                 (@Transfer.Prog.models_empty q1) q3 :); have q48 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q4
                 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => FProb ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HDist J) _
                 (fun i => FProb (q4 i)) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q46 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → FProb (q4 (q11.run i)))
                 (q13 : Rep q11.stage P q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
                 have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HMeasure J) _ (fun i => FMeasure (q4 (q11.run i))) q14 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                 (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ J q4 q5 q11))) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q40 := (fun (q17 : Obj.El (Arr I
                 (HMeasure J))) (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run i)) → FMeasure (q4 (q11.run (q18.run i)))) (q20 : Rep q18.stage q17 q19) => have q38 := (fun (q21 : Obj.El I)
                 (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run (q22.run i)))) (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                 (Type u_2)) _ J _ (fun i => q4 (q11.run (q18.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q18) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                 (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run (q18.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q22) :); have q27 := (Transfer.Prog.models_push _
                 (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HDist J) _ (fun i => FProb (q4 (q11.run (q18.run (q22.run i))))) q26 (@Transfer.Prog.rep_readType _ _ _ _ _ q25) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                 ρ.1.2 → ρ.2) (Arr I (HDist J)) _ P _ (fun i => q12 (q18.run (q22.run i))) q27 (Rep.reidx (@Rep.reidx _ _ _ P q12 q13 q18) q22) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q21 _ q23 q28 q24 :);
                 have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (HDist J) P q21) _ q29 :); have q31 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => FProb ρ.2) (HDist J)
                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) (ieval P q21) (fun i => ⟨PUnit.unit, q4 (q11.run (q18.run (q22.run i)))⟩) (fun i => q12 (q18.run (q22.run i))
                 (q23 i)) q25 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 J (ieval P q21)) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _
                 (HMeasure J) _ (fun i => FMeasure (q4 (q11.run (q18.run (q22.run i))))) q26 (@Transfer.Prog.rep_readType _ _ _ _ _ q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (HMeasure J)) _ q17 _
                 (fun i => q19 (q22.run i)) q33 (Rep.reidx q20 q22) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q21 _ q23 q34 q24 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
                 (HMeasure J) q17 q21) _ q35 :); (Transfer.tr_eq _ _ (HDist.measure (ieval P q21)) (ieval q17 q21) _ _ q32 q36 :) :); (Transfer.tr_all _ _ (fun i => HDist.measure (ieval P i) = ieval q17 i) (fun i i_1 => (q12
                 (q18.run i) i_1).toFMeasure = q19 i i_1) (Rep.reidx (Rep.reidx q3 q11) q18) q38 :) :); have q41 := (@Transfer.tr_ex q11.stage (Arr I (HMeasure J)) (fun i => q2 (q11.run i) → FMeasure (q4 (q11.run i))) (fun g =>
                 ∀ (i : Obj.El I), HDist.measure (ieval P i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q11.run i)), (q12 i i_1).toFMeasure = g i_1) q16 q40 :); have q44 := (fun (q42 : ShelfModel.Sample) => @AutoInt.solve (q2 (q11.run q42))
                 (FMeasure (q4 (q11.run q42))) (fun i => (q12 q42 i).toFMeasure) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q41 q44) :) :); (Transfer.discharge _ _ (Arr I (HDist J)) _ _ q10 q46 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q50 :)
               exact AutoInt.of_spec (Transfer.doneClose _ _ q52))) hf

theorem Global.sumOn {s : I → HFinset J} [∀ i, G.Light (s i)]
    (hf : Global (fun z : I ×ᵢ J => f (ifst z) (isnd z)))
    (hs : IsInternal s) :
    Global (fun i => G.sumOn (s i) (f i)) := by
  obtain ⟨s,rfl⟩ := hs
  exact .reval (hμ := by (set_option backward.isDefEq.respectTransparency false in
               have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
                 (@Transfer.Prog.models_empty q1) q3 :); have q48 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q4
                 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HFinset J) _
                 (fun i => Finset (q4 i)) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q46 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → Finset (q4 (q11.run i)))
                 (q13 : Rep q11.stage s q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
                 have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HMeasure J) _ (fun i => FMeasure (q4 (q11.run i))) q14 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                 (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ J q4 q5 q11))) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q40 := (fun (q17 : Obj.El (Arr I
                 (HMeasure J))) (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run i)) → FMeasure (q4 (q11.run (q18.run i)))) (q20 : Rep q18.stage q17 q19) => have q38 := (fun (q21 : Obj.El I)
                 (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run (q22.run i)))) (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                 (Type u_2)) _ J _ (fun i => q4 (q11.run (q18.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q18) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                 (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run (q18.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q22) :); have q27 := (Transfer.Prog.models_push _
                 (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HFinset J) _ (fun i => Finset (q4 (q11.run (q18.run (q22.run i))))) q26 (@Transfer.Prog.rep_readType _ _ _ _ _ q25) :); have q28 := (Transfer.Prog.models_push _
                 (fun ρ => ρ.1.2 → ρ.2) (Arr I (HFinset J)) _ s _ (fun i => q12 (q18.run (q22.run i))) q27 (Rep.reidx (@Rep.reidx _ _ _ s q12 q13 q18) q22) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                 ρ.1.1.2) I _ q21 _ q23 q28 q24 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (HFinset J) s q21) _ q29 :); have q31 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ =>
                 Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) (ieval s q21) (fun i => ⟨PUnit.unit, q4 (q11.run (q18.run (q22.run i)))⟩) (fun i => q12
                 (q18.run (q22.run i)) (q23 i)) q25 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 J (ieval s q21)) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                 (Type u_2)) _ (HMeasure J) _ (fun i => FMeasure (q4 (q11.run (q18.run (q22.run i))))) q26 (@Transfer.Prog.rep_readType _ _ _ _ _ q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I
                 (HMeasure J)) _ q17 _ (fun i => q19 (q22.run i)) q33 (Rep.reidx q20 q22) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q21 _ q23 q34 q24 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                 (@ieval._proof_1 I (HMeasure J) q17 q21) _ q35 :); (Transfer.tr_eq _ _ (count (ieval s q21)) (ieval q17 q21) _ _ q32 q36 :) :); (Transfer.tr_all _ _ (fun i => count (ieval s i) = ieval q17 i) (fun i i_1 => FMeasure.count
                 (q12 (q18.run i) i_1) = q19 i i_1) (Rep.reidx (Rep.reidx q3 q11) q18) q38 :) :); have q41 := (@Transfer.tr_ex q11.stage (Arr I (HMeasure J)) (fun i => q2 (q11.run i) → FMeasure (q4 (q11.run i))) (fun g =>
                 ∀ (i : Obj.El I), count (ieval s i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q11.run i)), FMeasure.count (q12 i i_1) = g i_1) q16 q40 :); have q44 := (fun (q42 : ShelfModel.Sample) => @AutoInt.solve (q2 (q11.run q42))
                 (FMeasure (q4 (q11.run q42))) (fun i => FMeasure.count (q12 q42 i)) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q41 q44) :) :); (Transfer.discharge _ _ (Arr I (HFinset J)) _ _ q10 q46 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q50 :)
               exact AutoInt.of_spec (Transfer.doneClose _ _ q52))) hf

theorem Global.sum [G.Small J]
    (hf : Global (fun z : I ×ᵢ J => f (ifst z) (isnd z))) :
    Global (fun i => G.sum (f i)) :=
  have := G.small_hFinite J
  .sumOn (hs := by (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1
         have q20 := @HFinset.univ._proof_2 _ (@Scale.small_hFinite _ _ qi1)
         have q30 := @Scale.small_hFinite _ _ qi1
         have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type u_2) (q3 : Rep q1 I q2) => have q43 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 J q4) => have q6 := (Transfer.tr_fact
           (IsHFinite J) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q4 (@Transfer.Prog.models_empty q1) q5)) :); have q41 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q4
           (q7.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
           have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (HFinset J) _ (fun i => Finset (q4 (q7.run i))) q9 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
           (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ J q4 q5 q7))) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q34 := (fun (q12 : Obj.El (Arr I (HFinset J)))
           (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) → Finset (q4 (q7.run (q13.run i)))) (q15 : Rep q13.stage q12 q14) => have q32 := (fun (q16 : Obj.El I) (q17 : Reidx q13.stage)
           (q18 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q17.run i)))) (q19 : Rep q17.stage q16 q18) => have q22 := (fun (q21 : ShelfModel.Sample) => q8 (q13.run (q17.run q21)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
           Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q4 (q7.run (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q13) q17) :);
           have q24 := (@Transfer.Prog.models_assumeProof q17.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty J)
           (@Scale.small_hFinite _ _ qi1) (fun i => ⟨PUnit.unit, q4 (q7.run (q13.run (q17.run i)))⟩) q22 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q2 (q7.run
           (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (HFinset J) _
           (fun i => Finset (q4 (q7.run (q13.run (q17.run i))))) q25 (@Transfer.Prog.rep_readType _ _ _ _ _ q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (HFinset J)) _ q12 _ (fun i => q14 (q17.run i)) q26
           (Rep.reidx q15 q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q16 _ q18 q27 q19 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (HFinset J) q12 q16) _ q28 :); (Transfer.tr_eq _ _
           (HFinset.univ J) (ieval q12 q16) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q24) q29 :) :); (Transfer.tr_all _ _ (fun i => HFinset.univ J = ieval q12 i) (fun (i : ShelfModel.Sample) => fun (x27 : q2 (q7.run (q13.run i))) => @Eq
           (Finset (q4 (q7.run (q13.run i)))) (@Finset.univ (q4 (q7.run (q13.run i))) (Fintype.ofFinite (q4 (q7.run (q13.run i))))) (q14 i x27)) (Rep.reidx (Rep.reidx q3 q7) q13) q32 :) :); have q35 := (Transfer.tr_ex (Arr I (HFinset J)) _
           (fun g => ∀ (i : Obj.El I), HFinset.univ J = ieval g i) (fun (i : ShelfModel.Sample) => fun (g : q2 (q7.run i) → Finset (q4 (q7.run i))) => ∀ (x24 : q2 (q7.run i)), @Eq (Finset (q4 (q7.run i))) (@Finset.univ (q4 (q7.run i))
           (Fintype.ofFinite (q4 (q7.run i)))) (g x24)) q11 q34 :); have q39 := (fun (q36 : ShelfModel.Sample) => have q37 := (HFinset.univ._proof_1 (⟨⟨PUnit.unit, q4 (q7.run q36)⟩, q8 q36⟩) :); (@AutoInt.solve (q2 (q7.run q36)) (Finset (q4
           (q7.run q36))) (fun (i : q2 (q7.run q36)) => @Finset.univ (q4 (q7.run q36)) (Fintype.ofFinite (q4 (q7.run q36)))) :) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q35 q39) :) :); (Transfer.dischargeProof _ _ _ (id
           (@Scale.small_hFinite _ _ qi1)) _ q6 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q43 :) :);
           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q45 :)
         exact AutoInt.of_spec (Transfer.doneClose _ _ q47))) hf

theorem Reward.rexpect {P : I → HDist J}
    [∀ i, SlimSupport (HDist.measure (P i))]
    (hf : Reward (fun z : I ×ᵢ J => f (ifst z) (isnd z)))
    (hP : IsInternal P) :
    Reward (fun i => rexpect (P i) (f i)) := by
  obtain ⟨P,rfl⟩ := hP
  exact .reval (hμ := by (set_option backward.isDefEq.respectTransparency false in
               have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
                 (@Transfer.Prog.models_empty q1) q3 :); have q48 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q4
                 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => FProb ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HDist J) _
                 (fun i => FProb (q4 i)) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q46 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → FProb (q4 (q11.run i)))
                 (q13 : Rep q11.stage P q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
                 have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HMeasure J) _ (fun i => FMeasure (q4 (q11.run i))) q14 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                 (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ J q4 q5 q11))) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q40 := (fun (q17 : Obj.El (Arr I
                 (HMeasure J))) (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run i)) → FMeasure (q4 (q11.run (q18.run i)))) (q20 : Rep q18.stage q17 q19) => have q38 := (fun (q21 : Obj.El I)
                 (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run (q22.run i)))) (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                 (Type u_2)) _ J _ (fun i => q4 (q11.run (q18.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q18) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                 (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run (q18.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q22) :); have q27 := (Transfer.Prog.models_push _
                 (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HDist J) _ (fun i => FProb (q4 (q11.run (q18.run (q22.run i))))) q26 (@Transfer.Prog.rep_readType _ _ _ _ _ q25) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                 ρ.1.2 → ρ.2) (Arr I (HDist J)) _ P _ (fun i => q12 (q18.run (q22.run i))) q27 (Rep.reidx (@Rep.reidx _ _ _ P q12 q13 q18) q22) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q21 _ q23 q28 q24 :);
                 have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (HDist J) P q21) _ q29 :); have q31 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => FProb ρ.2) (HDist J)
                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) (ieval P q21) (fun i => ⟨PUnit.unit, q4 (q11.run (q18.run (q22.run i)))⟩) (fun i => q12 (q18.run (q22.run i))
                 (q23 i)) q25 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 J (ieval P q21)) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _
                 (HMeasure J) _ (fun i => FMeasure (q4 (q11.run (q18.run (q22.run i))))) q26 (@Transfer.Prog.rep_readType _ _ _ _ _ q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (HMeasure J)) _ q17 _
                 (fun i => q19 (q22.run i)) q33 (Rep.reidx q20 q22) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q21 _ q23 q34 q24 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
                 (HMeasure J) q17 q21) _ q35 :); (Transfer.tr_eq _ _ (HDist.measure (ieval P q21)) (ieval q17 q21) _ _ q32 q36 :) :); (Transfer.tr_all _ _ (fun i => HDist.measure (ieval P i) = ieval q17 i) (fun i i_1 => (q12
                 (q18.run i) i_1).toFMeasure = q19 i i_1) (Rep.reidx (Rep.reidx q3 q11) q18) q38 :) :); have q41 := (@Transfer.tr_ex q11.stage (Arr I (HMeasure J)) (fun i => q2 (q11.run i) → FMeasure (q4 (q11.run i))) (fun g =>
                 ∀ (i : Obj.El I), HDist.measure (ieval P i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q11.run i)), (q12 i i_1).toFMeasure = g i_1) q16 q40 :); have q44 := (fun (q42 : ShelfModel.Sample) => @AutoInt.solve (q2 (q11.run q42))
                 (FMeasure (q4 (q11.run q42))) (fun i => (q12 q42 i).toFMeasure) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q41 q44) :) :); (Transfer.discharge _ _ (Arr I (HDist J)) _ _ q10 q46 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q50 :)
               exact AutoInt.of_spec (Transfer.doneClose _ _ q52))) hf

theorem Reward.sumOn {s : I → HFinset J} [∀ i, G.Light (s i)]
    (hf : Reward (fun z : I ×ᵢ J => f (ifst z) (isnd z)))
    (hs : IsInternal s) :
    Reward (fun i => G.sumOn (s i) (f i)) := by
  obtain ⟨s,rfl⟩ := hs
  exact .reval (hμ := by (set_option backward.isDefEq.respectTransparency false in
               have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
                 (@Transfer.Prog.models_empty q1) q3 :); have q48 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q4
                 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HFinset J) _
                 (fun i => Finset (q4 i)) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q46 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → Finset (q4 (q11.run i)))
                 (q13 : Rep q11.stage s q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
                 have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HMeasure J) _ (fun i => FMeasure (q4 (q11.run i))) q14 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                 (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ J q4 q5 q11))) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q40 := (fun (q17 : Obj.El (Arr I
                 (HMeasure J))) (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run i)) → FMeasure (q4 (q11.run (q18.run i)))) (q20 : Rep q18.stage q17 q19) => have q38 := (fun (q21 : Obj.El I)
                 (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run (q22.run i)))) (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                 (Type u_2)) _ J _ (fun i => q4 (q11.run (q18.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q18) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                 (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run (q18.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q22) :); have q27 := (Transfer.Prog.models_push _
                 (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HFinset J) _ (fun i => Finset (q4 (q11.run (q18.run (q22.run i))))) q26 (@Transfer.Prog.rep_readType _ _ _ _ _ q25) :); have q28 := (Transfer.Prog.models_push _
                 (fun ρ => ρ.1.2 → ρ.2) (Arr I (HFinset J)) _ s _ (fun i => q12 (q18.run (q22.run i))) q27 (Rep.reidx (@Rep.reidx _ _ _ s q12 q13 q18) q22) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                 ρ.1.1.2) I _ q21 _ q23 q28 q24 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (HFinset J) s q21) _ q29 :); have q31 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ =>
                 Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) (ieval s q21) (fun i => ⟨PUnit.unit, q4 (q11.run (q18.run (q22.run i)))⟩) (fun i => q12
                 (q18.run (q22.run i)) (q23 i)) q25 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 J (ieval s q21)) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                 (Type u_2)) _ (HMeasure J) _ (fun i => FMeasure (q4 (q11.run (q18.run (q22.run i))))) q26 (@Transfer.Prog.rep_readType _ _ _ _ _ q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I
                 (HMeasure J)) _ q17 _ (fun i => q19 (q22.run i)) q33 (Rep.reidx q20 q22) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q21 _ q23 q34 q24 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                 (@ieval._proof_1 I (HMeasure J) q17 q21) _ q35 :); (Transfer.tr_eq _ _ (count (ieval s q21)) (ieval q17 q21) _ _ q32 q36 :) :); (Transfer.tr_all _ _ (fun i => count (ieval s i) = ieval q17 i) (fun i i_1 => FMeasure.count
                 (q12 (q18.run i) i_1) = q19 i i_1) (Rep.reidx (Rep.reidx q3 q11) q18) q38 :) :); have q41 := (@Transfer.tr_ex q11.stage (Arr I (HMeasure J)) (fun i => q2 (q11.run i) → FMeasure (q4 (q11.run i))) (fun g =>
                 ∀ (i : Obj.El I), count (ieval s i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q11.run i)), FMeasure.count (q12 i i_1) = g i_1) q16 q40 :); have q44 := (fun (q42 : ShelfModel.Sample) => @AutoInt.solve (q2 (q11.run q42))
                 (FMeasure (q4 (q11.run q42))) (fun i => FMeasure.count (q12 q42 i)) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q41 q44) :) :); (Transfer.discharge _ _ (Arr I (HFinset J)) _ _ q10 q46 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q50 :)
               exact AutoInt.of_spec (Transfer.doneClose _ _ q52))) hf

theorem Reward.sum [G.Small J]
    (hf : Reward (fun z : I ×ᵢ J => f (ifst z) (isnd z))) :
    Reward (fun i => G.sum (f i)) :=
  have := G.small_hFinite J
  .sumOn (hs := by (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1
         have q20 := @HFinset.univ._proof_2 _ (@Scale.small_hFinite _ _ qi1)
         have q30 := @Scale.small_hFinite _ _ qi1
         have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type u_2) (q3 : Rep q1 I q2) => have q43 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 J q4) => have q6 := (Transfer.tr_fact
           (IsHFinite J) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q4 (@Transfer.Prog.models_empty q1) q5)) :); have q41 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q4
           (q7.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
           have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (HFinset J) _ (fun i => Finset (q4 (q7.run i))) q9 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
           (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ J q4 q5 q7))) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q34 := (fun (q12 : Obj.El (Arr I (HFinset J)))
           (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) → Finset (q4 (q7.run (q13.run i)))) (q15 : Rep q13.stage q12 q14) => have q32 := (fun (q16 : Obj.El I) (q17 : Reidx q13.stage)
           (q18 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q17.run i)))) (q19 : Rep q17.stage q16 q18) => have q22 := (fun (q21 : ShelfModel.Sample) => q8 (q13.run (q17.run q21)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
           Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q4 (q7.run (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q13) q17) :);
           have q24 := (@Transfer.Prog.models_assumeProof q17.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty J)
           (@Scale.small_hFinite _ _ qi1) (fun i => ⟨PUnit.unit, q4 (q7.run (q13.run (q17.run i)))⟩) q22 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q2 (q7.run
           (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (HFinset J) _
           (fun i => Finset (q4 (q7.run (q13.run (q17.run i))))) q25 (@Transfer.Prog.rep_readType _ _ _ _ _ q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (HFinset J)) _ q12 _ (fun i => q14 (q17.run i)) q26
           (Rep.reidx q15 q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q16 _ q18 q27 q19 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (HFinset J) q12 q16) _ q28 :); (Transfer.tr_eq _ _
           (HFinset.univ J) (ieval q12 q16) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q24) q29 :) :); (Transfer.tr_all _ _ (fun i => HFinset.univ J = ieval q12 i) (fun (i : ShelfModel.Sample) => fun (x27 : q2 (q7.run (q13.run i))) => @Eq
           (Finset (q4 (q7.run (q13.run i)))) (@Finset.univ (q4 (q7.run (q13.run i))) (Fintype.ofFinite (q4 (q7.run (q13.run i))))) (q14 i x27)) (Rep.reidx (Rep.reidx q3 q7) q13) q32 :) :); have q35 := (Transfer.tr_ex (Arr I (HFinset J)) _
           (fun g => ∀ (i : Obj.El I), HFinset.univ J = ieval g i) (fun (i : ShelfModel.Sample) => fun (g : q2 (q7.run i) → Finset (q4 (q7.run i))) => ∀ (x24 : q2 (q7.run i)), @Eq (Finset (q4 (q7.run i))) (@Finset.univ (q4 (q7.run i))
           (Fintype.ofFinite (q4 (q7.run i)))) (g x24)) q11 q34 :); have q39 := (fun (q36 : ShelfModel.Sample) => have q37 := (HFinset.univ._proof_1 (⟨⟨PUnit.unit, q4 (q7.run q36)⟩, q8 q36⟩) :); (@AutoInt.solve (q2 (q7.run q36)) (Finset (q4
           (q7.run q36))) (fun (i : q2 (q7.run q36)) => @Finset.univ (q4 (q7.run q36)) (Fintype.ofFinite (q4 (q7.run q36)))) :) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q35 q39) :) :); (Transfer.dischargeProof _ _ _ (id
           (@Scale.small_hFinite _ _ qi1)) _ q6 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q43 :) :);
           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q45 :)
         exact AutoInt.of_spec (Transfer.doneClose _ _ q47))) hf

end OAI.NumberTheory.RankCircuits.NSA
