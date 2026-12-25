-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Oracle.Select
public import OAI.NumberTheory.EllipticRank.Oracle.Eval
public import OAI.NumberTheory.EllipticRank.Oracle.Global

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

/-! ## Basic facts on Reward -/

open Oracle Filter

variable {S : Site} {G : Scale} {I J : Obj} {f g : I → G.R}

namespace Reward

theorem congr (hf : Reward f) (h : ∀ i, f i = g i) : Reward g :=
  funext h ▸ hf

theorem of_menus (S : Site) (m : I → Menu)
    (o : ∀ i, Offers S (m i) (f i))
    (hm : IsInternal m) : Reward f :=
  let ⟨m,e⟩ := hm
  ⟨S,m,e ▸ o⟩

theorem pull (hf : Reward f) (u : J → I) (hu : IsInternal u) :
    Reward (fun j => f (u j)) := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨S,m,o⟩ := hf
  exact of_menus (hm := by (set_option backward.isDefEq.respectTransparency false in
                 let q7 := GermKit.U.standard Type
                 have q79 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
                   have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q8 (@Transfer.tr_std q1 Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :);
                   have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed Prop) _ (fun i =>
                   Prop) q11 (@Transfer.tr_std q1 Type Prop) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q77 := (fun (q2 : ShelfModel.Sample → Type u_2) (q3 : Rep q1 J q2) => have q75 := (fun
                   (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                   have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Menu _ (fun i => (World → ℝ) → Prop) q6 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q74 := (fun (q16 : Reidx q1)
                   (q17 : (i : ShelfModel.Sample) → q4 (q16.run i) → (World → ℝ) → Prop) (q18 : Rep q16.stage m q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2
                   (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q16.run i)) q19
                   (Rep.reidx q5 q16) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q73 := (fun (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → q2 (q16.run (q22.run i)) → q4 (q16.run
                   (q22.run i))) (q24 : Rep q22.stage u q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2 (q16.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage)
                   (Rep.reidx (Rep.reidx q3 q16) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage Type World) :);
                   have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q26 (@Transfer.tr_std q22.stage Type ℝ) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :);
                   have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q22.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed Prop) _
                   (fun i => Prop) q29 (@Transfer.tr_std q22.stage Type Prop) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Menu _ (fun i =>
                   (World → ℝ) → Prop) q25 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q67 := (fun (q34 : Obj.El (Arr J Menu)) (q35 : Reidx q22.stage) (q36 : (i : ShelfModel.Sample) → q2
                   (q16.run (q22.run (q35.run i))) → (World → ℝ) → Prop) (q37 : Rep q35.stage q34 q36) => have q65 := (fun (q38 : Obj.El J) (q39 : Reidx q35.stage) (q40 : (i : ShelfModel.Sample) → q2 (q16.run (q22.run (q35.run
                   (q39.run i))))) (q41 : Rep q39.stage q38 q40) => have q42 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q16) q22) q35) q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                   (Type u_1)) _ I _ (fun i => q4 (q16.run (q22.run (q35.run (q39.run i))))) (@Transfer.Prog.models_empty q39.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Worlds _ (fun i => World)
                   (@Transfer.Prog.models_empty q39.stage) (@Transfer.tr_std q39.stage Type World) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q44 (@Transfer.tr_std q39.stage Type ℝ) :);
                   have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q39.stage) q46 :);
                   have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed Prop) _ (fun i => Prop) q47 (@Transfer.tr_std q39.stage Type Prop) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :);
                   have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Menu _ (fun i => (World → ℝ) → Prop) q43 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Menu) _ m _ (fun i => q17 (q22.run
                   (q35.run (q39.run i)))) q50 (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m q17 q18 q22) q35) q39) :); have q52 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q22) q35) q39 :);
                   have q53 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2 (q16.run (q22.run (q35.run (q39.run i))))) (@Transfer.Prog.models_empty q39.stage) q52 :);
                   have q54 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q16.run (q22.run (q35.run (q39.run i))))) q53 q42 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                   ρ.1.2 → ρ.2) (Arr J I) _ u _ (fun i => q23 (q35.run (q39.run i))) q54 (Rep.reidx (@Rep.reidx _ _ _ u q23 q24 q35) q39) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q38 _ q40 q55 q41 :);
                   have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I u q38) _ q56 :); have q58 := (@Transfer.Prog.models_push q39.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I
                   (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I Menu) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1)
                   (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) Menu) m) (ieval u q38) (fun i => ⟨⟨⟨PUnit.unit, q4 (q16.run (q22.run (q35.run (q39.run i))))⟩, (World → ℝ) → Prop⟩, q17 (q22.run (q35.run (q39.run i)))⟩) (fun i =>
                   q23 (q35.run (q39.run i)) (q40 i)) q51 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Menu m (ieval u q38)) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Menu _
                   (fun i => (World → ℝ) → Prop) q53 q49 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J Menu) _ q34 _ (fun i => q36 (q39.run i)) q60 (Rep.reidx q37 q39) :);
                   have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q38 _ q40 q61 q41 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J Menu q34 q38) _ q62 :); (Transfer.tr_eq _ _ (ieval m (ieval u q38))
                   (ieval q34 q38) _ _ q59 q63 :) :); (Transfer.tr_all _ _ (fun i => ieval m (ieval u i) = ieval q34 i) (fun i i_1 => q17 (q22.run (q35.run i)) (q23 (q35.run i) i_1) = q36 i i_1) (Rep.reidx (Rep.reidx
                   (Rep.reidx q3 q16) q22) q35) q65 :) :); have q68 := (@Transfer.tr_ex q22.stage (Arr J Menu) (fun i => q2 (q16.run (q22.run i)) → (World → ℝ) → Prop) (fun g => ∀ (i : Obj.El J), ieval m (ieval u i) = ieval g i) (fun i g =>
                   ∀ (i_1 : q2 (q16.run (q22.run i))), q17 (q22.run i) (q23 i i_1) = g i_1) q33 q67 :); have q71 := (fun (q69 : ShelfModel.Sample) => @AutoInt.solve (q2 (q16.run (q22.run q69))) ((World → ℝ) → Prop) (fun i => q17
                   (q22.run q69) (q23 q69 i)) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q68 q71) :) :); (Transfer.discharge _ _ (Arr J I) _ _ q21 q73 :) :); (Transfer.discharge _ _ (Arr I Menu) _ _ q15 q74 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q77 :)
                 exact AutoInt.of_spec (Transfer.doneClose _ _ q79))) S (fun j => m (u j)) (fun _ => o _)

theorem ite {p : I → Prop} [DecidablePred p] (hf : Reward f) (hg : Reward g)
    (hp : IsPredicate p) :
    Reward (fun i => if p i then f i else g i) := by
  classical
  obtain ⟨S,m,om⟩ := hf
  obtain ⟨T,n,on⟩ := hg
  obtain ⟨q,hq⟩ := hp
  refine of_menus (hm := by (set_option backward.isDefEq.respectTransparency false in
                  let qq5 := GermKit.U.standard Type
                  let qq6 := fixed Prop
                  let qq24 := Arr I Menu
                  have qq101 := fun (qq1 : ShelfModel.Stage) => have qq99 := (fun (qq2 : ShelfModel.Sample → Type u_1) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                    (Type u_1)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ qq6 _ (fun i => Prop) qq4 (@Transfer.tr_std qq1 Type Prop) :);
                    have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq7 :); have qq98 := (fun (qq9 : Reidx qq1) (qq10 : (i : ShelfModel.Sample) → qq2 (qq9.run i) → Prop) (qq11 : Rep qq9.stage q qq10) =>
                    have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq9.run i)) (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx qq3 qq9) :);
                    have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq9.stage) (@Transfer.tr_std qq9.stage Type World) :); have qq14 := (Transfer.Prog.models_push _
                    (fun ρ => Type) qq5 _ (fixed ℝ) _ (fun i => ℝ) qq13 (@Transfer.tr_std qq9.stage Type ℝ) :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq14 :); have qq16 := (Transfer.Prog.models_push _
                    (fun ρ => Type) qq5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq9.stage) qq15 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ qq6 _ (fun i => Prop) qq16
                    (@Transfer.tr_std qq9.stage Type Prop) :); have qq18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq17 :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Menu _ (fun i =>
                    (World → ℝ) → Prop) qq12 qq18 :); have qq20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq19 :); have qq97 := (fun (qq21 : Reidx qq9.stage) (qq22 : (i : ShelfModel.Sample) → qq2 (qq9.run
                    (qq21.run i)) → (World → ℝ) → Prop) (qq23 : Rep qq21.stage m qq22) => have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq9.run (qq21.run i)))
                    (@Transfer.Prog.models_empty qq21.stage) (Rep.reidx (Rep.reidx qq3 qq9) qq21) :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq21.stage)
                    (@Transfer.tr_std qq21.stage Type World) :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ (fixed ℝ) _ (fun i => ℝ) qq26 (@Transfer.tr_std qq21.stage Type ℝ) :);
                    have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq27 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq21.stage) qq28 :);
                    have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ qq6 _ (fun i => Prop) qq29 (@Transfer.tr_std qq21.stage Type Prop) :); have qq31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq30 :);
                    have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Menu _ (fun i => (World → ℝ) → Prop) qq25 qq31 :); have qq33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq32 :); have qq96 := (fun
                    (qq34 : Reidx qq21.stage) (qq35 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq21.run (qq34.run i))) → (World → ℝ) → Prop) (qq36 : Rep qq34.stage n qq35) => have qq37 := (Rep.reidx (Rep.reidx
                    (Rep.reidx qq3 qq9) qq21) qq34 :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq9.run (qq21.run (qq34.run i))))
                    (@Transfer.Prog.models_empty qq34.stage) qq37 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq34.stage)
                    (@Transfer.tr_std qq34.stage Type World) :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ (fixed ℝ) _ (fun i => ℝ) qq39 (@Transfer.tr_std qq34.stage Type ℝ) :);
                    have qq41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq40 :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty qq34.stage) qq41 :);
                    have qq43 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ qq6 _ (fun i => Prop) qq42 (@Transfer.tr_std qq34.stage Type Prop) :); have qq44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq43 :);
                    have qq45 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Menu _ (fun i => (World → ℝ) → Prop) qq38 qq44 :); have qq46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq45 :); have qq90 := (fun
                    (qq47 : Obj.El qq24) (qq48 : Reidx qq34.stage) (qq49 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq21.run (qq34.run (qq48.run i)))) → (World → ℝ) → Prop) (qq50 : Rep qq48.stage qq47 qq49) => have qq88 := (fun
                    (qq51 : Obj.El I) (qq52 : Reidx qq48.stage) (qq53 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq21.run (qq34.run (qq48.run (qq52.run i)))))) (qq54 : Rep qq52.stage qq51 qq53) => have qq55 := (@ite_internal Menu (qq51 ∈ q)
                    (Classical.propDecidable (qq51 ∈ q)) (ieval m qq51) (ieval n qq51) :); have qq56 := (@icond._proof_1 Menu (truthData (qq51 ∈ q)) (ieval m qq51) (ieval n qq51) :); have qq57 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type) qq5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq52.stage) (@Transfer.tr_std qq52.stage Type World) :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ (fixed ℝ) _ (fun i => ℝ) qq57
                    (@Transfer.tr_std qq52.stage Type ℝ) :); have qq59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq58 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Read _ (fun i => World → ℝ)
                    (@Transfer.Prog.models_empty qq52.stage) qq59 :); have qq61 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ qq6 _ (fun i => Prop) qq60 (@Transfer.tr_std qq52.stage Type Prop) :);
                    have qq62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq61 :); have qq63 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Menu _ (fun i => (World → ℝ) → Prop)
                    (@Transfer.Prog.models_empty qq52.stage) qq62 :); have qq64 := (Rep.reidx (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q qq10 qq11 qq21) qq34) qq48) qq52 :); have qq65 := (Transfer.Prog.models_push _
                    (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq9.run (qq21.run (qq34.run (qq48.run (qq52.run i)))))) (@Transfer.Prog.models_empty qq52.stage) (@Rep.reidx _ _ _ I _
                    (Rep.reidx qq37 qq48) qq52) :); have qq66 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ qq6 _ (fun i => Prop) qq65 (@Transfer.tr_std qq52.stage Type Prop) :); have qq67 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.2 → ρ.2) (Arr I qq6) _ q _ (fun i => qq10 (qq21.run (qq34.run (qq48.run (qq52.run i))))) qq66 qq64 :); have qq68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq51 _ qq53 qq67 qq54 :);
                    have qq69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq6 q qq51) _ qq68 :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq6 _ (ieval q qq51) _ (fun i => qq10 (qq21.run (qq34.run (qq48.run
                    (qq52.run i)))) (qq53 i)) (@Transfer.Prog.models_empty qq52.stage) qq69 :); have qq71 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq70 :); have qq72 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq6 _ (truthData
                    (qq51 ∈ q)) _ (fun i => qq10 (qq21.run (qq34.run (qq48.run (qq52.run i)))) (qq53 i)) qq63 (Transfer.rep_truthData (qq51 ∈ q) _ qq71) :); have qq73 := (Transfer.Prog.models_push _ (fun ρ => Type) qq5 _ Menu _ (fun i =>
                    (World → ℝ) → Prop) qq65 qq62 :); have qq74 := (Rep.reidx (@Rep.reidx _ qq24 _ m _ (@Rep.reidx _ qq24 _ m qq22 qq23 qq34) qq48) qq52 :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq24 _ m _
                    (fun i => qq22 (qq34.run (qq48.run (qq52.run i)))) qq73 qq74 :); have qq76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq51 _ qq53 qq75 qq54 :); have qq77 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@ieval._proof_1 I Menu m qq51) _ qq76 :); have qq78 := (@Transfer.Prog.models_push qq52.stage ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun ρ => ρ.1.2) Menu (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Prop) qq6
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq5 Transfer.Prog.empty Menu) (truthData (qq51 ∈ q))) (ieval m qq51) (fun i => ⟨⟨PUnit.unit, (World → ℝ) → Prop⟩, qq10 (qq21.run (qq34.run (qq48.run (qq52.run i))))
                    (qq53 i)⟩) (fun i => qq22 (qq34.run (qq48.run (qq52.run i))) (qq53 i)) qq72 qq77 :); have qq79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq24 _ n _ (fun i => qq35 (qq48.run (qq52.run i))) qq73
                    (@Rep.reidx _ qq24 _ n _ (@Rep.reidx _ qq24 _ n qq35 qq36 qq48) qq52) :); have qq80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq51 _ qq53 qq79 qq54 :); have qq81 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@ieval._proof_1 I Menu n qq51) _ qq80 :); have qq82 := (@Transfer.Prog.models_push qq52.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2) (fun ρ => ρ.1.1.2) Menu (Transfer.Prog.push
                    ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun ρ => ρ.1.2) Menu (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Prop) qq6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq5 Transfer.Prog.empty Menu) (truthData
                    (qq51 ∈ q))) (ieval m qq51)) (ieval n qq51) (fun i => ⟨⟨⟨PUnit.unit, (World → ℝ) → Prop⟩, qq10 (qq21.run (qq34.run (qq48.run (qq52.run i)))) (qq53 i)⟩, qq22 (qq34.run (qq48.run (qq52.run i))) (qq53 i)⟩) (fun i => qq35
                    (qq48.run (qq52.run i)) (qq53 i)) qq78 qq81 :); have qq83 := (Transfer.rep_rewrite _ _ _ qq55 _ _ (Transfer.Prog.rep_read _ _ _ _ _ qq56 _ qq82) :); have qq84 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.2 → ρ.2) qq24 _ qq47 _ (fun i => qq49 (qq52.run i)) qq73 (@Rep.reidx _ qq24 _ qq47 qq49 qq50 qq52) :); have qq85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq51 _ qq53 qq84 qq54 :);
                    have qq86 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Menu qq47 qq51) _ qq85 :); (Transfer.tr_eq _ _ _ (ieval qq47 qq51) _ _ qq83 qq86 :) :); (Transfer.tr_all _ _ (fun i =>
                    (if i ∈ q then ieval m i else ieval n i) = ieval qq47 i) (fun i i_1 => (if qq10 (qq21.run (qq34.run (qq48.run i))) i_1 then qq22 (qq34.run (qq48.run i)) i_1 else qq35 (qq48.run i) i_1) = qq49 i i_1)
                    (Rep.reidx qq37 qq48) qq88 :) :); have qq91 := (@Transfer.tr_ex qq34.stage qq24 (fun i => qq2 (qq9.run (qq21.run (qq34.run i))) → (World → ℝ) → Prop) (fun g =>
                    ∀ (i : Obj.El I), (if i ∈ q then ieval m i else ieval n i) = ieval g i) (fun i g => ∀ (i_1 : qq2 (qq9.run (qq21.run (qq34.run i)))), (if qq10 (qq21.run (qq34.run i)) i_1 then qq22
                    (qq34.run i) i_1 else qq35 i i_1) = g i_1) qq46 qq90 :); have qq94 := (fun (qq92 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq9.run (qq21.run (qq34.run qq92)))) ((World → ℝ) → Prop) (fun i => if qq10 (qq21.run
                    (qq34.run qq92)) i then qq22 (qq34.run qq92) i else qq35 qq92 i) :); (Transfer.doneBase qq34.stage _ (Transfer.finish _ _ qq91 qq94) :) :); (Transfer.discharge _ _ qq24 _ _ qq33 qq96 :) :);
                    (Transfer.discharge _ _ qq24 _ _ qq20 qq97 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq8 qq98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq99 :)
                  exact AutoInt.of_spec (Transfer.doneClose _ _ qq101))) (S.inter T) (fun i => if i ∈ q then m i else n i) (fun i => ?_)
  simp only [← hq]
  split
  · exact (om i).left T
  · exact (on i).right S

theorem global [Testable I] (hf : Reward f) : Global f := by
  obtain ⟨S,m,o⟩ := hf
  obtain ⟨p,hp⟩ := attain o
  exact Global.of_approx (fun i => master.eval (p i)) (fun i => (hp i).2)
    (Legal.internal (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Observer.legal_eval master J) (Plot.app (legal_ieval_const p J) ‹Plot x›)))

theorem legal (hf : Reward f) : Legal f := by
  apply legal_fun
  intro J x hx
  exact plot_iff_legal.mpr ((hf.pull x hx.internal).global.legal)

/-- If all offered leaves evaluate as on blank, a menu realization
proves the stronger property Global. -/
theorem global_of_blank {m : I ⟶ᵢ Menu} (o : ∀ i, Offers S (m i) (f i))
    (e : ∀ i, ∀ g ∈ m i, master.eval g = g blank) : Global f := by
  obtain ⟨p,hp⟩ := select_blank
  refine Global.of_approx (hr := by (set_option backward.isDefEq.respectTransparency false in
                          let q4 := GermKit.U.standard Type
                          have q72 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
                            have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q5 (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
                            have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _
                            (fun i => Prop) q8 (@Transfer.tr_std q1 Type Prop) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Menu _ (fun i =>
                            (World → ℝ) → Prop) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Read _ (fun i => World → ℝ) q11 q7 :); have q13 := (Transfer.Prog.rep_readType _
                            (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q70 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q68 := (fun (q14 : ShelfModel.Sample → ((World → ℝ) → Prop) → World → ℝ) (q15 : Rep q1 p q14) =>
                            have q66 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → q2 (q16.run i) → (World → ℝ) → Prop) (q18 : Rep q16.stage m q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                            (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i =>
                            ℝ) q21 (@Transfer.tr_std q16.stage Type ℝ) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q64 := (fun (q19 : ShelfModel.Sample → World) (q20 : Rep q16.stage blank q19) =>
                            have q58 := (fun (q24 : Obj.El (Arr I (fixed ℝ))) (q25 : Reidx q16.stage) (q26 : (i : ShelfModel.Sample) → q2 (q16.run (q25.run i)) → ℝ) (q27 : Rep q25.stage q24 q26) => have q56 := (fun (q28 : Obj.El I)
                            (q29 : Reidx q25.stage) (q30 : (i : ShelfModel.Sample) → q2 (q16.run (q25.run (q29.run i)))) (q31 : Rep q29.stage q28 q30) => have q32 := (@ieval._proof_1 Worlds (fixed ℝ) (ieval p (ieval m q28)) blank :);
                            have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std q29.stage Type World) :); have q34 := (Transfer.Prog.models_push _
                            (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q33 (@Transfer.tr_std q29.stage Type ℝ) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _
                            (fun ρ => Type) q4 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q29.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q36
                            (@Transfer.tr_std q29.stage Type Prop) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Menu _ (fun i =>
                            (World → ℝ) → Prop) (@Transfer.Prog.models_empty q29.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Read _ (fun i => World → ℝ) q39 q35 :); have q41 := (Transfer.Prog.models_push _
                            (fun ρ => ρ.1.2 → ρ.2) (Arr Menu Read) _ p _ (fun i => q14 (q16.run (q25.run (q29.run i)))) q40 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx q1 _ _ p q14 q15 q16) q25) q29) :);
                            have q42 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q16.run (q25.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx
                            (Rep.reidx q3 q16) q25) q29) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Menu _ (fun i => (World → ℝ) → Prop) q42 q38 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                            (Arr I Menu) _ m _ (fun i => q17 (q25.run (q29.run i))) q43 (Rep.reidx (@Rep.reidx _ _ _ m q17 q18 q25) q29) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q28 _ q30 q44 q31 :);
                            have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Menu m q28) _ q45 :); have q47 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
                            ρ.1.1.2) Menu (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Menu Read) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Menu) Read) p) (ieval m q28) (fun i => ⟨⟨⟨PUnit.unit, (World → ℝ) → Prop⟩, World → ℝ⟩, q14 (q16.run (q25.run (q29.run i)))⟩) (fun i => q17
                            (q25.run (q29.run i)) (q30 i)) q41 q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Menu Read p (ieval m q28)) _ q47 :); have q49 := (@Transfer.Prog.models_push q29.stage
                            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                            Type) q4 Transfer.Prog.empty Worlds) (fixed ℝ)) (ieval p (ieval m q28)) (fun i => ⟨⟨PUnit.unit, World⟩, ℝ⟩) (fun i => q14 (q16.run (q25.run (q29.run i))) (q17 (q25.run (q29.run i)) (q30 i))) q34 q48 :);
                            have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Worlds _ blank _ (fun i => q19 (q25.run (q29.run i))) q49 (Rep.reidx (Rep.reidx q20 q25) q29) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                            Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q42 (@Transfer.tr_std q29.stage Type ℝ) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) _ q24 _ (fun i => q26 (q29.run i)) q51
                            (Rep.reidx q27 q29) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q28 _ q30 q52 q31 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) q24 q28) _ q53 :);
                            (Transfer.tr_eq _ _ (ieval (ieval p (ieval m q28)) blank) (ieval q24 q28) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q50) q54 :) :); (Transfer.tr_all _ _ (fun i => ieval (ieval p
                            (ieval m i)) blank = ieval q24 i) (fun i i_1 => q14 (q16.run (q25.run i)) (q17 (q25.run i) i_1) (q19 (q25.run i)) = q26 i i_1) (Rep.reidx (Rep.reidx q3 q16) q25) q56 :) :); have q59 := (@Transfer.tr_ex q16.stage
                            (Arr I (fixed ℝ)) (fun i => q2 (q16.run i) → ℝ) (fun g => ∀ (i : Obj.El I), ieval (ieval p (ieval m i)) blank = ieval g i) (fun i g => ∀ (i_1 : q2 (q16.run i)), q14 (q16.run i) (q17 i i_1)
                            (q19 i) = g i_1) q23 q58 :); have q62 := (fun (q60 : ShelfModel.Sample) => @AutoInt.solve (q2 (q16.run q60)) ℝ (fun i => q14 (q16.run q60) (q17 q60 i) (q19 q60)) :); (Transfer.doneBase q16.stage _
                            (Transfer.finish _ _ q59 q62) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage Type World) q64 :) :); (Transfer.discharge _ _ (Arr I Menu) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                            (@Transfer.Prog.models_push q1 _ _ q4 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3) q10)) q66 :) :); (Transfer.dischargeFixed _ _
                            (Arr Menu Read) _ _ q13 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q70 :)
                          exact AutoInt.of_spec (Transfer.doneClose _ _ q72))) (fun i => p (m i) blank) (fun i => ?_)
  have w := hp G _ (o i).viable (e i)
  rw [← e i _ w.mem]
  exact w.attains (o i)

theorem global_of_high (hf : Reward f) (h : ¬Low G) : Global f :=
  let ⟨_,_,o⟩ := hf
  global_of_blank o (fun i g hg => ((o i).safe g hg).const h _)

end Reward

/-! ### Making a reward from affine reads -/

namespace Oracle

def single (r : Read) : Menu := Transfer.Prog.read ((_ : PUnit.{1}) × (World → ℝ)) (fun ρ => (World → ℝ) → Prop) (fun ρ x => x = (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => World → ℝ) Read Transfer.Prog.empty r) Menu (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q10 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1)
                                       (@Transfer.tr_std q1 Type World) :); have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q2 (@Transfer.tr_std q1 Type ℝ) :);
                                       have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :); have q9 := (fun (q5 : ShelfModel.Sample → World → ℝ) (q6 : Rep q1 r q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                       World → ℝ) Read _ r _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ x => x = ρ.2) _ Menu _ q7 (@Transfer.Prog.rep_readType q1 _ _ _ _
                                       (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) q4) (@Transfer.tr_std q1 Type Prop))) :);
                                       (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ Read _ _ q4 q9 :)
                                     exact Transfer.doneClose _ _ q10))

@[simp] theorem mem_single {r g : Read} : g ∈ single r ↔ g = r := by (suffices q0 : ∀ {r g : World → ℝ}, (fun x => x = r) g ↔ g = r from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         have q18 := fun (q9 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World)
                                                                           (@Transfer.Prog.models_empty q9) (@Transfer.tr_std q9 Type World) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                           (fixed ℝ) _ (fun i => ℝ) q10 (@Transfer.tr_std q9 Type ℝ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q17 := (fun
                                                                           (q13 : ShelfModel.Sample → World → ℝ) (q14 : Rep q9 r q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ r _ q13
                                                                           (@Transfer.Prog.models_empty q9) q14 :); have q16 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ x => x = ρ.2) _ Menu _ q15
                                                                           (@Transfer.Prog.rep_readType q9 _ _ _ _ (@Transfer.Prog.models_push q9 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ _ _ _
                                                                           (@Transfer.Prog.models_empty q9) q12) (@Transfer.tr_std q9 Type Prop))) :); (Transfer.doneBase q9 _ q16 :) :); (Transfer.dischargeFixed _ _ Read _ _ q12 q17 :)
                                                                         have q34 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World)
                                                                           (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :); have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
                                                                           (fun i => ℝ) q2 (@Transfer.tr_std q1 Type ℝ) :); have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :); have q21 := (Transfer.Prog.models_push _
                                                                           (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q1) q4 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q21 (@Transfer.tr_std q1 Type Prop) :); have q33 := (fun (q5 : ShelfModel.Sample → World → ℝ)
                                                                           (q6 : Rep q1 r q5) => have q19 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ r _ q5 (@Transfer.Prog.models_empty q1) q6 :);
                                                                           have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ q19 :); have q23 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                           (fun ρ => ρ.1.2 → ρ.2) (Arr Read (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Read) (fixed Prop)) (single r) (fun i => ⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩)
                                                                           (fun i x => x = q5 i) q22 q20 :); have q32 := (fun (q7 : ShelfModel.Sample → World → ℝ) (q8 : Rep q1 g q7) => have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ρ.1.1.2) Read _ g _ q7 q23 q8 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read (fixed Prop) (single r) g) _ q24 :);
                                                                           have q26 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (single r) g) _ (fun i => q7 i = q5 i) (@Transfer.Prog.models_empty q1) q25 :);
                                                                           have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q26 :); have q28 := (Transfer.tr_iff (g ∈ single r) _ _ _ q27 (Transfer.tr_eq _ _ _ _ _ _ q8 q6) :);
                                                                           have q30 := (fun (q29 : ShelfModel.Sample) => @q0 (q5 q29) (q7 q29) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q28 q30) :) :);
                                                                           (Transfer.dischargeFixed _ _ Read _ _ q4 q32 :) :); (Transfer.dischargeFixed _ _ Read _ _ q4 q33 :)
                                                                         exact Transfer.doneClose _ _ q34); clear r g; intro r g); rfl

theorem offers_single {r : Read} {x : G.R}
    (e : master.eval r =ₐ[G.v] x.val)
    (h : Safe S G r) :
    Offers S (single r) x where
  safe g hg := by
    obtain rfl := mem_single.mp hg
    exact h
  le g hg := by obtain rfl := mem_single.mp hg; (set_option backward.isDefEq.respectTransparency false in
                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                 let q5 := master.eval g - Scale.R.val x
                                                 let q6 := max q5 0
                                                 let q7 := Tropic.Step.zero q4
                                                 let q8 := Tropic.Op.sub q4 q6 q7
                                                 let q9 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h =>
                                                   q8) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 q6 q5) fun h => q7)) }
                                                 have q10 := Tropic.spot_intro q4 q9 4 (Tropic.Op.sub q4 q6 q5) 11 rfl rfl
                                                 have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q4 q9 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q6 11 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
                                                 have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 3 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q9 5 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q6 11 rfl rfl)
                                                   (Tropic.Op.subRow q4 q6 q7)
                                                 have q13 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                 have q14 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q7)
                                                 have q15 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q9 5 q7 11 rfl rfl) q14
                                                 have q16 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q13) (Tropic.Pack.spot (Nat.pow 11 5)) q15
                                                 let q20 := Tropic.Step.two q4
                                                 have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) q5) (@Iff.refl _) e
                                                 have q25 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q4 q9 5 q7 11 rfl rfl) rfl
                                                 have q29 := Tropic.checked q4 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times
                                                   (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
                                                 have q44 := Tropic.spot_intro q4 q9 1 (Tropic.Step.one q4) 11 rfl rfl
                                                 have q47 := Tropic.checked q4 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                                 have q49 := fun (q1 : ¬AlmostLE (Scale.v G) (master.eval g) (Scale.R.val x)) => have q22 := (fun (q21 : ¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _
                                                   (@Iff.refl _) q21) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q31 := (fun (q19 : ¬Tropic.Cmp q4 q20 q6 q8) =>
                                                   have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q9 3 q8 11 rfl rfl) q19 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5)) q25
                                                   (Tropic.Pack.spot (Nat.pow 11 3)) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q9 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q12)) _ q27 :);
                                                   (Tropic.Lin.finish q4 q9 false q6 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q9 2 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                                   (Tropic.Pack.spot (Nat.pow 11 3)))) q28 0 q29 q24 :) :); have q33 := (fun (q18 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q6 q5)) => Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q31) q24 (Tropic.Op.maxComp q4 q5 q7 q18) :); have q34 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q33) :); have q39 := (fun
                                                   (q36 : Tropic.Good q4 true true q8) => have q37 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q4 q5 q7) q36 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q24 q37 :) :);
                                                   have q41 := (fun (q2 : ¬Tropic.Promo q4 true q8 q5) => have q17 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q9 0 q5 11 rfl rfl) q2 :); have q35 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q10 q34) :);
                                                   (Tropic.Lin.finish q4 q9 true q8 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q4 _ 3 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 5)))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q35) 0
                                                   (@Tropic.checked q4 q9 _ 11 rfl rfl) q39 :) :); have q42 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q41) :); have q43 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q31) q24 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q4 q9 2 q6 11 rfl rfl) (Classical.byContradiction q22)
                                                   (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q4 q9 _ _ (@Tropic.Mag.weak q4 q9 _ q20 q6 _
                                                   (Tropic.spot_intro q4 q9 2 q6 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q9 3 q8 11 rfl rfl) (Classical.byContradiction q31) q24 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q9 _ q20 q8 _
                                                   (Tropic.spot_intro q4 q9 3 q8 11 rfl rfl) q5 _ (Tropic.spot_intro q4 q9 0 q5 11 rfl rfl) q42 q43 (@Tropic.Mag.twoMark q4 _))) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q4 q9 0 q5 11 rfl rfl) _ _ q44 q23 (Tropic.Step.cmp_link _ q20 _ _ q42 q43) _ q46 q47 :); (Tropic.Mag.finish _ _ q48 :)
                                                 exact Classical.byContradiction q49)
  attain := ⟨r,mem_single.mpr rfl,e⟩

end Oracle

/-- Use a jointly internal family of readers giving the desired residues. -/
theorem Reward.of_eval (low : Low G) (r : I → Read)
    (e : ∀ i, master.eval (r i) =ₐ[G.v] (f i).val)
    (safe : ∀ᶠ ω in master.around, ∀ i, Guarded (ω.eval (r i)))
    (hr : IsInternal r) :
    Reward f := by
  obtain ⟨r,rfl⟩ := hr
  exact of_menus (hm := by (set_option backward.isDefEq.respectTransparency false in
                 have q66 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
                   have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q5 (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
                   have q64 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                   have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) q4 q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q63 := (fun
                   (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → World → ℝ) (q12 : Rep q10.stage r q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2
                   (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World)
                   (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Type World) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q14
                   (@Transfer.tr_std q10.stage Type ℝ) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i =>
                   World → ℝ) (@Transfer.Prog.models_empty q10.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q17 (@Transfer.tr_std q10.stage Type Prop) :);
                   have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Menu _ (fun i => (World → ℝ) → Prop) q13 q19 :);
                   have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q57 := (fun (q22 : Obj.El (Arr I Menu)) (q23 : Reidx q10.stage) (q24 : (i : ShelfModel.Sample) → q2 (q10.run
                   (q23.run i)) → (World → ℝ) → Prop) (q25 : Rep q23.stage q22 q24) => have q55 := (fun (q26 : Obj.El I) (q27 : Reidx q23.stage) (q28 : (i : ShelfModel.Sample) → q2 (q10.run (q23.run (q27.run i))))
                   (q29 : Rep q27.stage q26 q28) => have q39 := (fun (q30 : ShelfModel.Stage) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World)
                   (@Transfer.Prog.models_empty q30) (@Transfer.tr_std q30 Type World) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q31 (@Transfer.tr_std q30 Type ℝ) :);
                   have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q38 := (fun (q34 : ShelfModel.Sample → World → ℝ) (q35 : Rep q30 (ieval r q26) q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                   World → ℝ) Read _ (ieval r q26) _ q34 (@Transfer.Prog.models_empty q30) q35 :); have q37 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ x => x = ρ.2) _ Menu _ q36 (@Transfer.Prog.rep_readType q30 _ _ _ _
                   (@Transfer.Prog.models_push q30 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q30 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q30) q33) (@Transfer.tr_std q30 Type Prop))) :); (Transfer.doneBase q30 _ q37 :) :);
                   (Transfer.dischargeFixed _ _ Read _ _ q33 q38 :) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q10.run (q23.run (q27.run i))))
                   (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q23) q27) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World)
                   (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage Type World) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q41
                   (@Transfer.tr_std q27.stage Type ℝ) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i =>
                   World → ℝ) q40 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Read) _ r _ (fun i => q11 (q23.run (q27.run i))) q44 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q11 q12 q23) q27) :);
                   have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q26 _ q28 q45 q29 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Read r q26) _ q46 :); have q48 := (Transfer.Prog.models_push _
                   (fun ρ => World → ℝ) Read _ (ieval r q26) _ (fun i => q11 (q23.run (q27.run i)) (q28 i)) (@Transfer.Prog.models_empty q27.stage) q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q48 :);
                   have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Menu _ (fun i => (World → ℝ) → Prop) q40 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27.stage) q43) (@Transfer.tr_std _ Type Prop))) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Menu) _ q22 _
                   (fun i => q24 (q27.run i)) q50 (@Rep.reidx _ _ _ q22 q24 q25 q27) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q26 _ q28 q51 q29 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
                   (@ieval._proof_1 I Menu q22 q26) _ q52 :); (Transfer.tr_eq _ _ (single (ieval r q26)) (ieval q22 q26) _ _ q49 q53 :) :); (Transfer.tr_all _ _ (fun i => single (ieval r i) = ieval q22 i) (fun i i_1 => (fun x => x = q11
                   (q23.run i) i_1) = q24 i i_1) (Rep.reidx (Rep.reidx q3 q10) q23) q55 :) :); have q58 := (@Transfer.tr_ex q10.stage (Arr I Menu) (fun i => q2 (q10.run i) → (World → ℝ) → Prop) (fun g => ∀ (i : Obj.El I), single
                   (ieval r i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q10.run i)), (fun x => x = q11 i i_1) = g i_1) q21 q57 :); have q61 := (fun (q59 : ShelfModel.Sample) => @AutoInt.solve (q2 (q10.run q59)) ((World → ℝ) → Prop) (fun i x =>
                   x = q11 q59 i) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q58 q61) :) :); (Transfer.discharge _ _ (Arr I Read) _ _ q9 q63 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q64 :)
                 exact AutoInt.of_spec (Transfer.doneClose _ _ q66))) ⟨_,safe⟩ (fun i => single (r i))
    (fun i => offers_single (e i) ⟨(fun _ _ g => g i), fun n => (n low).elim⟩)

theorem Reward.res_eval (low : Low G) {r : I → Read}
    (m : ∀ i, G.Mod (master.eval (r i)))
    (safe : ∀ᶠ ω in master.around, ∀ i, Guarded (ω.eval (r i)))
    (hr : IsInternal r) :
    Reward (fun i => G.res (master.eval (r i))) :=
  .of_eval low r (fun i => Scale.res_approx (m i)) safe hr

theorem Global.reward (hf : Global f) : Reward f := by
  obtain ⟨r,h⟩ := hf
  refine Reward.of_menus (hm := by (set_option backward.isDefEq.respectTransparency false in
                         have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                           (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :);
                           have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q65 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℝ) (q9 : Rep q7.stage r q8) =>
                           have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                           have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage Type World) :);
                           have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q11 (@Transfer.tr_std q7.stage Type ℝ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           ρ.1.2 → ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q7.stage) q13 :);
                           have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q14 (@Transfer.tr_std q7.stage Type Prop) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Menu _ (fun i => (World → ℝ) → Prop) q10 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           ρ.1.2 → ρ.2) _ _ q17 :); have q59 := (fun (q19 : Obj.El (Arr I Menu)) (q20 : Reidx q7.stage) (q21 : (i : ShelfModel.Sample) → q2 (q7.run (q20.run i)) → (World → ℝ) → Prop) (q22 : Rep q20.stage q19 q21) =>
                           have q57 : (∀ (q23 : Obj.El I) (q24 : Reidx q20.stage) (q25 : (i : ShelfModel.Sample) → q2 (q7.run (q20.run (q24.run i)))), Rep q24.stage (α := fun (i : ShelfModel.Sample) => q2 (q7.run (q20.run
                             (q24.run i)))) q23 q25 → Transfer.Tr q24.stage (single (iconst Worlds (ieval r q23)) = ieval q19 q23) fun (i : ShelfModel.Sample) => Eq (α := (World → ℝ) → Prop) (fun (x : World → ℝ) => x = Sigma.snd (β := fun
                             (ρ : Unit) => World → ℝ) (Sigma.mk (β := fun (ρ : Unit) => World → ℝ) () fun (x : World) => q8 (q20.run (q24.run i)) (q25 i))) ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type) × (ρ.fst
                             (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst
                             (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun
                             (ρ : Unit) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun
                             (ρ : (_ : Unit) × Type u_1) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_1) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type u_1) () (q2 (q7.run (q20.run (q24.run i))))) ((World → ℝ) → Prop)) (q21
                             (q24.run i))) (q25 i) : (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun
                             (ρ : (_ : Unit) × Type u_1) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun
                             (ρ : (_ : Unit) × Type u_1) => Type)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type) × (ρ.fst
                             (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst
                             (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun
                             (ρ : Unit) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun
                             (ρ : (_ : Unit) × Type u_1) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_1) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type u_1) () (q2 (q7.run (q20.run (q24.run i))))) ((World → ℝ) → Prop)) (q21
                             (q24.run i))) (q25 i)).2)) := (fun (q23 : Obj.El I) (q24 : Reidx q20.stage) (q25 : (i : ShelfModel.Sample) → q2 (q7.run (q20.run (q24.run i)))) (q26 : Rep q24.stage q23 q25) => let q33 := (iconst Worlds
                           (ieval r q23) :); have q37 := (fun (q27 : ShelfModel.Stage) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q27)
                           (@Transfer.tr_std q27 Type World) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q28 (@Transfer.tr_std q27 Type ℝ) :);
                           have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q36 := (fun (q31 : ShelfModel.Sample → World → ℝ) (q32 : Rep q27 q33 q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                           World → ℝ) Read _ q33 _ q31 (@Transfer.Prog.models_empty q27) q32 :); have q35 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ x => x = ρ.2) _ Menu _ q34 (@Transfer.Prog.rep_readType q27 _ _ _ _
                           (@Transfer.Prog.models_push q27 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q27 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27) q30) (@Transfer.tr_std q27 Type Prop))) :);
                           (Transfer.doneBase q27 _ q35 :) :); (Transfer.dischargeFixed _ _ Read _ _ q30 q36 :) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q7.run
                           (q20.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q20) q24) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                           (fixed ℝ) _ (fun i => ℝ) q38 (@Transfer.tr_std q24.stage Type ℝ) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) _ r _ (fun i => q8 (q20.run (q24.run i))) q39 (Rep.reidx
                           (Rep.reidx q9 q20) q24) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q40 q26 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) r q23) _ q41 :);
                           have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std q24.stage Type World) :);
                           have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q43 (@Transfer.tr_std q24.stage Type ℝ) :); have q45 := (@Transfer.Prog.models_push q24.stage
                           ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                           (GermKit.U.standard Type) Transfer.Prog.empty Worlds) (fixed ℝ)) (ieval r q23) (fun i => ⟨⟨PUnit.unit, World⟩, ℝ⟩) (fun i => q8 (q20.run (q24.run i)) (q25 i)) q44 q42 :);
                           have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 (fixed ℝ) Worlds (ieval r q23)) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ q33 _ (fun i x => q8 (q20.run
                           (q24.run i)) (q25 i)) (@Transfer.Prog.models_empty q24.stage) q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type)
                           (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type)
                           (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q49 (@Transfer.tr_std q24.stage Type Prop) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :);
                           have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Menu _ (fun i => (World → ℝ) → Prop) q38 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                           (Arr I Menu) _ q19 _ (fun i => q21 (q24.run i)) q52 (@Rep.reidx _ _ _ q19 q21 q22 q24) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q53 q26 :);
                           have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Menu q19 q23) _ q54 :); (Transfer.tr_eq _ _ (single q33) (ieval q19 q23) _ _ q48 q55 :) :); (Transfer.tr_all _ _ (fun i => single (iconst Worlds
                           (ieval r i)) = ieval q19 i) (fun i i_1 => (fun x => x = fun x => q8 (q20.run i) i_1) = q21 i i_1) (Rep.reidx (Rep.reidx q3 q7) q20) q57 :) :); have q60 := (@Transfer.tr_ex q7.stage (Arr I Menu) (fun i => q2
                           (q7.run i) → (World → ℝ) → Prop) (fun g => ∀ (i : Obj.El I), single (iconst Worlds (ieval r i)) = ieval g i) (fun i g => ∀ (i_1 : q2 (q7.run i)), (fun x => x = fun x => q8 i i_1) = g i_1) q18 q59 :);
                           have q63 := (fun (q61 : ShelfModel.Sample) => @AutoInt.solve (q2 (q7.run q61)) ((World → ℝ) → Prop) (fun i x => x = fun x => q8 q61 i) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q60 q63) :) :);
                           (Transfer.discharge _ _ (Arr I (fixed ℝ)) _ _ q6 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q67 :)
                         exact AutoInt.of_spec (Transfer.doneClose _ _ q69))) Site.all (fun i => single (iconst _ (r i)))
    (fun i => offers_single (by simpa using h i) ⟨?_,by simp⟩)
  intro l ω _
  rw [Observer.eval_const]
  exact l.guarded (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := ieval r i
                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                       let q5 := Tropic.Step.one q4
                       have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (q2 - Scale.R.val (f i))) (@Iff.refl _) (h i)
                       let q8 := Tropic.Step.two q4
                       have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 2 (q2 - Scale.R.val
                         (f i)) 7 rfl rfl
                       have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 3 (Scale.R.val
                         (f i)) 7 rfl rfl
                       have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 1 q2 7 rfl rfl
                       have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q4 q2 (Scale.R.val (f i)))
                       have q13 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q12)
                       have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 0 q5 7 rfl rfl
                       have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                       have q27 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q14 : Tropic.Cmp q4 q8 q2 (Scale.R.val (f i))) => have q15 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q10 q5 _
                         (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) (@Scale.R.mod G _) (@Tropic.Step.cmp_link q4 q8 q2 _ q14 (@Tropic.Step.cmp_z q4 _ q2 q5 q1)) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q10 q14
                         (@Tropic.Step.cmp_z q4 _ q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q11 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q15
                         (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q16 :) :); have q20 := (fun (q7 : ¬Tropic.Cmp q4 q8 q2 (q2 - Scale.R.val (f i))) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
                         (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q17) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q7) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _
                         (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20)
                         (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :); have q23 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q9 _ _ q22 q6 q21 :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q9
                         (Classical.byContradiction q20) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q11 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q24 q25 :);
                         (Tropic.Mag.finish _ _ q26 :)
                       exact Classical.byContradiction q27))

theorem Reward.const (x : G.R) : Reward (fun _ : I => x) :=
  (Global.const x).reward

theorem Legal.reward [Testable I] (hf : Legal f) : Reward f :=
  hf.global.reward

end OAI.NumberTheory.RankCircuits.NSA
