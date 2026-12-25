-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.SpliceProd

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

section
variable {I : NSA.Obj.{0}} {G : Scale} [G.Small I]

open IPred

def restrictPredicate (q p : IPred I) : IPred I :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) × ((delta% (delta% ρ.1).2) → Prop)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Prop) (fun ρ i => (delta% (delta% ρ.1).2) i ∧ (delta% ρ.2) i)
    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → Prop) (IPred I)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q) p) (IPred I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have qq26 := fun (qq1 : ShelfModel.Stage) => have qq24 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ qq2
         (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq4 (@Transfer.tr_std qq1 Type Prop) :);
         have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq23 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → qq2 (qq7.run i) → Prop) (qq9 : Rep qq7.stage q qq8) =>
         have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq7.run i)) (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx qq3 qq7) :); have qq11 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq10 (@Transfer.tr_std qq7.stage Type Prop) :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq11 :); have qq22 := (fun
         (qq13 : Reidx qq7.stage) (qq14 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq13.run i)) → Prop) (qq15 : Rep qq13.stage p qq14) => have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2
         (qq7.run (qq13.run i))) (@Transfer.Prog.models_empty qq13.stage) (Rep.reidx (Rep.reidx qq3 qq7) qq13) :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq8 (qq13.run i)) qq16
         (Rep.reidx qq9 qq13) :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ p _ qq14 qq17 qq15 :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
         (fun i => Prop) qq16 (@Transfer.tr_std qq13.stage Type Prop) :); have qq20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq19 :); have qq21 := (@Transfer.Prog.fits qq13.stage
         ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred I)
         (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q) p) (IPred I) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq7.run
         (qq13.run i))⟩, qq8 (qq13.run i)⟩, qq14 i⟩) qq18 qq20 :); (Transfer.doneBase qq13.stage _ qq21 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq12 qq22 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq6 qq23 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq24 :)
       exact Transfer.doneClose _ _ qq26))

theorem telescope_to (q : IPred I) (μ : IPred I → G.R)
    (h : ∀ p i, i ∉ p → μ (plus i p) ≤ μ p)
    (hm : Legal μ) :
    μ q ≤ μ emptyP := by
  have := G.small_hFinite I
  have left : restrictPredicate q fullP = q := by (suffices qqq0 : ∀ {I : Type} (q : I → Prop), (fun i => q i ∧ (fun x => True) i) = q from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      let qq4 := GermKit.U.standard Type
                                                      let qq31 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty I) q
                                                      have qq37 := fun (qq11 : ShelfModel.Stage) => have qq35 := (fun (qq12 : ShelfModel.Sample → Type) (qq13 : Rep qq11 I qq12) => have qq14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Type) qq4 _ I _ qq12 (@Transfer.Prog.models_empty qq11) qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (fixed Prop) _ (fun i => Prop) qq14
                                                        (@Transfer.tr_std qq11 Type Prop) :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq15 :); have qq34 := (fun (qq17 : Reidx qq11)
                                                        (qq18 : (i : ShelfModel.Sample) → qq12 (qq17.run i) → Prop) (qq19 : Rep qq17.stage q qq18) => have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq12
                                                        (qq17.run i)) (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx qq13 qq17) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (fixed Prop) _ (fun i => Prop) qq20
                                                        (@Transfer.tr_std qq17.stage Type Prop) :); have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq21 :); have qq33 := (fun (qq23 : Reidx qq17.stage)
                                                        (qq24 : (i : ShelfModel.Sample) → qq12 (qq17.run (qq23.run i)) → Prop) (qq25 : Rep qq23.stage (I := IPred I) (α := fun (i : ShelfModel.Sample) => qq12 (qq17.run
                                                        (qq23.run i)) → Prop) fullP qq24) => have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq12 (qq17.run (qq23.run i)))
                                                        (@Transfer.Prog.models_empty qq23.stage) (Rep.reidx (Rep.reidx qq13 qq17) qq23) :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq18
                                                        (qq23.run i)) qq26 (Rep.reidx qq19 qq23) :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ fullP _ qq24 qq27 qq25 :);
                                                        have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (fixed Prop) _ (fun i => Prop) qq26 (@Transfer.tr_std qq23.stage Type Prop) :);
                                                        have qq30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq29 :); have qq32 := (@Transfer.Prog.fits qq23.stage
                                                        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) (Transfer.Prog.push
                                                        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred I) qq31 fullP) (IPred I) (fun i => ⟨⟨⟨PUnit.unit, qq12 (qq17.run (qq23.run i))⟩, qq18
                                                        (qq23.run i)⟩, qq24 i⟩) qq28 qq30 :); (Transfer.doneBase qq23.stage _ qq32 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq22 qq33 :) :); (Transfer.discharge _ _
                                                        (IPred I) _ _ qq16 qq34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq11 (Type 1) Type) qq35 :)
                                                      have qq50 := fun (qq1 : ShelfModel.Stage) => have qq48 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Type) qq4 _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (fixed Prop) _ (fun i => Prop) qq5
                                                        (@Transfer.tr_std qq1 Type Prop) :); have qq7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq6 :); have qq47 := (fun (qq8 : Reidx qq1)
                                                        (qq9 : (i : ShelfModel.Sample) → qq2 (qq8.run i) → Prop) (qq10 : Rep qq8.stage q qq9) => have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq8.run i))
                                                        (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8) :); have qq39 := (Transfer.Prog.rep_read _ _ _ _ _ (@fullP._proof_1 I) _ qq38 :); have qq40 := (Transfer.Prog.models_push _
                                                        (fun ρ => ρ.2 → Prop) (IPred I) _ q _ qq9 qq38 qq10 :); have qq41 := (@Transfer.Prog.models_push qq8.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop)
                                                        (IPred I) qq31 fullP (fun i => ⟨⟨PUnit.unit, qq2 (qq8.run i)⟩, qq9 i⟩) (fun i x => True) qq40 qq39 :); have qq42 := (Transfer.Prog.rep_read _ _ _ _ _
                                                        (Transfer.doneClose _ _ qq37) _ qq41 :); have qq43 := (Transfer.tr_eq _ _ (restrictPredicate q fullP) _ _ _ qq42 qq10 :); have qq45 := (fun (qq44 : ShelfModel.Sample) => @qqq0 (qq2
                                                        (qq8.run qq44)) (qq9 qq44) :); (Transfer.doneBase qq8.stage _ (Transfer.finish _ _ qq43 qq45) :) :); (Transfer.discharge _ _ (IPred I) _ _ qq7 qq47 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq48 :)
                                                      exact Transfer.doneClose _ _ qq50); rename_i qqc0; clear I qqc0 telescope_to q μ h hm this; intro I q); simp
  have right : restrictPredicate q emptyP = emptyP := by (suffices qqq0 : ∀ {I : Type} (q : I → Prop), (fun i => q i ∧ (fun x => False) i) = fun x => False from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             let qq4 := GermKit.U.standard Type
                                                             let qq31 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty I) q
                                                             have qq37 := fun (qq11 : ShelfModel.Stage) => have qq35 := (fun (qq12 : ShelfModel.Sample → Type) (qq13 : Rep qq11 I qq12) => have qq14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                               Type) qq4 _ I _ qq12 (@Transfer.Prog.models_empty qq11) qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (fixed Prop) _ (fun i => Prop) qq14
                                                               (@Transfer.tr_std qq11 Type Prop) :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq15 :); have qq34 := (fun (qq17 : Reidx qq11)
                                                               (qq18 : (i : ShelfModel.Sample) → qq12 (qq17.run i) → Prop) (qq19 : Rep qq17.stage q qq18) => have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq12
                                                               (qq17.run i)) (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx qq13 qq17) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (fixed Prop) _ (fun i =>
                                                               Prop) qq20 (@Transfer.tr_std qq17.stage Type Prop) :); have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq21 :); have qq33 := (fun (qq23 : Reidx qq17.stage)
                                                               (qq24 : (i : ShelfModel.Sample) → qq12 (qq17.run (qq23.run i)) → Prop) (qq25 : Rep qq23.stage (I := IPred I) (α := fun (i : ShelfModel.Sample) => qq12 (qq17.run
                                                               (qq23.run i)) → Prop) emptyP qq24) => have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq12 (qq17.run (qq23.run i)))
                                                               (@Transfer.Prog.models_empty qq23.stage) (Rep.reidx (Rep.reidx qq13 qq17) qq23) :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i =>
                                                               qq18 (qq23.run i)) qq26 (Rep.reidx qq19 qq23) :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ emptyP _ qq24 qq27 qq25 :);
                                                               have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (fixed Prop) _ (fun i => Prop) qq26 (@Transfer.tr_std qq23.stage Type Prop) :);
                                                               have qq30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq29 :); have qq32 := (@Transfer.Prog.fits qq23.stage
                                                               ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) (Transfer.Prog.push
                                                               ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred I) qq31 emptyP) (IPred I) (fun i => ⟨⟨⟨PUnit.unit, qq12 (qq17.run (qq23.run i))⟩, qq18
                                                               (qq23.run i)⟩, qq24 i⟩) qq28 qq30 :); (Transfer.doneBase qq23.stage _ qq32 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq22 qq33 :) :); (Transfer.discharge _ _
                                                               (IPred I) _ _ qq16 qq34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq11 (Type 1) Type) qq35 :)
                                                             have qq50 := fun (qq1 : ShelfModel.Stage) => have qq48 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                               Type) qq4 _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (fixed Prop) _ (fun i => Prop) qq5
                                                               (@Transfer.tr_std qq1 Type Prop) :); have qq7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq6 :); have qq47 := (fun (qq8 : Reidx qq1)
                                                               (qq9 : (i : ShelfModel.Sample) → qq2 (qq8.run i) → Prop) (qq10 : Rep qq8.stage q qq9) => have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2
                                                               (qq8.run i)) (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8) :); have qq39 := (Transfer.Prog.rep_read _ _ _ _ _ (@emptyP._proof_1 I) _ qq38 :);
                                                               have qq40 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ qq9 qq38 qq10 :); have qq41 := (@Transfer.Prog.models_push qq8.stage
                                                               ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred I) qq31 emptyP (fun i => ⟨⟨PUnit.unit, qq2 (qq8.run i)⟩, qq9 i⟩) (fun i x => False) qq40 qq39 :);
                                                               have qq42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq37) _ qq41 :); have qq43 := (Transfer.tr_eq _ _ (restrictPredicate q emptyP) emptyP _ _ qq42 qq39 :);
                                                               have qq45 := (fun (qq44 : ShelfModel.Sample) => @qqq0 (qq2 (qq8.run qq44)) (qq9 qq44) :); (Transfer.doneBase qq8.stage _ (Transfer.finish _ _ qq43 qq45) :) :);
                                                               (Transfer.discharge _ _ (IPred I) _ _ qq7 qq47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq48 :)
                                                             exact Transfer.doneClose _ _ qq50); rename_i qqc0; clear I qqc0 telescope_to q μ h hm this left; intro I q); simp
  conv_lhs => rw [← left]
  rw [← right]
  refine ipred_telescope (hμ := by exact fun I_1 => plot_fun fun J r x a => Plot.app (hm J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i)
    (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) q) J) ‹Plot x›))) (fun p => μ (restrictPredicate q p)) ?_
  intro p i hi
  have : restrictPredicate q (plus i p) = restrictPredicate q p ∨
      restrictPredicate q (plus i p) = plus i (restrictPredicate q p) := by
    (suffices qqq0 : ∀ {I : Type} (q : I → Prop) (i : I) (p : I → Prop), ((fun i_1 => q i_1 ∧ (fun j => j = i ∨ p j) i_1) = fun i => q i ∧ p i) ∨ (fun i_1 => q i_1 ∧ (fun j => j = i ∨ p j) i_1) = fun j => j = i ∨ (fun i => q i ∧ p i) j from
       (by
        set_option backward.isDefEq.respectTransparency false in
        let qq4 := GermKit.U.standard Type
        let qq6 := fixed Prop
        let qq36 := plus i p
        let qq42 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty I) q
        have qq48 := fun (qq21 : ShelfModel.Stage) => have qq46 := (fun (qq22 : ShelfModel.Sample → Type) (qq23 : Rep qq21 I qq22) => have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ qq22
          (@Transfer.Prog.models_empty qq21) qq23 :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => Prop) qq24 (@Transfer.tr_std qq21 Type Prop) :); have qq26 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ qq25 :); have qq45 := (fun (qq27 : Reidx qq21) (qq28 : (i : ShelfModel.Sample) → qq22 (qq27.run i) → Prop) (qq29 : Rep qq27.stage q qq28) => have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _
          (fun i => qq22 (qq27.run i)) (@Transfer.Prog.models_empty qq27.stage) (Rep.reidx qq23 qq27) :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => Prop) qq30 (@Transfer.tr_std qq27.stage Type Prop) :);
          have qq32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq31 :); have qq44 := (fun (qq33 : Reidx qq27.stage) (qq34 : (i : ShelfModel.Sample) → qq22 (qq27.run (qq33.run i)) → Prop) (qq35 : Rep qq33.stage qq36 qq34) =>
          have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq22 (qq27.run (qq33.run i))) (@Transfer.Prog.models_empty qq33.stage) (Rep.reidx (Rep.reidx qq23 qq27) qq33) :);
          have qq38 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq28 (qq33.run i)) qq37 (Rep.reidx qq29 qq33) :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop)
          (IPred I) _ qq36 _ qq34 qq38 qq35 :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => Prop) qq37 (@Transfer.tr_std qq33.stage Type Prop) :); have qq41 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ qq40 :); have qq43 := (@Transfer.Prog.fits qq33.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred I) qq42 qq36) (IPred I) (fun i => ⟨⟨⟨PUnit.unit, qq22 (qq27.run (qq33.run i))⟩, qq28 (qq33.run i)⟩, qq34 i⟩) qq39 qq41 :);
          (Transfer.doneBase qq33.stage _ qq43 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq32 qq44 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq26 qq45 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq21 (Type 1) Type) qq46 :)
        have qq82 := fun (qq57 : ShelfModel.Stage) => have qq80 := (fun (qq58 : ShelfModel.Sample → Type) (qq59 : Rep qq57 I qq58) => have qq60 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ qq58
          (@Transfer.Prog.models_empty qq57) qq59 :); have qq61 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => Prop) qq60 (@Transfer.tr_std qq57 Type Prop) :); have qq62 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ qq61 :); have qq79 := (fun (qq63 : Reidx qq57) (qq64 : (i : ShelfModel.Sample) → qq58 (qq63.run i) → Prop) (qq65 : Rep qq63.stage q qq64) => have qq66 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _
          (fun i => qq58 (qq63.run i)) (@Transfer.Prog.models_empty qq63.stage) (Rep.reidx qq59 qq63) :); have qq67 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => Prop) qq66 (@Transfer.tr_std qq63.stage Type Prop) :);
          have qq68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq67 :); have qq78 := (fun (qq69 : Reidx qq63.stage) (qq70 : (i : ShelfModel.Sample) → qq58 (qq63.run (qq69.run i)) → Prop) (qq71 : Rep qq69.stage p qq70) =>
          have qq72 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq58 (qq63.run (qq69.run i))) (@Transfer.Prog.models_empty qq69.stage) (Rep.reidx (Rep.reidx qq59 qq63) qq69) :);
          have qq73 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq64 (qq69.run i)) qq72 (Rep.reidx qq65 qq69) :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop)
          (IPred I) _ p _ qq70 qq73 qq71 :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => Prop) qq72 (@Transfer.tr_std qq69.stage Type Prop) :); have qq76 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ qq75 :); have qq77 := (@Transfer.Prog.fits qq69.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred I) qq42 p) (IPred I) (fun i => ⟨⟨⟨PUnit.unit, qq58 (qq63.run (qq69.run i))⟩, qq64 (qq69.run i)⟩, qq70 i⟩) qq74 qq76 :);
          (Transfer.doneBase qq69.stage _ qq77 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq68 qq78 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq62 qq79 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq57 (Type 1) Type) qq80 :)
        have qq97 := fun (qq1 : ShelfModel.Stage) => have qq95 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => Prop) qq5 (@Transfer.tr_std qq1 Type Prop) :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ qq7 :); have qq94 := (fun (qq9 : Reidx qq1) (qq10 : (i : ShelfModel.Sample) → qq2 (qq9.run i) → Prop) (qq11 : Rep qq9.stage q qq10) => have qq92 := (fun (qq12 : Reidx qq9.stage)
          (qq13 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq12.run i))) (qq14 : Rep qq12.stage i qq13) => have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq9.run (qq12.run i)))
          (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx (Rep.reidx qq3 qq9) qq12) :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => Prop) qq15 (@Transfer.tr_std qq12.stage Type Prop) :);
          have qq17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq16 :); have qq91 := (fun (qq18 : Reidx qq12.stage) (qq19 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq12.run (qq18.run i))) → Prop)
          (qq20 : Rep qq18.stage p qq19) => have qq49 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq9) qq12) qq18 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq9.run (qq12.run (qq18.run i))))
          (@Transfer.Prog.models_empty qq18.stage) qq49 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ (fun i => qq13 (qq18.run i)) qq50 (Rep.reidx qq14 qq18) :); have qq52 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → Prop) (IPred I) _ p _ qq19 qq51 qq20 :); have qq53 := (Transfer.Prog.rep_read _ _ _ _ _ (@plus._proof_1 I i p) _ qq52 :); have qq54 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq10
          (qq12.run (qq18.run i))) qq50 (Rep.reidx (Rep.reidx qq11 qq12) qq18) :); have qq55 := (@Transfer.Prog.models_push qq18.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred I) qq42 qq36 (fun i =>
          ⟨⟨PUnit.unit, qq2 (qq9.run (qq12.run (qq18.run i)))⟩, qq10 (qq12.run (qq18.run i))⟩) (fun i j => j = qq13 (qq18.run i) ∨ qq19 i j) qq54 qq53 :); have qq56 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ qq48) _ qq55 :); have qq83 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq82) _ (@Transfer.Prog.models_push _ _ _ _ qq42 p _ qq19 qq54 qq20) :); have qq84 := (Transfer.tr_eq _ _
          (restrictPredicate q qq36) (restrictPredicate q p) _ _ qq56 qq83 :); have qq85 := (Transfer.Prog.rep_read _ _ _ _ _ (@plus._proof_1 I i (restrictPredicate q p)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ qq51 qq83) :);
          have qq86 := (Transfer.tr_eq _ _ (restrictPredicate q qq36) (plus i (restrictPredicate q p)) _ _ qq56 qq85 :); have qq89 := (fun (qq87 : ShelfModel.Sample) => @qqq0 (qq2 (qq9.run (qq12.run (qq18.run qq87)))) (qq10 (qq12.run
          (qq18.run qq87))) (qq13 (qq18.run qq87)) (qq19 qq87) :); have qq90 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ qq84 qq86) qq89 :); (Transfer.doneBase qq18.stage _ qq90 :) :); (Transfer.discharge _ _
          (IPred I) _ _ qq17 qq91 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx qq3 qq9) qq92 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq8 qq94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq95 :)
        exact Transfer.doneClose _ _ qq97); rename_i qqc0; clear I qqc0 telescope_to q μ h hm this left right p i hi; intro I q i p)
    by_cases s : q i
    · right; ext; grind
    · left; ext; grind
  rcases this with e|e
  · exact le_of_eq (congrArg μ e)
  · rw [e]
    exact h _ _ (by (suffices qqq0 : ∀ {I : Type} (p : I → Prop) (i : I), ¬p i → ∀ (q : I → Prop), ¬(fun i => q i ∧ p i) i from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let qq4 := GermKit.U.standard Type
                        let qq6 := fixed Prop
                        let qq31 := restrictPredicate q p
                        have qq57 := fun (qq32 : ShelfModel.Stage) => have qq55 := (fun (qq33 : ShelfModel.Sample → Type) (qq34 : Rep qq32 I qq33) => have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ qq33
                          (@Transfer.Prog.models_empty qq32) qq34 :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => Prop) qq35 (@Transfer.tr_std qq32 Type Prop) :);
                          have qq37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq36 :); have qq54 := (fun (qq38 : Reidx qq32) (qq39 : (i : ShelfModel.Sample) → qq33 (qq38.run i) → Prop) (qq40 : Rep qq38.stage q qq39) =>
                          have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq33 (qq38.run i)) (@Transfer.Prog.models_empty qq38.stage) (Rep.reidx qq34 qq38) :); have qq42 := (Transfer.Prog.models_push _
                          (fun ρ => Type) qq4 _ qq6 _ (fun i => Prop) qq41 (@Transfer.tr_std qq38.stage Type Prop) :); have qq43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq42 :); have qq53 := (fun
                          (qq44 : Reidx qq38.stage) (qq45 : (i : ShelfModel.Sample) → qq33 (qq38.run (qq44.run i)) → Prop) (qq46 : Rep qq44.stage p qq45) => have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq33
                          (qq38.run (qq44.run i))) (@Transfer.Prog.models_empty qq44.stage) (Rep.reidx (Rep.reidx qq34 qq38) qq44) :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq39
                          (qq44.run i)) qq47 (Rep.reidx qq40 qq44) :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ p _ qq45 qq48 qq46 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ =>
                          Type) qq4 _ qq6 _ (fun i => Prop) qq47 (@Transfer.tr_std qq44.stage Type Prop) :); have qq51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq50 :); have qq52 := (@Transfer.Prog.fits qq44.stage
                          ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop)
                          (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty I) q) p) (IPred I) (fun i => ⟨⟨⟨PUnit.unit, qq33
                          (qq38.run (qq44.run i))⟩, qq39 (qq44.run i)⟩, qq45 i⟩) qq49 qq51 :); (Transfer.doneBase qq44.stage _ qq52 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq43 qq53 :) :); (Transfer.discharge _ _
                          (IPred I) _ _ qq37 qq54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq32 (Type 1) Type) qq55 :)
                        have qq80 := fun (qq1 : ShelfModel.Stage) => have qq78 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ qq2
                          (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => Prop) qq5 (@Transfer.tr_std qq1 Type Prop) :); have qq8 := (Transfer.Prog.rep_readType _
                          (fun ρ => ρ.1.2 → ρ.2) _ _ qq7 :); have qq77 := (fun (qq9 : Reidx qq1) (qq10 : (i : ShelfModel.Sample) → qq2 (qq9.run i) → Prop) (qq11 : Rep qq9.stage p qq10) => have qq75 := (fun (qq12 : Reidx qq9.stage)
                          (qq13 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq12.run i))) (qq14 : Rep qq12.stage i qq13) => have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq9.run (qq12.run i)))
                          (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx (Rep.reidx qq3 qq9) qq12) :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => Prop) qq15
                          (@Transfer.tr_std qq12.stage Type Prop) :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qq6) _ p _ (fun i => qq10 (qq12.run i)) qq16 (Rep.reidx qq11 qq12) :);
                          have qq18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ qq13 qq17 qq14 :); have qq19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq6 p i) _ qq18 :);
                          have qq20 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq6 _ (ieval p i) _ (fun i => qq10 (qq12.run i) (qq13 i)) (@Transfer.Prog.models_empty qq12.stage) qq19 :); have qq21 := (Transfer.Prog.tr_readProp _
                          (fun ρ => ρ.2) _ _ qq20 :); have qq73 := (fun (qq22 : Reidx qq12.stage) (qq23 : ∀ (i : ShelfModel.Sample), ¬qq10 (qq12.run (qq22.run i)) (qq13 (qq22.run i))) => have qq24 := (Rep.reidx (Rep.reidx
                          (Rep.reidx qq3 qq9) qq12) qq22 :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq9.run (qq12.run (qq22.run i)))) (@Transfer.Prog.models_empty qq22.stage) qq24 :);
                          have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _ (fun i => Prop) qq25 (@Transfer.tr_std qq22.stage Type Prop) :); have qq27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq26 :);
                          have qq72 := (fun (qq28 : Reidx qq22.stage) (qq29 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq12.run (qq22.run (qq28.run i)))) → Prop) (qq30 : Rep qq28.stage q qq29) => have qq58 := (Transfer.Prog.models_push _
                          (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq9.run (qq12.run (qq22.run (qq28.run i))))) (@Transfer.Prog.models_empty qq28.stage) (Rep.reidx qq24 qq28) :); have qq59 := (Transfer.Prog.models_push _ (fun ρ =>
                          ρ.2 → Prop) (IPred I) _ q _ qq29 qq58 qq30 :); have qq60 := (Rep.reidx (Rep.reidx (Rep.reidx qq11 qq12) qq22) qq28 :); have qq61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ p _ (fun i =>
                          qq10 (qq12.run (qq22.run (qq28.run i)))) qq59 qq60 :); have qq62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq57) _ qq61 :); have qq63 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq6 _
                          (fun i => Prop) qq58 (@Transfer.tr_std qq28.stage Type Prop) :); have qq64 := (@Transfer.Prog.models_push qq28.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I qq6) (Transfer.Prog.push
                          ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty I) qq6) qq31 (fun i => ⟨⟨PUnit.unit, qq2 (qq9.run (qq12.run (qq22.run (qq28.run i))))⟩, Prop⟩)
                          (fun i i_1 => qq29 i i_1 ∧ qq10 (qq12.run (qq22.run (qq28.run i))) i_1) qq63 qq62 :); have qq65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => qq13 (qq22.run (qq28.run i))) qq64 (Rep.reidx
                          (Rep.reidx qq14 qq22) qq28) :); have qq66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq6 qq31 i) _ qq65 :); have qq67 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq6 _ (ieval qq31 i) _ (fun i =>
                          qq29 i (qq13 (qq22.run (qq28.run i))) ∧ qq10 (qq12.run (qq22.run (qq28.run i))) (qq13 (qq22.run (qq28.run i)))) (@Transfer.Prog.models_empty qq28.stage) qq66 :); have qq68 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                          ρ.2) _ _ qq67 :); have qq70 := (fun (qq69 : ShelfModel.Sample) => qqq0 _ _ (qq23 (qq28.run qq69)) (qq29 qq69) :); have qq71 := (Transfer.finish _ _ (Transfer.tr_not (i ∈ qq31) _ qq68) qq70 :);
                          (Transfer.doneBase qq28.stage _ qq71 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq27 qq72 :) :); (Transfer.dischargeProof _ _ _ hi _ (Transfer.tr_not (i ∈ p) _ qq21) qq73 :) :); (Transfer.discharge _ _ _ _ _
                          (Rep.reidx qq3 qq9) qq75 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq8 qq77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq78 :)
                        exact Transfer.doneClose _ _ qq80); rename_i qqc0; clear I qqc0 telescope_to q μ h hm this left right p i hi e; intro I p i hi q); simp [hi])

open Zone

/-- Generalizing OAI.NumberTheory.RankCircuits.HX.Codiag by adapting its proof. -/
theorem image_subtotal_le {K : Sig G} {C : HX G K} {A : K.Wire} (U : C.Zone A)
    (q : IPred I) :
    (pi (fun _ : I => U)).image (Knobs.subtotal A q) ≤ U := by
  have := G.small_hFinite I
  let P := pi (fun _ : I => U)
  let Z (p : IPred I) := U ⊔ P.image (Knobs.subtotal A p)
  have step (p : IPred I) (i : I) (hi : i ∉ p) : Z (IPred.plus i p) ≤ Z p := by
    apply sup_le le_sup_left
    rw [image_le_iff]
    intro x hx
    rw [Knobs.Coherent.subtotal_plus A hi, act_add_map, Pin.act_eval]
    exact mem_sup.mpr ⟨_,eval_mem hx i,_,act_mem_image _ hx,rfl⟩
  have bot : Z IPred.emptyP ≤ U := by
    apply sup_le le_rfl
    rw [image_le_iff]
    simp
  have eq : U = Z q := by
    apply eq_of_le_of_dim_ge le_sup_left
    exact (telescope_to (hm := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_dim J) (legal_auto A J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto (Knobs.prod A A) J)) (legal_auto A J))
      (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J) (legal_auto A J)) (legal_auto A J)) (legal_auto U J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto (Knobs.pi fun x => A) J)) (legal_auto A J))
      (legal_auto P J)) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_subtotal J) (legal_auto I J)) (plot_proof fun i => K.arity)) (legal_auto A J)) ‹Plot x›)))) (legal_auto (Knobs.add A) J))) q (fun p => (Z p).dim)
      (fun p i hi => dim_mono (step p i hi))).trans (dim_mono bot)
  exact le_trans (b := Z q) le_sup_right eq.ge

end

namespace Cable

variable {r : Reel} {a b c : Cable r} {I : NSA.Obj.{0}}

/-- Arrow admissibility at both ends. -/
def Takes (a b : Cable r) (f : r.K.Arr a.w b.w) : Prop :=
  ∀ Z : r.C.Zone r.tape.wire, Z = r.tape.num ∨ Z = r.tape.den →
    ∀ x : r.C.Pin ⊤ a.w, x ∈ₕ a.edge Z → r.C.act f x ∈ₕ b.edge Z

def taking (a b : Cable r) : AddSubgroup (r.K.Arr a.w b.w) where
  carrier := { f | Takes a b f }
  zero_mem' := by intro Z h x hx; simp
  add_mem' {f g} hf hg Z h x hx := by
    rw [HX.act_add_map]
    exact Zone.add_mem _ (hf Z h x hx) (hg Z h x hx)
  neg_mem' {f} hf Z h x hx := by
    simpa using (hf Z h x hx)

abbrev Link (a b : Cable r) : Type := taking a b

def baseMap (f : Link a b) : r.K.Arr a.w b.w := f.1

theorem baseTakes (f : Link a b) : Takes a b (baseMap f) := f.2

theorem byBase {f g : Link a b} (e : baseMap f = baseMap g) :
    f = g := Subtype.ext e

theorem legal_base : Legal (@baseMap r) := by unfold baseMap; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => plot_val ‹Plot x_2›

theorem plotLink {P : Probe} {a b : P → Cable r} {f : ∀ p, Link (a p) (b p)}
    (h : Plot (fun p => baseMap (f p))) : Plot f := h

def clasp (a b : Cable r) (f : r.K.Arr a.w b.w) (h : Takes a b f) : Link a b := ⟨f,h⟩

theorem legal_clasp : Legal (@clasp r) := by unfold clasp; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => plot_subtype_mk (Plot.app
  (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))

def id (a : Cable r) : Link a a :=
  clasp _ _ (Knobs.id _) (by intro Z h x hx; simpa)

def comp (g : Link b c) (f : Link a b) : Link a c :=
  clasp _ _ ((baseMap g).comp (baseMap f)) (by
    intro Z h x hx; rw [HX.act_comp]; exact baseTakes g Z h _ (baseTakes f Z h x hx))

theorem prod_w (a b : Cable r) : (prod a b).w = Knobs.prod a.w b.w := rfl
theorem pi_w (c : I → Cable r) : (pi c).w = Knobs.pi (fun i => (c i).w) := rfl

def pair (f : Link c a) (g : Link c b) : Link c (prod a b) :=
  clasp _ _ ((baseMap f).pair (baseMap g)) (by
    intro Z h x hx
    rw [prod_edge]
    dsimp only [prod_w]
    simpa using And.intro (baseTakes f Z h x hx) (baseTakes g Z h x hx))

def fst (a b : Cable r) : Link (prod a b) a :=
  clasp _ _ (Knobs.fst a.w b.w) (by intro Z h x hx; rw [prod_edge] at hx; exact (Zone.mem_prod.mp hx).1)

def snd (a b : Cable r) : Link (prod a b) b :=
  clasp _ _ (Knobs.snd a.w b.w) (by intro Z h x hx; rw [prod_edge] at hx; exact (Zone.mem_prod.mp hx).2)

def inl (a b : Cable r) : Link a (prod a b) :=
  clasp _ _ (Knobs.inl a.w b.w) (by intro Z h x hx; rw [prod_edge]; dsimp only [prod_w]; simpa)
def inr (a b : Cable r) : Link b (prod a b) :=
  clasp _ _ (Knobs.inr a.w b.w) (by intro Z h x hx; rw [prod_edge]; dsimp only [prod_w]; simpa)

open Classical in
def touch (a b : Cable r) (f : r.K.Arr a.w b.w) : Link a b :=
  if h : Takes a b f then clasp a b f h else 0

theorem touch_map {f} (h : Takes a b f) : baseMap (touch a b f) = f := by
  rw [touch,dif_pos h]; rfl

variable {A : I → Cable r}

def tuple (f : ∀ i, Link a (A i)) : Link a (pi A) :=
  touch _ _ (Knobs.tuple (fun i => baseMap (f i)))

def eval (A : I → Cable r) (i : I) : Link (pi A) (A i) :=
  touch _ _ (Knobs.eval (fun i => (A i).w) i)

def single (A : I → Cable r) (i : I) : Link (A i) (pi A) :=
  touch _ _ (Knobs.single (fun i => (A i).w) i)

def diag (I : NSA.Obj.{0}) (a : Cable r) : Link a (pi (fun _ : I => a)) :=
  touch _ _ (Knobs.diag I _)

def subtotal (a : Cable r) (p : IPred I) : Link (pi (fun _ : I => a)) a :=
  touch _ _ (Knobs.subtotal a.w p)

variable [r.L.Small I]

theorem tuple_map {f : ∀ i, Link a (A i)} (hA : Legal A) (hf : Legal f) :
    baseMap (tuple f) = Knobs.tuple (fun i => baseMap (f i)) := by
  refine touch_map ?_
  intro Z h x hx
  rw [pi_edge _ hA]
  dsimp only [pi_w]
  rw [Zone.mem_pi (hW := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (legal_w J) (Plot.app (hA J) ‹Plot x›))
    (hU := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (legal_edge J) (Plot.app (hA J) ‹Plot x›)) (legal_auto Z J))]
  intro i
  rw [Pin.eval_act_tuple (hW := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (legal_w J) (Plot.app (hA J) ‹Plot x›))
    (hf := by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (legal_base J) (legal_auto a J)) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›))]
  exact baseTakes (f i) Z h x hx

theorem eval_map (hA : Legal A) (i : I) :
    baseMap (eval A i) = Knobs.eval (fun i => (A i).w) i := by
  refine touch_map ?_
  intro Z h x hx
  rw [pi_edge _ hA] at hx
  exact Zone.eval_mem hx i

theorem single_map (hA : Legal A) (i : I) :
    baseMap (single A i) = Knobs.single (fun i => (A i).w) i := by
  refine touch_map ?_
  intro Z h x hx
  rw [pi_edge _ hA]
  dsimp only [pi_w]
  rw [Zone.mem_pi (hW := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (legal_w J) (Plot.app (hA J) ‹Plot x›))
    (hU := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (legal_edge J) (Plot.app (hA J) ‹Plot x›)) (legal_auto Z J))]
  intro j
  by_cases e : j = i
  · subst j
    rw [Pin.eval_act_single_self (hW := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (legal_w J) (Plot.app (hA J) ‹Plot x›))]
    exact hx
  · rw [Pin.eval_act_single_of_ne (hW := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (legal_w J) (Plot.app (hA J) ‹Plot x›)) e]
    simp

theorem diag_map : baseMap (diag I a) = Knobs.diag I a.w := by
  refine touch_map ?_
  intro Z h x hx
  rw [pi_edge _ (by exact fun I_1 => plot_fun fun J r_1 x a_1 => legal_auto a J)]
  dsimp only [pi_w]
  rw [Zone.mem_pi (hW := by exact fun I_1 => plot_fun fun J r_1 x a_1 => legal_auto a.w J) (hU := by exact fun I_1 => plot_fun fun J r_1 x a_1 => legal_auto (edge a Z) J)]
  intro i
  rwa [← Pin.act_eval, ← HX.act_comp, Knobs.Coherent.eval_diag, HX.act_id]

theorem subtotal_map (p : IPred I) :
    baseMap (subtotal a p) = Knobs.subtotal a.w p := by
  refine touch_map ?_
  intro Z h x hx
  rw [pi_edge _ (by exact fun I_1 => plot_fun fun J r_1 x a_1 => legal_auto a J)] at hx
  exact image_subtotal_le _ p (Zone.act_mem_image _ hx)

end Cable
