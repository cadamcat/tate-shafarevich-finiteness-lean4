-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Drawer
public import OAI.NumberTheory.EllipticRank.Low.Develop
public import OAI.NumberTheory.EllipticRank.Low.Fitting

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Shoot

variable {r : Reel} {q : Cold r.C} (s : Shoot q) {a b : r.sig.Wire}

theorem shelf {P : Probe} {A : P → r.sig.Wire} (hA : Legal A) :
    Nonempty (s.spool.Shelf A) := by
  obtain ⟨d⟩ := q.pairDrawer (A := fun p => core (A p))
    s.legal_budget (by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)) (fun j => ⟨s.pos_budget j,s.budget_ok j⟩)
  let Y (p : P) (t : s.J ⟶ᵢ d.T) j := d.zone p j (t j)
  have run {I : NSA.Obj.{3}} {g : I → P} {k : I → (s.J ⟶ᵢ d.T)}
      (hg : IsInternal g) (hk : IsInternal k) :
      s.Negative (fun i => Y (g i) (k i)) := by
    intro K u hu j hj
    refine d.fast _ _ _ (hg.comp hu) hj ?_
    obtain ⟨_,rfl⟩ := hk; obtain ⟨_,rfl⟩ := hu; obtain ⟨_,rfl⟩ := hj; (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qqi1 qqi2 qqi3
                                                                       let qq4 := GermKit.U.standard (Type 3)
                                                                       let qq7 := d.T
                                                                       let qq18 := Arr (J s) qq7
                                                                       have qq102 := fun (qq1 : ShelfModel.Stage) => have qq100 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 K qq2) => have qq98 := (fun
                                                                         (qq5 : ShelfModel.Sample → Type 3) (qq6 : Rep qq1 qq7 qq5) => have qq96 := (fun (qq8 : ShelfModel.Sample → ℕ) (qq9 : Rep qq1 s.n qq8) =>
                                                                         have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ qq8 (@Transfer.Prog.models_empty qq1) qq9 :); have qq14 := (Transfer.Prog.rep_readType _
                                                                         (fun ρ => Fin ρ.2) _ _ qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq8 i))
                                                                         (@Transfer.Prog.models_empty qq1) qq14 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ qq7 _ qq5 qq15 qq6 :);
                                                                         have qq17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq16 :); have qq94 := (fun (qq10 : ShelfModel.Sample → Type 3) (qq11 : Rep qq1 I qq10) =>
                                                                         have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ qq10 (@Transfer.Prog.models_empty qq1) qq11 :); have qq19 := (Transfer.Prog.models_push _
                                                                         (fun ρ => Type 3) qq4 _ qq18 _ (fun i => Fin (qq8 i) → qq5 i) qq12 qq17 :); have qq20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq19 :);
                                                                         have qq92 := (fun (qq21 : Reidx qq1) (qq22 : (i : ShelfModel.Sample) → qq10 (qq21.run i) → Fin (qq8 (qq21.run i)) → qq5 (qq21.run i))
                                                                         (qq23 : Rep qq21.stage qqi1 qq22) => have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ K _ (fun i => qq2 (qq21.run i))
                                                                         (@Transfer.Prog.models_empty qq21.stage) (Rep.reidx qq3 qq21) :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ (fun i => qq10
                                                                         (qq21.run i)) qq24 (Rep.reidx qq11 qq21) :); have qq26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq25 :); have qq91 := (fun (qq27 : Reidx qq21.stage)
                                                                         (qq28 : (i : ShelfModel.Sample) → qq2 (qq21.run (qq27.run i)) → qq10 (qq21.run (qq27.run i))) (qq29 : Rep qq27.stage qqi2 qq28) =>
                                                                         have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ K _ (fun i => qq2 (qq21.run (qq27.run i))) (@Transfer.Prog.models_empty qq27.stage) (Rep.reidx
                                                                         (Rep.reidx qq3 qq21) qq27) :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ (fun i => qq8 (qq21.run (qq27.run i)))
                                                                         (@Transfer.Prog.models_empty qq27.stage) (Rep.reidx (Rep.reidx qq9 qq21) qq27) :); have qq32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq31 :);
                                                                         have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq8 (qq21.run (qq27.run i)))) qq30 qq32 :);
                                                                         have qq34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq33 :); have qq89 := (fun (qq35 : Reidx qq27.stage) (qq36 : (i : ShelfModel.Sample) → qq2
                                                                         (qq21.run (qq27.run (qq35.run i))) → Fin (qq8 (qq21.run (qq27.run (qq35.run i))))) (qq37 : Rep qq35.stage qqi3 qq36) => have qq38 := (Rep.reidx (Rep.reidx
                                                                         (Rep.reidx qq3 qq21) qq27) qq35 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ K _ (fun i => qq2 (qq21.run (qq27.run (qq35.run i))))
                                                                         (@Transfer.Prog.models_empty qq35.stage) qq38 :); have qq40 := (Rep.reidx (Rep.reidx (Rep.reidx qq6 qq21) qq27) qq35 :); have qq41 := (Transfer.Prog.models_push _
                                                                         (fun ρ => Type 3) qq4 _ qq7 _ (fun i => qq5 (qq21.run (qq27.run (qq35.run i)))) qq39 qq40 :); have qq42 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                         ρ.1.2 → ρ.2) _ _ qq41 :); have qq56 := (Rep.reidx (Rep.reidx (Rep.reidx qq11 qq21) qq27) qq35 :); have qq83 := (fun (qq43 : NSA.Obj.El (Arr K qq7))
                                                                         (qq44 : Reidx qq35.stage) (qq45 : (i : ShelfModel.Sample) → qq2 (qq21.run (qq27.run (qq35.run (qq44.run i)))) → qq5 (qq21.run (qq27.run (qq35.run (qq44.run i)))))
                                                                         (qq46 : Rep qq44.stage qq43 qq45) => have qq81 := (fun (qq47 : NSA.Obj.El K) (qq48 : Reidx qq44.stage) (qq49 : (i : ShelfModel.Sample) → qq2 (qq21.run (qq27.run
                                                                         (qq35.run (qq44.run (qq48.run i)))))) (qq50 : Rep qq48.stage qq47 qq49) => have qq51 := (@ieval._proof_1 (J s) qq7 (ieval qqi1 (ieval qqi2 qq47)) (ieval qqi3 qq47) :);
                                                                         have qq52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ (fun i => qq8 (qq21.run (qq27.run (qq35.run (qq44.run (qq48.run i))))))
                                                                         (@Transfer.Prog.models_empty qq48.stage) (@Rep.reidx _ _ _ s.n _ (@Rep.reidx _ _ _ s.n _ (@Rep.reidx _ _ _ s.n _ (Rep.reidx
                                                                         (Rep.reidx qq9 qq21) qq27) qq35) qq44) qq48) :); have qq53 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq52 :); have qq54 := (Transfer.Prog.models_push _
                                                                         (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq8 (qq21.run (qq27.run (qq35.run (qq44.run (qq48.run i)))))))
                                                                         (@Transfer.Prog.models_empty qq48.stage) qq53 :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ qq7 _ (fun i => qq5 (qq21.run (qq27.run (qq35.run
                                                                         (qq44.run (qq48.run i)))))) qq54 (@Rep.reidx _ qq4 _ d.T _ (@Rep.reidx _ qq4 _ d.T _ qq40 qq44) qq48) :); have qq57 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         Type 3) qq4 _ I _ (fun i => qq10 (qq21.run (qq27.run (qq35.run (qq44.run (qq48.run i)))))) (@Transfer.Prog.models_empty qq48.stage) (Rep.reidx
                                                                         (Rep.reidx qq56 qq44) qq48) :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ qq18 _ (fun i => Fin (qq8 (qq21.run (qq27.run (qq35.run (qq44.run
                                                                         (qq48.run i)))))) → qq5 (qq21.run (qq27.run (qq35.run (qq44.run (qq48.run i)))))) qq57 (@Transfer.Prog.rep_readType _ _ _ _ _ qq55) :); have qq59 := (Rep.reidx
                                                                         (@Rep.reidx _ _ _ qqi1 _ (@Rep.reidx _ _ _ qqi1 _ (@Rep.reidx _ _ _ qqi1 qq22 qq23 qq27) qq35) qq44) qq48 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         ρ.1.2 → ρ.2) (Arr I qq18) _ qqi1 _ (fun i => qq22 (qq27.run (qq35.run (qq44.run (qq48.run i))))) qq58 qq59 :); have qq61 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         Type 3) qq4 _ K _ (fun i => qq2 (qq21.run (qq27.run (qq35.run (qq44.run (qq48.run i)))))) (@Transfer.Prog.models_empty qq48.stage) (@Rep.reidx _ qq4 _ K _
                                                                         (Rep.reidx qq38 qq44) qq48) :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ (fun i => qq10 (qq21.run (qq27.run (qq35.run (qq44.run
                                                                         (qq48.run i)))))) qq61 (Rep.reidx (Rep.reidx qq56 qq44) qq48) :); have qq63 := (Rep.reidx (@Rep.reidx _ _ _ qqi2 _
                                                                         (@Rep.reidx _ _ _ qqi2 qq28 qq29 qq35) qq44) qq48 :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr K I) _ qqi2 _ (fun i => qq28 (qq35.run
                                                                         (qq44.run (qq48.run i)))) qq62 qq63 :); have qq65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) K _ qq47 _ qq49 qq64 qq50 :);
                                                                         have qq66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K I qqi2 qq47) _ qq65 :); have qq67 := (@Transfer.Prog.models_push qq48.stage
                                                                         ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ =>
                                                                         ρ.1.2 → ρ.2) (Arr I qq18) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                         Type 3) qq4 Transfer.Prog.empty I) qq18) qqi1) (ieval qqi2 qq47) (fun i => ⟨⟨⟨PUnit.unit, qq10 (qq21.run (qq27.run (qq35.run (qq44.run (qq48.run i)))))⟩, Fin (qq8
                                                                         (qq21.run (qq27.run (qq35.run (qq44.run (qq48.run i)))))) → qq5 (qq21.run (qq27.run (qq35.run (qq44.run (qq48.run i)))))⟩, qq22 (qq27.run (qq35.run (qq44.run
                                                                         (qq48.run i))))⟩) (fun i => qq28 (qq35.run (qq44.run (qq48.run i))) (qq49 i)) qq60 qq66 :); have qq68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq18 qqi1
                                                                         (ieval qqi2 qq47)) _ qq67 :); have qq69 := (@Transfer.Prog.models_push qq48.stage ((_ : (_ : PUnit.{1}) × Type) × Type 3) (fun ρ => ρ.1.2 → ρ.2) qq18
                                                                         (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 3) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
                                                                         (J s)) qq7) (ieval qqi1 (ieval qqi2 qq47)) (fun i => ⟨⟨PUnit.unit, Fin (qq8 (qq21.run (qq27.run (qq35.run (qq44.run (qq48.run i))))))⟩, qq5 (qq21.run (qq27.run
                                                                         (qq35.run (qq44.run (qq48.run i)))))⟩) (fun i => qq22 (qq27.run (qq35.run (qq44.run (qq48.run i)))) (qq28 (qq35.run (qq44.run (qq48.run i))) (qq49 i))) qq55 qq68 :);
                                                                         have qq70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq8 (qq21.run (qq27.run (qq35.run (qq44.run
                                                                         (qq48.run i))))))) qq61 qq53 :); have qq71 := (Rep.reidx (@Rep.reidx _ _ _ qqi3 qq36 qq37 qq44) qq48 :); have qq72 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         ρ.1.2 → ρ.2) (Arr K (J s)) _ qqi3 _ (fun i => qq36 (qq44.run (qq48.run i))) qq70 qq71 :); have qq73 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         ρ.1.1.2) K _ qq47 _ qq49 qq72 qq50 :); have qq74 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K (J s) qqi3 qq47) _ qq73 :);
                                                                         have qq75 := (@Transfer.Prog.models_push qq48.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type 3) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (J s) (Transfer.Prog.push
                                                                         ((_ : (_ : PUnit.{1}) × Type) × Type 3) (fun ρ => ρ.1.2 → ρ.2) qq18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 3) qq4
                                                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (J s)) qq7) (ieval qqi1 (ieval qqi2 qq47))) (ieval qqi3 qq47) (fun i =>
                                                                         ⟨⟨⟨PUnit.unit, Fin (qq8 (qq21.run (qq27.run (qq35.run (qq44.run (qq48.run i))))))⟩, qq5 (qq21.run (qq27.run (qq35.run (qq44.run (qq48.run i)))))⟩, qq22 (qq27.run
                                                                         (qq35.run (qq44.run (qq48.run i)))) (qq28 (qq35.run (qq44.run (qq48.run i))) (qq49 i))⟩) (fun i => qq36 (qq44.run (qq48.run i)) (qq49 i)) qq69 qq74 :);
                                                                         have qq76 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ qq7 _ (fun i => qq5 (qq21.run (qq27.run (qq35.run (qq44.run (qq48.run i)))))) qq61
                                                                         (@Rep.reidx _ qq4 _ d.T _ (@Rep.reidx _ qq4 _ d.T _ qq40 qq44) qq48) :); have qq77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr K qq7) _ qq43 _
                                                                         (fun i => qq45 (qq48.run i)) qq76 (Rep.reidx qq46 qq48) :); have qq78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) K _ qq47 _ qq49 qq77 qq50 :);
                                                                         have qq79 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K qq7 qq43 qq47) _ qq78 :); (Transfer.tr_eq _ _ (ieval (ieval qqi1 (ieval qqi2 qq47))
                                                                         (ieval qqi3 qq47)) (ieval qq43 qq47) _ _ (Transfer.Prog.rep_read _ _ _ _ _ qq51 _ qq75) qq79 :) :); (@Transfer.tr_all qq44.stage K (fun i => qq2 (qq21.run (qq27.run
                                                                         (qq35.run (qq44.run i))))) (fun i => ieval (ieval qqi1 (ieval qqi2 i)) (ieval qqi3 i) = ieval qq43 i) (fun i i_1 => qq22 (qq27.run (qq35.run (qq44.run i))) (qq28
                                                                         (qq35.run (qq44.run i)) i_1) (qq36 (qq44.run i) i_1) = qq45 i i_1) (Rep.reidx qq38 qq44) qq81 :) :); have qq84 := (@Transfer.tr_ex qq35.stage (Arr K qq7) (fun i => qq2
                                                                         (qq21.run (qq27.run (qq35.run i))) → qq5 (qq21.run (qq27.run (qq35.run i)))) (fun g => ∀ (i : NSA.Obj.El K), ieval (ieval qqi1 (ieval qqi2 i))
                                                                         (ieval qqi3 i) = ieval g i) (fun i g => ∀ (i_1 : qq2 (qq21.run (qq27.run (qq35.run i)))), qq22 (qq27.run (qq35.run i)) (qq28 (qq35.run i) i_1)
                                                                         (qq36 i i_1) = g i_1) qq42 qq83 :); have qq87 := (fun (qq85 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq21.run (qq27.run (qq35.run qq85)))) (qq5 (qq21.run (qq27.run
                                                                         (qq35.run qq85)))) (fun i => qq22 (qq27.run (qq35.run qq85)) (qq28 (qq35.run qq85) i) (qq36 qq85 i)) :); (Transfer.doneBase qq35.stage _
                                                                         (Transfer.finish _ _ qq84 qq87) :) :); (Transfer.discharge _ _ (Arr K (J s)) _ _ qq34 qq89 :) :); (Transfer.discharge _ _ (Arr K I) _ _ qq26 qq91 :) :);
                                                                         (Transfer.discharge _ _ (Arr I qq18) _ _ qq20 qq92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq94 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq98 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq100 :)
                                                                       exact AutoInt.of_spec (Transfer.doneClose _ _ qq102))
  have leg (p t) : Legal (Y p t) :=
    s.leg (run (g := fun _ : Probe.solo => p) (k := fun _ => t)
      (by (set_option backward.isDefEq.respectTransparency false in
           let qq11 := Arr Probe.solo.obj P.obj
           have qq37 := fun (qq1 : ShelfModel.Stage) => have qq35 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 P.obj qq2) => have qq34 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → qq2 (qq4.run i))
             (qq6 : Rep qq4.stage p qq5) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ Probe.solo.obj _ (fun i => PUnit.{4}) (@Transfer.Prog.models_empty qq4.stage) (@Transfer.tr_std qq4.stage
             (Type 3) (PUnit.{4})) :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq2 (qq4.run i)) qq7 (Rep.reidx qq3 qq4) :); have qq9 := (Transfer.Prog.rep_readType _
             (fun ρ => ρ.1.2 → ρ.2) _ _ qq8 :); have qq28 := (fun (qq10 : NSA.Obj.El qq11) (qq12 : Reidx qq4.stage) (qq13 : (i : ShelfModel.Sample) → PUnit.{4} → qq2 (qq4.run (qq12.run i))) (qq14 : Rep qq12.stage qq10 qq13) =>
             have qq26 := (fun (qq15 : NSA.Obj.El Probe.solo.obj) (qq16 : Reidx qq12.stage) (qq17 : ShelfModel.Sample → PUnit.{4}) (qq18 : Rep qq16.stage qq15 qq17) => have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
             (GermKit.U.standard (Type 3)) _ Probe.solo.obj _ (fun i => PUnit.{4}) (@Transfer.Prog.models_empty qq16.stage) (@Transfer.tr_std qq16.stage (Type 3) (PUnit.{4})) :); have qq20 := (Rep.reidx (Rep.reidx
             (Rep.reidx qq3 qq4) qq12) qq16 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq2 (qq4.run (qq12.run (qq16.run i)))) qq19 qq20 :);
             have qq22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq11 _ qq10 _ (fun i => qq13 (qq16.run i)) qq21 (Rep.reidx qq14 qq16) :); have qq23 := (Transfer.Prog.models_push _ (fun ρ =>
             ρ.1.1.2) Probe.solo.obj _ qq15 _ qq17 qq22 qq18 :); have qq24 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Probe.solo.obj P.obj qq10 qq15) _ qq23 :); (Transfer.tr_eq _ _ _ (ieval qq10 qq15) _ _ (Rep.reidx
             (Rep.reidx qq6 qq12) qq16) qq24 :) :); (@Transfer.tr_all qq12.stage Probe.solo.obj (fun i => PUnit.{4}) (fun i => p = ieval qq10 i) (fun i i_1 => qq5 (qq12.run i) = qq13 i i_1) (@Transfer.tr_std qq12.stage (Type 3)
             (PUnit.{4})) qq26 :) :); have qq29 := (@Transfer.tr_ex qq4.stage qq11 (fun i => PUnit.{4} → qq2 (qq4.run i)) (fun g => ∀ (i : NSA.Obj.El Probe.solo.obj), p = ieval g i) (fun i g =>
             ∀ (i_1 : PUnit.{4}), qq5 i = g i_1) qq9 qq28 :); have qq32 := (fun (qq30 : ShelfModel.Sample) => @AutoInt.solve (PUnit.{4}) (qq2 (qq4.run qq30)) (fun i => qq5 qq30) :); (Transfer.doneBase qq4.stage _
             (Transfer.finish _ _ qq29 qq32) :) :); (Transfer.discharge _ _ _ _ _ qq3 qq34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq35 :)
           exact AutoInt.of_spec (Transfer.doneClose _ _ qq37))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                      let qq14 := Arr (J s) d.T
                                                                      let qq15 := Probe.solo.obj
                                                                      let qq23 := Arr qq15 qq14
                                                                      have qq57 := fun (qq1 : ShelfModel.Stage) => have qq55 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 s.n qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        ℕ) (fixed ℕ) _ s.n _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq6 :);
                                                                        have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq2 i)) (@Transfer.Prog.models_empty qq1) qq7 :);
                                                                        have qq53 := (fun (qq4 : ShelfModel.Sample → Type 3) (qq5 : Rep qq1 d.T qq4) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                        (Type 3)) _ d.T _ qq4 qq8 qq5 :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq9 :); have qq52 := (fun (qq11 : Reidx qq1)
                                                                        (qq12 : (i : ShelfModel.Sample) → Fin (qq2 (qq11.run i)) → qq4 (qq11.run i)) (qq13 : Rep qq11.stage t qq12) => have qq16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Type 3) (GermKit.U.standard (Type 3)) _ qq15 _ (fun i => PUnit.{4}) (@Transfer.Prog.models_empty qq11.stage) (@Transfer.tr_std qq11.stage (Type 3) (PUnit.{4})) :);
                                                                        have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq2 (qq11.run i))) (@Transfer.Prog.models_empty qq11.stage)
                                                                        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq11.stage)
                                                                        (@Rep.reidx qq1 _ _ s.n qq2 qq3 qq11))) :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ d.T _ (fun i => qq4
                                                                        (qq11.run i)) qq17 (Rep.reidx qq5 qq11) :); have qq19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq18 :); have qq20 := (Transfer.Prog.models_push _
                                                                        (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qq14 _ (fun i => Fin (qq2 (qq11.run i)) → qq4 (qq11.run i)) qq16 qq19 :); have qq21 := (Transfer.Prog.rep_readType _
                                                                        (fun ρ => ρ.1.2 → ρ.2) _ _ qq20 :); have qq46 := (fun (qq22 : NSA.Obj.El qq23) (qq24 : Reidx qq11.stage) (qq25 : (i : ShelfModel.Sample) → PUnit.{4} → Fin (qq2
                                                                        (qq11.run (qq24.run i))) → qq4 (qq11.run (qq24.run i))) (qq26 : Rep qq24.stage qq22 qq25) => have qq44 := (fun (qq27 : NSA.Obj.El qq15) (qq28 : Reidx qq24.stage)
                                                                        (qq29 : ShelfModel.Sample → PUnit.{4}) (qq30 : Rep qq28.stage qq27 qq29) => have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                        (Type 3)) _ qq15 _ (fun i => PUnit.{4}) (@Transfer.Prog.models_empty qq28.stage) (@Transfer.tr_std qq28.stage (Type 3) (PUnit.{4})) :); have qq32 := (Rep.reidx
                                                                        (Rep.reidx (Rep.reidx qq3 qq11) qq24) qq28 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ (fun i => qq2 (qq11.run (qq24.run
                                                                        (qq28.run i)))) (@Transfer.Prog.models_empty qq28.stage) qq32 :); have qq34 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq33 :);
                                                                        have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq2 (qq11.run (qq24.run (qq28.run i)))))
                                                                        (@Transfer.Prog.models_empty qq28.stage) qq34 :); have qq36 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq11) qq24) qq28 :); have qq37 := (Transfer.Prog.models_push _
                                                                        (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ d.T _ (fun i => qq4 (qq11.run (qq24.run (qq28.run i)))) qq35 qq36 :); have qq38 := (Transfer.Prog.rep_readType _
                                                                        (fun ρ => ρ.1.2 → ρ.2) _ _ qq37 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qq14 _ (fun i => Fin (qq2 (qq11.run
                                                                        (qq24.run (qq28.run i)))) → qq4 (qq11.run (qq24.run (qq28.run i)))) qq31 qq38 :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq23 _ qq22 _
                                                                        (fun i => qq25 (qq28.run i)) qq39 (@Rep.reidx _ qq23 _ qq22 qq25 qq26 qq28) :); have qq41 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        ρ.1.1.2) qq15 _ qq27 _ qq29 qq40 qq30 :); have qq42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq15 qq14 qq22 qq27) _ qq41 :); (Transfer.tr_eq _ _ _
                                                                        (ieval qq22 qq27) _ _ (@Rep.reidx _ qq14 _ t _ (@Rep.reidx _ qq14 _ t qq12 qq13 qq24) qq28) qq42 :) :); (@Transfer.tr_all qq24.stage qq15 (fun i => PUnit.{4}) (fun i =>
                                                                        t = ieval qq22 i) (fun i i_1 => qq12 (qq24.run i) = qq25 i i_1) (@Transfer.tr_std qq24.stage (Type 3) (PUnit.{4})) qq44 :) :);
                                                                        have qq47 := (@Transfer.tr_ex qq11.stage qq23 (fun i => PUnit.{4} → Fin (qq2 (qq11.run i)) → qq4 (qq11.run i)) (fun g => ∀ (i : NSA.Obj.El qq15), t = ieval g i)
                                                                        (fun i g => ∀ (i_1 : PUnit.{4}), qq12 i = g i_1) qq21 qq46 :); have qq50 := (fun (qq48 : ShelfModel.Sample) => @AutoInt.solve (PUnit.{4}) (Fin (qq2
                                                                        (qq11.run qq48)) → qq4 (qq11.run qq48)) (fun i => qq12 qq48) :); (Transfer.doneBase qq11.stage _ (Transfer.finish _ _ qq47 qq50) :) :);
                                                                        (Transfer.discharge _ _ qq14 _ _ qq10 qq52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq53 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq55 :)
                                                                      exact AutoInt.of_spec (Transfer.doneClose _ _ qq57)))) (std PUnit.unit)
  refine ⟨{
    T := _
    give := fun p t => s.lag (s.develop (Y p t) (leg p t))
    ne := d.ne.elim (fun x => (isInternal_const s.J x).elim fun f _ => ⟨f⟩)
    stock := fun g _ hg hk => s.stock g A (run hg hk) hg hA
    cover := ?_
  }⟩
  intro I g U hg hU
  obtain ⟨t,⟨t,rfl⟩,eq⟩ := d.cover (fun x : I ×ᵢ s.J => g (ifst x)) isnd
    (hg.comp (by (set_option backward.isDefEq.respectTransparency false in
                  let qq11 := ProdObj I (J s)
                  let qq16 := Arr qq11 I
                  have qq51 := fun (qq1 : ShelfModel.Stage) => have qq49 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 I qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ qq2
                    (@Transfer.Prog.models_empty qq1) qq3 :); have qq47 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 s.n qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ qq4
                    (@Transfer.Prog.models_empty qq1) qq5 :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq7 :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i =>
                    Fin (qq4 i)) qq6 qq8 :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq9 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qq11 _ (fun i =>
                    qq2 i × Fin (qq4 i)) (@Transfer.Prog.models_empty qq1) qq10 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ qq2 qq12 qq3 :); have qq14 := (Transfer.Prog.rep_readType _
                    (fun ρ => ρ.1.2 → ρ.2) _ _ qq13 :); have qq41 := (fun (qq15 : NSA.Obj.El qq16) (qq17 : Reidx qq1) (qq18 : (i : ShelfModel.Sample) → qq2 (qq17.run i) × Fin (qq4 (qq17.run i)) → qq2 (qq17.run i))
                    (qq19 : Rep qq17.stage qq15 qq18) => have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq17.run i)) (@Transfer.Prog.models_empty qq17.stage)
                    (Rep.reidx qq3 qq17) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq4 (qq17.run i))) qq20 (@Transfer.Prog.rep_readType _ _ _ _ _
                    (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq17.stage) (@Rep.reidx qq1 _ _ s.n qq4 qq5 qq17))) :); have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq21 :);
                    have qq39 := (fun (qq23 : NSA.Obj.El qq11) (qq24 : Reidx qq17.stage) (qq25 : (i : ShelfModel.Sample) → qq2 (qq17.run (qq24.run i)) × Fin (qq4 (qq17.run (qq24.run i)))) (qq26 : Rep qq24.stage qq23 qq25) =>
                    have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq17.run (qq24.run i))) (@Transfer.Prog.models_empty qq24.stage) (Rep.reidx (Rep.reidx qq3 qq17) qq24) :);
                    have qq28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ (fun i => qq4 (qq17.run (qq24.run i))) (@Transfer.Prog.models_empty qq24.stage) (Rep.reidx (Rep.reidx qq5 qq17) qq24) :);
                    have qq29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq28 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq4 (qq17.run
                    (qq24.run i)))) qq27 qq29 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) qq11 _ qq23 _ qq25 qq30 qq26 :); have qq32 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 I (J s) qq23) _ qq31 :);
                    have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qq11 _ (fun i => qq2 (qq17.run (qq24.run i)) × Fin (qq4 (qq17.run (qq24.run i)))) (@Transfer.Prog.models_empty qq24.stage)
                    (@Transfer.Prog.rep_readType _ _ _ _ _ qq30) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq17.run (qq24.run i))) qq33 (Rep.reidx
                    (Rep.reidx qq3 qq17) qq24) :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq16 _ qq15 _ (fun i => qq18 (qq24.run i)) qq34 (Rep.reidx qq19 qq24) :); have qq36 := (Transfer.Prog.models_push _
                    (fun ρ => ρ.1.1.2) qq11 _ qq23 _ qq25 qq35 qq26 :); have qq37 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq11 I qq15 qq23) _ qq36 :); (Transfer.tr_eq _ _ (ifst qq23) (ieval qq15 qq23) _ _ qq32 qq37 :) :);
                    (Transfer.tr_all qq11 _ (fun i => ifst i = ieval qq15 i) (fun i i_1 => i_1.1 = qq18 i i_1) qq22 qq39 :) :); have qq42 := (@Transfer.tr_ex qq1 qq16 (fun i => qq2 i × Fin (qq4 i) → qq2 i) (fun g =>
                    ∀ (i : NSA.Obj.El qq11), ifst i = ieval g i) (fun i g => ∀ (i_1 : qq2 i × Fin (qq4 i)), i_1.1 = g i_1) qq14 qq41 :); have qq45 := (fun (qq43 : ShelfModel.Sample) => @AutoInt.solve (qq2 qq43 × Fin (qq4 qq43))
                    (qq2 qq43) Prod.fst :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq42 qq45) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq47 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq49 :)
                  exact AutoInt.of_spec (Transfer.doneClose _ _ qq51)))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                              let qq11 := ProdObj I (J s)
                                                                              let qq16 := Arr qq11 (J s)
                                                                              have qq51 := fun (qq1 : ShelfModel.Stage) => have qq49 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 I qq2) =>
                                                                                have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq47 := (fun
                                                                                (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 s.n qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ qq4
                                                                                (@Transfer.Prog.models_empty qq1) qq5 :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq7 :); have qq9 := (Transfer.Prog.models_push _
                                                                                (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq4 i)) qq6 qq8 :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                ρ.1.2 × ρ.2) _ _ qq9 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qq11 _ (fun i => qq2 i × Fin (qq4 i))
                                                                                (@Transfer.Prog.models_empty qq1) qq10 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin
                                                                                (qq4 i)) qq12 qq8 :); have qq14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq13 :); have qq41 := (fun (qq15 : NSA.Obj.El qq16)
                                                                                (qq17 : Reidx qq1) (qq18 : (i : ShelfModel.Sample) → qq2 (qq17.run i) × Fin (qq4 (qq17.run i)) → Fin (qq4 (qq17.run i))) (qq19 : Rep qq17.stage qq15 qq18) =>
                                                                                have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq17.run i))
                                                                                (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx qq3 qq17) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _
                                                                                (fun i => Fin (qq4 (qq17.run i))) qq20 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                                (@Transfer.Prog.models_empty qq17.stage) (@Rep.reidx qq1 _ _ s.n qq4 qq5 qq17))) :); have qq22 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                ρ.1.2 × ρ.2) _ _ qq21 :); have qq39 := (fun (qq23 : NSA.Obj.El qq11) (qq24 : Reidx qq17.stage) (qq25 : (i : ShelfModel.Sample) → qq2 (qq17.run
                                                                                (qq24.run i)) × Fin (qq4 (qq17.run (qq24.run i)))) (qq26 : Rep qq24.stage qq23 qq25) => have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq17.run (qq24.run i))) (@Transfer.Prog.models_empty qq24.stage) (Rep.reidx (Rep.reidx qq3 qq17) qq24) :);
                                                                                have qq28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ (fun i => qq4 (qq17.run (qq24.run i))) (@Transfer.Prog.models_empty qq24.stage)
                                                                                (Rep.reidx (Rep.reidx qq5 qq17) qq24) :); have qq29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq28 :); have qq30 := (Transfer.Prog.models_push _
                                                                                (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq4 (qq17.run (qq24.run i)))) qq27 qq29 :); have qq31 := (Transfer.Prog.models_push _
                                                                                (fun ρ => ρ.1.2 × ρ.2) qq11 _ qq23 _ qq25 qq30 qq26 :); have qq32 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 I (J s) qq23) _ qq31 :);
                                                                                have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qq11 _ (fun i => qq2 (qq17.run (qq24.run i)) × Fin (qq4 (qq17.run
                                                                                (qq24.run i)))) (@Transfer.Prog.models_empty qq24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq30) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq4 (qq17.run (qq24.run i)))) qq33 qq29 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                ρ.1.2 → ρ.2) qq16 _ qq15 _ (fun i => qq18 (qq24.run i)) qq34 (Rep.reidx qq19 qq24) :); have qq36 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                ρ.1.1.2) qq11 _ qq23 _ qq25 qq35 qq26 :); have qq37 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq11 (J s) qq15 qq23) _ qq36 :); (Transfer.tr_eq _ _
                                                                                (isnd qq23) (ieval qq15 qq23) _ _ qq32 qq37 :) :); (Transfer.tr_all qq11 _ (fun i => isnd i = ieval qq15 i) (fun i i_1 => i_1.2 = qq18 i i_1) qq22 qq39 :) :);
                                                                                have qq42 := (@Transfer.tr_ex qq1 qq16 (fun i => qq2 i × Fin (qq4 i) → Fin (qq4 i)) (fun g => ∀ (i : NSA.Obj.El qq11), isnd i = ieval g i) (fun i g =>
                                                                                ∀ (i_1 : qq2 i × Fin (qq4 i)), i_1.2 = g i_1) qq14 qq41 :); have qq45 := (fun (qq43 : ShelfModel.Sample) => @AutoInt.solve (qq2 qq43 × Fin (qq4 qq43)) (Fin
                                                                                (qq4 qq43)) Prod.snd :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq42 qq45) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                (@Transfer.tr_std qq1 Type ℕ) qq47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq49 :)
                                                                              exact AutoInt.of_spec (Transfer.doneClose _ _ qq51))) _
    (hU.rush ifst (by (set_option backward.isDefEq.respectTransparency false in
                       let qq11 := ProdObj I (hall s).J
                       let qq16 := Arr qq11 I
                       have qq51 := fun (qq1 : ShelfModel.Stage) => have qq49 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 I qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                         (Type 3)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq47 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 s.n qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ qq4
                         (@Transfer.Prog.models_empty qq1) qq5 :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq7 :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((hall s).J) _
                         (fun i => Fin (qq4 i)) qq6 qq8 :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq9 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qq11 _
                         (fun i => qq2 i × Fin (qq4 i)) (@Transfer.Prog.models_empty qq1) qq10 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ qq2 qq12 qq3 :);
                         have qq14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq13 :); have qq41 := (fun (qq15 : NSA.Obj.El qq16) (qq17 : Reidx qq1) (qq18 : (i : ShelfModel.Sample) → qq2 (qq17.run i) × Fin (qq4
                         (qq17.run i)) → qq2 (qq17.run i)) (qq19 : Rep qq17.stage qq15 qq18) => have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq17.run i))
                         (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx qq3 qq17) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((hall s).J) _ (fun i => Fin (qq4 (qq17.run i))) qq20
                         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq17.stage) (@Rep.reidx qq1 _ _ s.n qq4 qq5 qq17))) :);
                         have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq21 :); have qq39 := (fun (qq23 : NSA.Obj.El qq11) (qq24 : Reidx qq17.stage) (qq25 : (i : ShelfModel.Sample) → qq2 (qq17.run (qq24.run i)) × Fin
                         (qq4 (qq17.run (qq24.run i)))) (qq26 : Rep qq24.stage qq23 qq25) => have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq17.run (qq24.run i)))
                         (@Transfer.Prog.models_empty qq24.stage) (Rep.reidx (Rep.reidx qq3 qq17) qq24) :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ (fun i => qq4 (qq17.run (qq24.run i)))
                         (@Transfer.Prog.models_empty qq24.stage) (Rep.reidx (Rep.reidx qq5 qq17) qq24) :); have qq29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq28 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type)
                         (GermKit.U.standard Type) _ ((hall s).J) _ (fun i => Fin (qq4 (qq17.run (qq24.run i)))) qq27 qq29 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) qq11 _ qq23 _ qq25 qq30 qq26 :);
                         have qq32 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 I ((hall s).J) qq23) _ qq31 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qq11 _ (fun i => qq2
                         (qq17.run (qq24.run i)) × Fin (qq4 (qq17.run (qq24.run i)))) (@Transfer.Prog.models_empty qq24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq30) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                         (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq17.run (qq24.run i))) qq33 (Rep.reidx (Rep.reidx qq3 qq17) qq24) :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq16 _ qq15 _ (fun i => qq18
                         (qq24.run i)) qq34 (Rep.reidx qq19 qq24) :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq11 _ qq23 _ qq25 qq35 qq26 :); have qq37 := (Transfer.Prog.rep_read _ _ _ _ _
                         (@ieval._proof_1 qq11 I qq15 qq23) _ qq36 :); (Transfer.tr_eq _ _ (ifst qq23) (ieval qq15 qq23) _ _ qq32 qq37 :) :); (Transfer.tr_all qq11 _ (fun i => ifst i = ieval qq15 i) (fun i i_1 =>
                         i_1.1 = qq18 i i_1) qq22 qq39 :) :); have qq42 := (@Transfer.tr_ex qq1 qq16 (fun i => qq2 i × Fin (qq4 i) → qq2 i) (fun g => ∀ (i : NSA.Obj.El qq11), ifst i = ieval g i) (fun i g => ∀ (i_1 : qq2 i × Fin
                         (qq4 i)), i_1.1 = g i_1) qq14 qq41 :); have qq45 := (fun (qq43 : ShelfModel.Sample) => @AutoInt.solve (qq2 qq43 × Fin (qq4 qq43)) (qq2 qq43) Prod.fst :); (Transfer.doneBase qq1 _
                         (Transfer.finish _ _ qq42 qq45) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq49 :)
                       exact AutoInt.of_spec (Transfer.doneClose _ _ qq51))) isnd (by (set_option backward.isDefEq.respectTransparency false in
                                                                                       let qq7 := (hall s).J
                                                                                       let qq12 := ProdObj I qq7
                                                                                       let qq17 := Arr qq12 qq7
                                                                                       have qq52 := fun (qq1 : ShelfModel.Stage) => have qq50 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 I qq2) =>
                                                                                         have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :);
                                                                                         have qq48 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 s.n qq4) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ qq4
                                                                                         (@Transfer.Prog.models_empty qq1) qq5 :); have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq8 :);
                                                                                         have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq7 _ (fun i => Fin (qq4 i)) qq6 qq9 :);
                                                                                         have qq11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq10 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                         (GermKit.U.standard (Type 3)) _ qq12 _ (fun i => qq2 i × Fin (qq4 i)) (@Transfer.Prog.models_empty qq1) qq11 :);
                                                                                         have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq7 _ (fun i => Fin (qq4 i)) qq13 qq9 :);
                                                                                         have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq14 :); have qq42 := (fun (qq16 : NSA.Obj.El qq17) (qq18 : Reidx qq1)
                                                                                         (qq19 : (i : ShelfModel.Sample) → qq2 (qq18.run i) × Fin (qq4 (qq18.run i)) → Fin (qq4 (qq18.run i))) (qq20 : Rep qq18.stage qq16 qq19) =>
                                                                                         have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq18.run i))
                                                                                         (@Transfer.Prog.models_empty qq18.stage) (Rep.reidx qq3 qq18) :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                         (GermKit.U.standard Type) _ qq7 _ (fun i => Fin (qq4 (qq18.run i))) qq21 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                                         (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq18.stage) (@Rep.reidx qq1 _ _ s.n qq4 qq5 qq18))) :); have qq23 := (Transfer.Prog.rep_readType _
                                                                                         (fun ρ => ρ.1.2 × ρ.2) _ _ qq22 :); have qq40 := (fun (qq24 : NSA.Obj.El qq12) (qq25 : Reidx qq18.stage) (qq26 : (i : ShelfModel.Sample) → qq2
                                                                                         (qq18.run (qq25.run i)) × Fin (qq4 (qq18.run (qq25.run i)))) (qq27 : Rep qq25.stage qq24 qq26) => have qq28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                         Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq18.run (qq25.run i))) (@Transfer.Prog.models_empty qq25.stage) (Rep.reidx
                                                                                         (Rep.reidx qq3 qq18) qq25) :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ (fun i => qq4 (qq18.run (qq25.run i)))
                                                                                         (@Transfer.Prog.models_empty qq25.stage) (Rep.reidx (Rep.reidx qq5 qq18) qq25) :); have qq30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                         Fin ρ.2) _ _ qq29 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq7 _ (fun i => Fin (qq4 (qq18.run
                                                                                         (qq25.run i)))) qq28 qq30 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) qq12 _ qq24 _ qq26 qq31 qq27 :);
                                                                                         have qq33 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 I qq7 qq24) _ qq32 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                         (GermKit.U.standard (Type 3)) _ qq12 _ (fun i => qq2 (qq18.run (qq25.run i)) × Fin (qq4 (qq18.run (qq25.run i))))
                                                                                         (@Transfer.Prog.models_empty qq25.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq31) :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                         (GermKit.U.standard Type) _ qq7 _ (fun i => Fin (qq4 (qq18.run (qq25.run i)))) qq34 qq30 :); have qq36 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                         ρ.1.2 → ρ.2) qq17 _ qq16 _ (fun i => qq19 (qq25.run i)) qq35 (Rep.reidx qq20 qq25) :); have qq37 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                         ρ.1.1.2) qq12 _ qq24 _ qq26 qq36 qq27 :); have qq38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq12 qq7 qq16 qq24) _ qq37 :);
                                                                                         (Transfer.tr_eq _ _ (isnd qq24) (ieval qq16 qq24) _ _ qq33 qq38 :) :); (Transfer.tr_all qq12 _ (fun i => isnd i = ieval qq16 i) (fun i i_1 =>
                                                                                         i_1.2 = qq19 i i_1) qq23 qq40 :) :); have qq43 := (@Transfer.tr_ex qq1 qq17 (fun i => qq2 i × Fin (qq4 i) → Fin (qq4 i)) (fun g =>
                                                                                         ∀ (i : NSA.Obj.El qq12), isnd i = ieval g i) (fun i g => ∀ (i_1 : qq2 i × Fin (qq4 i)), i_1.2 = g i_1) qq15 qq42 :); have qq46 := (fun
                                                                                         (qq44 : ShelfModel.Sample) => @AutoInt.solve (qq2 qq44 × Fin (qq4 qq44)) (Fin (qq4 qq44)) Prod.snd :); (Transfer.doneBase qq1 _
                                                                                         (Transfer.finish _ _ qq43 qq46) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq48 :) :);
                                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq50 :)
                                                                                       exact AutoInt.of_spec (Transfer.doneClose _ _ qq52))))
  obtain ⟨k,k_t⟩ : ∃ k : I ⟶ᵢ s.J ⟶ᵢ d.T, ∀ i j, k i j = t (ipair i j) := by
    (suffices qqq0 : ∀ {I : Type 3} (capture : ℕ) (capture_1 : Type 3) (t : I × Fin capture → capture_1), ∃ (k : I → Fin capture → capture_1), ∀ (i : I) (j : Fin capture), k i j = t (i, j) from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq4 := GermKit.U.standard (Type 3)
        let qq9 := d.T
        let qq15 := ProdObj I (J s)
        let qq26 := Arr (J s) qq9
        let qq30 := Arr I qq26
        have qq87 := fun (qq1 : ShelfModel.Stage) => have qq85 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 I qq2) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq83 := (fun (qq5 : ShelfModel.Sample → ℕ) (qq6 : Rep qq1 s.n qq5) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ qq5
          (@Transfer.Prog.models_empty qq1) qq6 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin
          (qq5 i)) qq10 qq12 :); have qq14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq13 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ qq15 _ (fun i => qq2 i × Fin (qq5 i))
          (@Transfer.Prog.models_empty qq1) qq14 :); have qq81 := (fun (qq7 : ShelfModel.Sample → Type 3) (qq8 : Rep qq1 qq9 qq7) => have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ qq9 _ qq7 qq16 qq8 :);
          have qq18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq17 :); have qq79 := (fun (qq19 : Reidx qq1) (qq20 : (i : ShelfModel.Sample) → qq2 (qq19.run i) × Fin (qq5 (qq19.run i)) → qq7 (qq19.run i))
          (qq21 : Rep qq19.stage t qq20) => have qq22 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ (fun i => qq2 (qq19.run i)) (@Transfer.Prog.models_empty qq19.stage) (Rep.reidx qq3 qq19) :);
          have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq5 (qq19.run i))) (@Transfer.Prog.models_empty qq19.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq19.stage) (@Rep.reidx qq1 _ _ s.n qq5 qq6 qq19))) :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ qq9 _ (fun i => qq7
          (qq19.run i)) qq23 (Rep.reidx qq8 qq19) :); have qq25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq24 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ qq26 _ (fun i => Fin (qq5
          (qq19.run i)) → qq7 (qq19.run i)) qq22 qq25 :); have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq27 :); have qq73 := (fun (qq29 : NSA.Obj.El qq30) (qq31 : Reidx qq19.stage)
          (qq32 : (i : ShelfModel.Sample) → qq2 (qq19.run (qq31.run i)) → Fin (qq5 (qq19.run (qq31.run i))) → qq7 (qq19.run (qq31.run i))) (qq33 : Rep qq31.stage qq29 qq32) => have qq71 := (fun (qq34 : NSA.Obj.El I)
          (qq35 : Reidx qq31.stage) (qq36 : (i : ShelfModel.Sample) → qq2 (qq19.run (qq31.run (qq35.run i)))) (qq37 : Rep qq35.stage qq34 qq36) => have qq38 := (Rep.reidx (Rep.reidx (Rep.reidx qq6 qq19) qq31) qq35 :);
          have qq39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ (fun i => qq5 (qq19.run (qq31.run (qq35.run i)))) (@Transfer.Prog.models_empty qq35.stage) qq38 :); have qq40 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ qq39 :); have qq46 := (Rep.reidx (Rep.reidx (Rep.reidx qq8 qq19) qq31) qq35 :); have qq48 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq19) qq31) qq35 :); have qq69 := (fun (qq41 : NSA.Obj.El (J s))
          (qq42 : Reidx qq35.stage) (qq43 : (i : ShelfModel.Sample) → Fin (qq5 (qq19.run (qq31.run (qq35.run (qq42.run i)))))) (qq44 : Rep qq42.stage qq41 qq43) => have qq45 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq5 (qq19.run (qq31.run (qq35.run (qq42.run i)))))) (@Transfer.Prog.models_empty qq42.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq42.stage) (@Rep.reidx _ _ _ s.n _ qq38 qq42))) :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ qq9 _ (fun i => qq7 (qq19.run (qq31.run (qq35.run
          (qq42.run i))))) qq45 (Rep.reidx qq46 qq42) :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ (fun i => qq2 (qq19.run (qq31.run (qq35.run (qq42.run i))))) (@Transfer.Prog.models_empty qq42.stage)
          (Rep.reidx qq48 qq42) :); have qq50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq47 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ qq26 _ (fun i => Fin (qq5 (qq19.run (qq31.run (qq35.run
          (qq42.run i))))) → qq7 (qq19.run (qq31.run (qq35.run (qq42.run i))))) qq49 qq50 :); have qq52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq30 _ qq29 _ (fun i => qq32 (qq35.run (qq42.run i))) qq51
          (@Rep.reidx _ qq30 _ qq29 _ (@Rep.reidx _ qq30 _ qq29 qq32 qq33 qq35) qq42) :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq34 _ (fun i => qq36 (qq42.run i)) qq52 (Rep.reidx qq37 qq42) :);
          have qq54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq26 qq29 qq34) _ qq53 :); have qq55 := (@Transfer.Prog.models_push qq42.stage ((_ : (_ : PUnit.{1}) × Type) × Type 3) (fun ρ => ρ.1.2 → ρ.2) qq26
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 3) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (J s)) qq9) (ieval qq29 qq34) (fun i => ⟨⟨PUnit.unit, Fin (qq5
          (qq19.run (qq31.run (qq35.run (qq42.run i)))))⟩, qq7 (qq19.run (qq31.run (qq35.run (qq42.run i))))⟩) (fun i => qq32 (qq35.run (qq42.run i)) (qq36 (qq42.run i))) qq47 qq54 :); have qq56 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) (J s) _ qq41 _ qq43 qq55 qq44 :); have qq57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (J s) qq9 (ieval qq29 qq34) qq41) _ qq56 :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq5 (qq19.run (qq31.run (qq35.run (qq42.run i)))))) qq49 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty qq42.stage) (@Rep.reidx _ _ _ s.n _ qq38 qq42))) :); have qq59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq58 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ =>
          Type 3) qq4 _ qq15 _ (fun i => qq2 (qq19.run (qq31.run (qq35.run (qq42.run i)))) × Fin (qq5 (qq19.run (qq31.run (qq35.run (qq42.run i)))))) (@Transfer.Prog.models_empty qq42.stage) qq59 :);
          have qq61 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ qq9 _ (fun i => qq7 (qq19.run (qq31.run (qq35.run (qq42.run i))))) qq60 (Rep.reidx qq46 qq42) :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
          (Arr qq15 qq9) _ t _ (fun i => qq20 (qq31.run (qq35.run (qq42.run i)))) qq61 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t qq20 qq21 qq31) qq35) qq42) :); have qq63 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) I _ qq34 _ (fun i => qq36 (qq42.run i)) qq58 (Rep.reidx qq37 qq42) :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (J s) _ qq41 _ qq43 qq63 qq44 :); have qq65 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ipair._proof_1 I (J s) qq34 qq41) _ qq64 :); have qq66 := (@Transfer.Prog.models_push qq42.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) qq15 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 → ρ.2) (Arr qq15 qq9) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type 3) qq4 Transfer.Prog.empty qq15) qq9) t) (ipair qq34 qq41) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq19.run (qq31.run (qq35.run (qq42.run i)))) × Fin (qq5 (qq19.run (qq31.run (qq35.run (qq42.run i)))))⟩, qq7 (qq19.run (qq31.run
          (qq35.run (qq42.run i))))⟩, qq20 (qq31.run (qq35.run (qq42.run i)))⟩) (fun i => (qq36 (qq42.run i), qq43 i)) qq62 qq65 :); have qq67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq15 qq9 t (ipair qq34 qq41)) _ qq66 :);
          (Transfer.tr_eq _ _ (ieval (ieval qq29 qq34) qq41) (ieval t (ipair qq34 qq41)) _ _ qq57 qq67 :) :); (@Transfer.tr_all qq35.stage (J s) (fun i => Fin (qq5 (qq19.run (qq31.run (qq35.run i))))) (fun j => ieval
          (ieval qq29 qq34) j = ieval t (ipair qq34 j)) (fun i j => qq32 (qq35.run i) (qq36 i) j = qq20 (qq31.run (qq35.run i)) (qq36 i, j)) qq40 qq69 :) :); (Transfer.tr_all _ _ (fun i => ∀ (j : NSA.Obj.El (J s)), ieval
          (ieval qq29 i) j = ieval t (ipair i j)) (fun i i_1 => ∀ (j : Fin (qq5 (qq19.run (qq31.run i)))), qq32 i i_1 j = qq20 (qq31.run i) (i_1, j)) (Rep.reidx (Rep.reidx qq3 qq19) qq31) qq71 :) :);
          have qq74 := (@Transfer.tr_ex qq19.stage qq30 (fun i => qq2 (qq19.run i) → Fin (qq5 (qq19.run i)) → qq7 (qq19.run i)) (fun k => ∀ (i : NSA.Obj.El I) (j : NSA.Obj.El (J s)), ieval (ieval k i) j = ieval t (ipair i j)) (fun i k =>
          ∀ (i_1 : qq2 (qq19.run i)) (j : Fin (qq5 (qq19.run i))), k i_1 j = qq20 i (i_1, j)) qq28 qq73 :); have qq77 := (fun (qq75 : ShelfModel.Sample) => @qqq0 (qq2 (qq19.run qq75)) (qq5 (qq19.run qq75)) (qq7 (qq19.run qq75))
          (qq20 qq75) :); (Transfer.doneBase qq19.stage _ (Transfer.finish _ _ qq74 qq77) :) :); (Transfer.discharge _ _ (Arr qq15 qq9) _ _ qq18 qq79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4)
          (Type 3)) qq81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq85 :)
        exact Transfer.doneClose _ _ qq87); clear I g U hg hU t eq; intro I capture capture t); exact ⟨fun i j => t (i,j),fun _ _ => rfl⟩
  refine ⟨k,isInternal_arr _,fun i => congrArg s.lag
    (s.positive (leg _ _) (funext fun j => ?_) (hU.script i))⟩
  unfold Y; rw [k_t]
  specialize eq (ipair i j)
  rw [ifst_ipair,isnd_ipair] at eq
  exact eq

instance : s.spool.Ready s.meter where
  lag := s.delay
  joint := by
    intro P A U hA hU h
    obtain ⟨m⟩ := s.shelf hA
    obtain ⟨_,u⟩ := q.supply (Z := fun p => (U p).montage.zone) (by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_wire J) (Plot.app (Hall.legal_box (hall s) J) (Plot.app (hA J) ‹Plot x›)))
      (by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Sub.legal_zone J) (Plot.app (Hall.legal_box (hall s) J) (Plot.app (hA J) ‹Plot x›))) (Plot.app (Plot.app (Film.legal_montage J) (Plot.app (hA J) ‹Plot x›)) (Plot.app
      (hU J) ‹Plot x›)))
    exact m.fit s.low s.delay hA ⟨_,u⟩ h

end Shoot
