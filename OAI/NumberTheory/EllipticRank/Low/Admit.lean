-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Wealth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

variable [h.B.Rolls] (q : Hot h.B)

/-- Lift supply across product frames. -/
theorem Hot.every {P : Probe} {A : P → r.sig.Wire} {U : ∀ p, Film h (A p)}
    (hA : Legal A) (hU : Legal U) :
    Rush q.toCompiler (fun _ => 0) U := by
  let K : Probe := ⟨P ×ᵢ h.J,inferInstance⟩
  intro I g hg j hj
  have run := q.supply (a := fun k : K => core (A (ifst k)))
    (Z := fun k => (U (ifst k)).frame (isnd k)) (by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
      (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty ↑P) h.J) J) ‹Plot x›))))
      (by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Film.legal_frame J) (Plot.app (hA J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
            (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty ↑P) h.J) J) ‹Plot x›)))) (Plot.app (hU J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
            (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty ↑P) h.J) J) ‹Plot x›)))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
      (Type 3)) Transfer.Prog.empty ↑P) h.J) J) ‹Plot x›)))
  let Goal (p : I → P) (j : I → h.J) := q.Fast (fun _ => 0) (fun i => (U (p i)).frame (j i))
  have mid : Goal (fun i => ifst (ipair (g i) (j i))) (fun i => isnd (ipair (g i) (j i))) :=
    run.pull (fun i => ipair (g i) (j i))
      (by obtain ⟨_,rfl⟩ := hg; obtain ⟨_,rfl⟩ := hj; (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qqi1 qqi2
                                                       have qq75 := fun (qq1 : ShelfModel.Stage) => have qq73 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 I qq2) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                         (GermKit.U.standard (Type 3)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq71 := (fun (qq4 : ShelfModel.Sample → Type 3) (qq5 : Rep qq1 P.obj qq4) =>
                                                         have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ qq4 qq8 qq5 :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                         ρ.1.2 → ρ.2) _ _ qq9 :); have qq69 := (fun (qq6 : ShelfModel.Sample → Type) (qq7 : Rep qq1 h.J qq6) => have qq67 := (fun (qq11 : Reidx qq1) (qq12 : (i : ShelfModel.Sample) → qq2
                                                         (qq11.run i) → qq4 (qq11.run i)) (qq13 : Rep qq11.stage qqi1 qq12) => have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2
                                                         (qq11.run i)) (@Transfer.Prog.models_empty qq11.stage) (Rep.reidx qq3 qq11) :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ h.J _ (fun i =>
                                                         qq6 (qq11.run i)) qq14 (Rep.reidx qq7 qq11) :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq15 :); have qq66 := (fun (qq17 : Reidx qq11.stage)
                                                         (qq18 : (i : ShelfModel.Sample) → qq2 (qq11.run (qq17.run i)) → qq6 (qq11.run (qq17.run i))) (qq19 : Rep qq17.stage qqi2 qq18) => have qq20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq11.run (qq17.run i))) (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx (Rep.reidx qq3 qq11) qq17) :);
                                                         have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq4 (qq11.run (qq17.run i))) (@Transfer.Prog.models_empty qq17.stage)
                                                         (Rep.reidx (Rep.reidx qq5 qq11) qq17) :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ h.J _ (fun i => qq6 (qq11.run (qq17.run i))) qq21
                                                         (Rep.reidx (Rep.reidx qq7 qq11) qq17) :); have qq23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq22 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                         (GermKit.U.standard (Type 3)) _ K.obj _ (fun i => qq4 (qq11.run (qq17.run i)) × qq6 (qq11.run (qq17.run i))) qq20 qq23 :); have qq25 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                         ρ.1.2 → ρ.2) _ _ qq24 :); have qq60 := (fun (qq26 : NSA.Obj.El (Arr I K.obj)) (qq27 : Reidx qq17.stage) (qq28 : (i : ShelfModel.Sample) → qq2 (qq11.run (qq17.run (qq27.run i))) → qq4
                                                         (qq11.run (qq17.run (qq27.run i))) × qq6 (qq11.run (qq17.run (qq27.run i)))) (qq29 : Rep qq27.stage qq26 qq28) => have qq30 := (Rep.reidx (Rep.reidx
                                                         (Rep.reidx qq3 qq11) qq17) qq27 :); have qq36 := (Rep.reidx (Rep.reidx (Rep.reidx qq7 qq11) qq17) qq27 :); have qq37 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq11) qq17) qq27 :);
                                                         have qq58 := (fun (qq31 : NSA.Obj.El I) (qq32 : Reidx qq27.stage) (qq33 : (i : ShelfModel.Sample) → qq2 (qq11.run (qq17.run (qq27.run (qq32.run i)))))
                                                         (qq34 : Rep qq32.stage qq31 qq33) => have qq35 := (@ipair._proof_1 P.obj h.J (ieval qqi1 qq31) (ieval qqi2 qq31) :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                         (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq4 (qq11.run (qq17.run (qq27.run (qq32.run i))))) (@Transfer.Prog.models_empty qq32.stage) (Rep.reidx qq37 qq32) :);
                                                         have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ h.J _ (fun i => qq6 (qq11.run (qq17.run (qq27.run (qq32.run i))))) qq38 (Rep.reidx qq36 qq32) :);
                                                         have qq40 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq11.run (qq17.run (qq27.run (qq32.run i)))))
                                                         (@Transfer.Prog.models_empty qq32.stage) (Rep.reidx qq30 qq32) :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq4
                                                         (qq11.run (qq17.run (qq27.run (qq32.run i))))) qq40 (Rep.reidx qq37 qq32) :); have qq42 := (Rep.reidx (@Rep.reidx _ _ _ qqi1 _ (@Rep.reidx _ _ _ qqi1 qq12 qq13 qq17) qq27) qq32 :);
                                                         have qq43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ qqi1 _ (fun i => qq12 (qq17.run (qq27.run (qq32.run i)))) qq41 qq42 :);
                                                         have qq44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq31 _ qq33 qq43 qq34 :); have qq45 := (Transfer.Prog.rep_read _ _ _ _ _
                                                         (@ieval._proof_1 I P.obj qqi1 qq31) _ qq44 :); have qq46 := (@Transfer.Prog.models_push qq32.stage ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2) P.obj (Transfer.Prog.push
                                                         ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty P.obj) h.J)
                                                         (ieval qqi1 qq31) (fun i => ⟨⟨PUnit.unit, qq4 (qq11.run (qq17.run (qq27.run (qq32.run i))))⟩, qq6 (qq11.run (qq17.run (qq27.run (qq32.run i))))⟩) (fun i => qq12 (qq17.run (qq27.run
                                                         (qq32.run i))) (qq33 i)) qq39 qq45 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ h.J _ (fun i => qq6 (qq11.run (qq17.run (qq27.run
                                                         (qq32.run i))))) qq40 (Rep.reidx qq36 qq32) :); have qq48 := (Rep.reidx (@Rep.reidx _ _ _ qqi2 qq18 qq19 qq27) qq32 :); have qq49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         ρ.1.2 → ρ.2) (Arr I h.J) _ qqi2 _ (fun i => qq18 (qq27.run (qq32.run i))) qq47 qq48 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq31 _ qq33 qq49 qq34 :);
                                                         have qq51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I h.J qqi2 qq31) _ qq50 :); have qq52 := (@Transfer.Prog.models_push qq32.stage
                                                         ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × ρ.1.2) (fun ρ => ρ.1.2) h.J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2) P.obj (Transfer.Prog.push
                                                         ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty P.obj) h.J)
                                                         (ieval qqi1 qq31)) (ieval qqi2 qq31) (fun i => ⟨⟨⟨PUnit.unit, qq4 (qq11.run (qq17.run (qq27.run (qq32.run i))))⟩, qq6 (qq11.run (qq17.run (qq27.run (qq32.run i))))⟩, qq12 (qq17.run
                                                         (qq27.run (qq32.run i))) (qq33 i)⟩) (fun i => qq18 (qq27.run (qq32.run i)) (qq33 i)) qq46 qq51 :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                         (Type 3)) _ K.obj _ (fun i => qq4 (qq11.run (qq17.run (qq27.run (qq32.run i)))) × qq6 (qq11.run (qq17.run (qq27.run (qq32.run i))))) qq40
                                                         (@Transfer.Prog.rep_readType _ _ _ _ _ qq39) :); have qq54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I K.obj) _ qq26 _ (fun i => qq28 (qq32.run i)) qq53
                                                         (Rep.reidx qq29 qq32) :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq31 _ qq33 qq54 qq34 :); have qq56 := (Transfer.Prog.rep_read _ _ _ _ _
                                                         (@ieval._proof_1 I K.obj qq26 qq31) _ qq55 :); (Transfer.tr_eq _ _ (ipair (ieval qqi1 qq31) (ieval qqi2 qq31)) (ieval qq26 qq31) _ _
                                                         (Transfer.Prog.rep_read _ _ _ _ _ qq35 _ qq52) qq56 :) :); (@Transfer.tr_all qq27.stage I (fun i => qq2 (qq11.run (qq17.run (qq27.run i)))) (fun i => ipair (ieval qqi1 i)
                                                         (ieval qqi2 i) = ieval qq26 i) (fun i i_1 => (qq12 (qq17.run (qq27.run i)) i_1, qq18 (qq27.run i) i_1) = qq28 i i_1) qq30 qq58 :) :); have qq61 := (@Transfer.tr_ex qq17.stage
                                                         (Arr I K.obj) (fun i => qq2 (qq11.run (qq17.run i)) → qq4 (qq11.run (qq17.run i)) × qq6 (qq11.run (qq17.run i))) (fun g => ∀ (i : NSA.Obj.El I), ipair (ieval qqi1 i)
                                                         (ieval qqi2 i) = ieval g i) (fun i g => ∀ (i_1 : qq2 (qq11.run (qq17.run i))), (qq12 (qq17.run i) i_1, qq18 i i_1) = g i_1) qq25 qq60 :); have qq64 := (fun
                                                         (qq62 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq11.run (qq17.run qq62))) (qq4 (qq11.run (qq17.run qq62)) × qq6 (qq11.run (qq17.run qq62))) (fun i => (qq12
                                                         (qq17.run qq62) i, qq18 qq62 i)) :); (Transfer.doneBase qq17.stage _ (Transfer.finish _ _ qq61 qq64) :) :); (Transfer.discharge _ _ (Arr I h.J) _ _ qq16 qq66 :) :);
                                                         (Transfer.discharge _ _ (Arr I P.obj) _ _ qq10 qq67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq69 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                         (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq73 :)
                                                       exact AutoInt.of_spec (Transfer.doneClose _ _ qq75)))
  simpa only [ifst_ipair,isnd_ipair] using mid

def Hot.spool : Spool h where
  compiler := q.toCompiler
  budget _ := 0
  cap := 0
  pos _ := le_rfl
  capped _ := le_rfl
  cap_nonneg := le_rfl
  wall hA := ⟨q.every hA (by exact fun I => plot_fun fun J r_1 x a => Plot.app (Film.legal_bot J) (Plot.app (hA J) ‹Plot x›)),q.every hA (by exact fun I => plot_fun fun J r_1 x a => Plot.app (Film.legal_top J) (Plot.app (hA J) ‹Plot x›))⟩
  Script _ := True
  bot := trivial
  top := trivial
  image := by intros; trivial
  ker := by intros; trivial
  prod := by intros; trivial
  pi := by intros; trivial
  lag U := U
  lag_script := by intros; trivial
  lag_rush := by
    intro I A U _ k K g hg j hj
    exact q.reset (k g hg j hj)

instance : (Hot.spool q).Ready t where
  lag _ := .refl
  joint hA hU _ := ⟨_,⟨fun _ => trivial,q.every hA hU⟩,fun _ => .refl⟩

theorem Hot.dubs (t : Tune r.G r.L) (U : Film h a) : (Hot.spool q).Dubs t U :=
  Spool.Cheap.dubs ⟨fun _ => trivial,q.every (by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto a J) (by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto U J)⟩
