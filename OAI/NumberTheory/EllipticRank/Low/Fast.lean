-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.Pi
public import OAI.NumberTheory.EllipticRank.Low.Compiler

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {G : Scale} {K : Sig G} {C : HX G K}

namespace Compiler

variable {q : Compiler C} {I : Obj.{3}} {d : I → ℝˢ}

theorem Fast.pull {a : I → K.Wire} {U : ∀ i, C.Zone (a i)} (hU : q.Fast d U)
    {J : Obj.{3}} (g : J → I) (hg : IsInternal g := by first | assumption | fail) :
    q.Fast (fun j => d (g j)) (fun j => U (g j)) :=
  q.pull g hg hU

theorem Fast.relax {a : I → K.Wire} {U : ∀ i, C.Zone (a i)} (hU : q.Fast d U)
    {e : I → ℝˢ} (le : ∀ i, d i ≤ e i) : q.Fast e U :=
  q.mono hU le

theorem Fast.legal {a : I → K.Wire} {U : ∀ i, C.Zone (a i)} (hU : q.Fast d U)
    (ha : Legal a) : Legal U := by
  suffices h : ∀ (I_1 : Probe) (x : NSA.Obj.El ↑I_1 → NSA.Obj.El I), Plot x → Plot fun i => U (x i) from fun I_1 => plot_fun fun J r x a => h J x a
  refine fun P g hg => (?_ : Plot fun i => U (g i))
  apply plot_iff_legal.mpr
  exact q.sparse (by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (ha J) (Plot.app (Plot.asLegal hg J) a_1)) (hU.pull g hg.internal)

variable {P : Probe} (g : I → P)
  (a b : P → K.Wire) {U : ∀ i, C.Zone (a (g i))}

theorem Fast.product {V : ∀ i, C.Zone (b (g i))}
    (hU : q.Fast d U) (hV : q.Fast d V)
    (hg : IsInternal g := by first | assumption | fail)
    (ha : Legal a) (hb : Legal b) :
    q.Fast (fun i => d i + 4) (fun i => (U i).prod (V i)) :=
  q.prod g hg ha hb hU hV

theorem Fast.image (f : ∀ p, K.Arr (a p) (b p)) (hU : q.Fast d U)
    (hg : IsInternal g := by first | assumption | fail)
    (ha : Legal a) (hb : Legal b)
    (hf : Legal f) :
    q.Fast (fun i => d i + 4) (fun i => (U i).image (f (g i))) :=
  (q.imageKer g f hg ha hb hf hU).1

theorem Fast.ker (f : ∀ p, K.Arr (a p) (b p)) (hU : q.Fast d U)
    (hg : IsInternal g := by first | assumption | fail)
    (ha : Legal a) (hb : Legal b)
    (hf : Legal f) :
    q.Fast (fun i => d i + 4) (fun i => (U i).ker (f (g i))) :=
  (q.imageKer g f hg ha hb hf hU).2

theorem Fast.sup {V : ∀ i, C.Zone (a (g i))}
    (hU : q.Fast d U) (hV : q.Fast d V)
    (hg : IsInternal g := by first | assumption | fail) (ha : Legal a) :
    q.Fast (fun i => d i + 8) (fun i => U i ⊔ V i) :=
  ((hU.product (ha := by exact fun I => ha I) (hb := by exact fun I => ha I) g a a hV).image (ha := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Knobs.Coherent.legal_prod J) (Plot.app (ha J) a_1)) (Plot.app (ha J) a_1))
     (hb := by exact fun I => ha I) (hf := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Knobs.legal_add J) (Plot.app (ha J) a_1)) g _ a (fun _ => Knobs.add _)).relax (by intro; linarith)

theorem Fast.inf {V : ∀ i, C.Zone (a (g i))}
    (hU : q.Fast d U) (hV : q.Fast d V)
    (hg : IsInternal g := by first | assumption | fail) (ha : Legal a) :
    q.Fast (fun i => d i + 12) (fun i => U i ⊓ V i) :=
  (((hU.product (ha := by exact fun I => ha I) (hb := by exact fun I => ha I) g a a hV).ker (ha := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Knobs.Coherent.legal_prod J) (Plot.app (ha J) a_1)) (Plot.app (ha J) a_1))
     (hb := by exact fun I => ha I) (hf := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Knobs.legal_sub J) (Plot.app (ha J) a_1)) g _ a (fun _ => Knobs.sub _)).image
     (ha := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Knobs.Coherent.legal_prod J) (Plot.app (ha J) a_1)) (Plot.app (ha J) a_1)) (hb := by exact fun I => ha I)
     (hf := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Knobs.Coherent.legal_fst J) (Plot.app (ha J) a_1)) (Plot.app (ha J) a_1))
    g (fun p => Knobs.prod (a p) (a p)) a (fun _ => Knobs.fst _ _)).relax (by intro; linarith)

theorem Fast.whereIn (f : ∀ p, K.Arr (a p) (b p)) {V : ∀ i, C.Zone (b (g i))}
    (hU : q.Fast d U) (hV : q.Fast d V)
    (hg : IsInternal g := by first | assumption | fail)
    (ha : Legal a) (hb : Legal b)
    (hf : Legal f) :
    q.Fast (fun i => d i + 12) (fun i => (U i).whereIn (f (g i)) (V i)) :=
  (((hU.product (ha := by exact fun I => ha I) (hb := by exact fun I => hb I) g a b hV).ker (ha := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Knobs.Coherent.legal_prod J) (Plot.app (ha J) a_1)) (Plot.app (hb J) a_1))
    (hb := by exact fun I => hb I) (hf := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_hsub J) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J) (Plot.app (ha J) a_1)) (Plot.app
                                               (hb J) a_1))) (Plot.app (hb J) a_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J) (Plot.app (ha J) a_1))
                                               (Plot.app (hb J) a_1))) (Plot.app (ha J) a_1)) (Plot.app (hb J) a_1)) (Plot.app (hf J) a_1)) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J) (Plot.app (ha J) a_1)) (Plot.app (hb J) a_1))))
                                               (Plot.app (Plot.app (Knobs.Coherent.legal_snd J) (Plot.app (ha J) a_1)) (Plot.app (hb J) a_1))) g _ b
    (fun p => (f p).comp (Knobs.fst ..) - Knobs.snd _ _)).image (ha := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Knobs.Coherent.legal_prod J) (Plot.app (ha J) a_1)) (Plot.app (hb J) a_1)) (hb := by exact fun I => ha I) (hf := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Knobs.Coherent.legal_fst J) (Plot.app (ha J) a_1)) (Plot.app (hb J) a_1))
    g (fun p => Knobs.prod (a p) (b p)) a (fun _ => Knobs.fst _ _)).relax (by intro; linarith)

theorem fast_pi (q : Compiler C) {D : P → Obj.{0}} [∀ p, G.Small (D p)]
    (A : ∀ p, D p → K.Wire) (U : ∀ i k, C.Zone (A (g i) k))
    (hd : ∀ i, 0 ≤ d i)
    (h : ∀ {J : Obj.{3}} (u : J → I) (_ : IsInternal u)
       (k : ∀ j, D (g (u j))), Boxed k →
       q.Fast (fun j => d (u j)) (fun j => U (u j) (k j)))
    (hg : IsInternal g := by first | assumption | fail)
    (hD : Legal D) (hA : Legal A) :
    q.Fast (fun i => d i + 4) (fun i => Zone.pi (U i)) := by
  have leg (i) : Legal (U i) := by
    suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → NSA.Obj.El (D (g i))), Plot x → Plot fun i_1 => U i (x i_1) from fun I => plot_fun fun J r x a => p4h J x a
    refine fun Q k hk => (?_ : Plot fun i_1 => U i (k i_1))
    exact plot_iff_legal.mpr
      ((h (fun _ => i) (by (set_option backward.isDefEq.respectTransparency false in
                            have qq41 := fun (qq1 : ShelfModel.Stage) => have qq39 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 Q.obj qq2) => have qq37 := (fun (qq4 : ShelfModel.Sample → Type 3) (qq5 : Rep qq1 I qq4) =>
                              have qq36 := (fun (qq6 : Reidx qq1) (qq7 : (i : ShelfModel.Sample) → qq4 (qq6.run i)) (qq8 : Rep qq6.stage i qq7) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                              (Type 3)) _ Q.obj _ (fun i => qq2 (qq6.run i)) (@Transfer.Prog.models_empty qq6.stage) (Rep.reidx qq3 qq6) :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _
                              (fun i => qq4 (qq6.run i)) qq9 (Rep.reidx qq5 qq6) :); have qq11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq10 :); have qq30 := (fun (qq12 : NSA.Obj.El (Arr Q.obj I)) (qq13 : Reidx qq6.stage)
                              (qq14 : (i : ShelfModel.Sample) → qq2 (qq6.run (qq13.run i)) → qq4 (qq6.run (qq13.run i))) (qq15 : Rep qq13.stage qq12 qq14) => have qq28 := (fun (qq16 : NSA.Obj.El Q.obj) (qq17 : Reidx qq13.stage)
                              (qq18 : (i : ShelfModel.Sample) → qq2 (qq6.run (qq13.run (qq17.run i)))) (qq19 : Rep qq17.stage qq16 qq18) => have qq20 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq6) qq13) qq17 :);
                              have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ Q.obj _ (fun i => qq2 (qq6.run (qq13.run (qq17.run i)))) (@Transfer.Prog.models_empty qq17.stage) qq20 :);
                              have qq22 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq6) qq13) qq17 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq4 (qq6.run (qq13.run
                              (qq17.run i)))) qq21 qq22 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Q.obj I) _ qq12 _ (fun i => qq14 (qq17.run i)) qq23 (Rep.reidx qq15 qq17) :);
                              have qq25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Q.obj _ qq16 _ qq18 qq24 qq19 :); have qq26 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Q.obj I qq12 qq16) _ qq25 :); (Transfer.tr_eq _ _ _
                              (ieval qq12 qq16) _ _ (Rep.reidx (Rep.reidx qq8 qq13) qq17) qq26 :) :); (Transfer.tr_all _ _ (fun i_1 => i = ieval qq12 i_1) (fun i i_1 => qq7 (qq13.run i) = qq14 i i_1) (Rep.reidx
                              (Rep.reidx qq3 qq6) qq13) qq28 :) :); have qq31 := (@Transfer.tr_ex qq6.stage (Arr Q.obj I) (fun i => qq2 (qq6.run i) → qq4 (qq6.run i)) (fun g => ∀ (i_1 : NSA.Obj.El Q.obj), i = ieval g i_1) (fun i g =>
                              ∀ (i_1 : qq2 (qq6.run i)), qq7 i = g i_1) qq11 qq30 :); have qq34 := (fun (qq32 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq6.run qq32)) (qq4 (qq6.run qq32)) (fun i => qq7 qq32) :);
                              (Transfer.doneBase qq6.stage _ (Transfer.finish _ _ qq31 qq34) :) :); (Transfer.discharge _ _ _ _ _ qq5 qq36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq37 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq39 :)
                            exact AutoInt.of_spec (Transfer.doneClose _ _ qq41))) k hk.asLegal.isBoxed).legal (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (hA J) (legal_auto (g i) J)) (Plot.app (Plot.asLegal hk J) a)))
  simp only [Zone.pi, if_pos (And.intro
    (show Legal (A (g _)) from fun I => plot_fun fun J r x a => Plot.app (Plot.app (hA J) (legal_auto (g _) J)) a) (leg _))]
  exact q.pi g U hg hD hA hd h

end Compiler
