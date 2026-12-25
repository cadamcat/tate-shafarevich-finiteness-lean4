-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Spool
public import OAI.NumberTheory.EllipticRank.Low.Theater

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

namespace Spool

variable {s : Spool h}

section
open Extend
variable {I : NSA.Obj.{3}} {D : I → NSA.Obj.{0}} {A : ∀ i, D i → r.sig.Wire}

def Round (s : Spool h) (U : ∀ i k, Film h (A i k)) :=
  ∀ ⦃K : NSA.Obj.{3}⦄ (u : K → I), IsInternal u →
    ∀ k : ∀ x, D (u x), Boxed k → s.Stock (fun x => U (u x) (k x))

theorem round_choose (d : IsInternal D)
    (R : ∀ i k, Film h (A i k) → Prop)
    (H : ∃ V, s.Stock V ∧ ∀ i : Extend D, R (index i) (d.slot i) (V i)) :
    ∃ U, s.Round U ∧ ∀ i k, R i k (U i k) := by
  obtain ⟨V,hV,g⟩ := H
  let U : ∀ i k, Film h (A i k) := d.curry V
  refine ⟨U,?_,?_⟩
  · intro K u hu k hk
    let Goal (p : K → Σ i, D i) := s.Stock (fun x => U (p x).1 (p x).2)
    change Goal (fun x => ⟨u x,k x⟩)
    rw [← funext (fun x => d.slot_pair (u x) (k x))]
    dsimp [Goal,U]
    simp only [IsInternal.curry_slot]
    exact hV.pull _ (d.pair_internal hu hk)
  · rw [d.forall_slot]
    simpa only [U, IsInternal.curry_slot] using g

variable {U : ∀ i k, Film h (A i k)}

theorem Round.legal (hU : s.Round U) (i) (hA : Legal (A i)) : Legal (U i) := by
  suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → NSA.Obj.El (D i)), Plot x → Plot fun i_1 => U i (x i_1) from fun I => plot_fun fun J r x a => p4h J x ‹Plot x›
  refine fun K k hk => (?_ : Plot fun i_1 => U i (k i_1))

  exact plot_iff_legal.mpr ((hU (fun _ => i) (by (set_option backward.isDefEq.respectTransparency false in
                                                  have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 K.obj q2) => have q35 := (fun (q4 : ShelfModel.Sample → Type 3)
                                                    (q5 : Rep q1 I q4) => have q34 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → q4 (q6.run i)) (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                    (GermKit.U.standard (Type 3)) _ K.obj _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                    (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q6.run i)) q9 (Rep.reidx q5 q6) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q28 := (fun
                                                    (q12 : NSA.Obj.El (Arr K.obj I)) (q13 : Reidx q6.stage) (q14 : (i : ShelfModel.Sample) → q2 (q6.run (q13.run i)) → q4 (q6.run (q13.run i))) (q15 : Rep q13.stage q12 q14) =>
                                                    have q26 := (fun (q16 : NSA.Obj.El K.obj) (q17 : Reidx q13.stage) (q18 : (i : ShelfModel.Sample) → q2 (q6.run (q13.run (q17.run i)))) (q19 : Rep q17.stage q16 q18) =>
                                                    have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ K.obj _ (fun i => q2 (q6.run (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage)
                                                    (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q6.run (q13.run
                                                    (q17.run i)))) q20 (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q13) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr K.obj I) _ q12 _ (fun i => q14
                                                    (q17.run i)) q21 (Rep.reidx q15 q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) K.obj _ q16 _ q18 q22 q19 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                                                    (@ieval._proof_1 K.obj I q12 q16) _ q23 :); (Transfer.tr_eq _ _ _ (ieval q12 q16) _ _ (Rep.reidx (Rep.reidx q8 q13) q17) q24 :) :); (Transfer.tr_all _ _ (fun i_1 => i = ieval q12 i_1)
                                                    (fun i i_1 => q7 (q13.run i) = q14 i i_1) (Rep.reidx (Rep.reidx q3 q6) q13) q26 :) :); have q29 := (@Transfer.tr_ex q6.stage (Arr K.obj I) (fun i => q2 (q6.run i) → q4 (q6.run i))
                                                    (fun g => ∀ (i_1 : NSA.Obj.El K.obj), i = ieval g i_1) (fun i g => ∀ (i_1 : q2 (q6.run i)), q7 i = g i_1) q11 q28 :); have q32 := (fun (q30 : ShelfModel.Sample) => @AutoInt.solve (q2
                                                    (q6.run q30)) (q4 (q6.run q30)) (fun i => q7 q30) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q29 q32) :) :); (Transfer.discharge _ _ _ _ _ q5 q34 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q37 :)
                                                  exact AutoInt.of_spec (Transfer.doneClose _ _ q39))) k hk.asLegal.isBoxed).legal (by exact fun I => plot_fun fun J r_1 x a => Plot.app (hA J) (Plot.app (Plot.asLegal hk J) ‹Plot x›)))

theorem Round.script_pi (hU : s.Round U) (i) [r.L.Small (D i)] (hA : Legal (A i)) :
    s.Script (Film.pi (U i)) :=
  s.pi hA (hU.legal i hA) (fun k =>
    (hU (fun _ : Probe.solo => i) (by (set_option backward.isDefEq.respectTransparency false in
                                       let q7 := Probe.solo.obj
                                       have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) => have q33 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                         (q6 : Rep q4.stage i q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q7 _ (fun i => PUnit.{4}) (@Transfer.Prog.models_empty q4.stage)
                                         (@Transfer.tr_std q4.stage (Type 3) (PUnit.{4})) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q4.run i)) q8 (Rep.reidx q3 q4) :);
                                         have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q27 := (fun (q11 : NSA.Obj.El (Arr q7 I)) (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → PUnit.{4} → q2
                                         (q4.run (q12.run i))) (q14 : Rep q12.stage q11 q13) => have q25 := (fun (q15 : NSA.Obj.El q7) (q16 : Reidx q12.stage) (q17 : ShelfModel.Sample → PUnit.{4}) (q18 : Rep q16.stage q15 q17) =>
                                         have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q7 _ (fun i => PUnit.{4}) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage (Type 3)
                                         (PUnit.{4})) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q4.run (q12.run (q16.run i)))) q19 (Rep.reidx (Rep.reidx
                                         (Rep.reidx q3 q4) q12) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q7 I) _ q11 _ (fun i => q13 (q16.run i)) q20 (Rep.reidx q14 q16) :);
                                         have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ q15 _ q17 q21 q18 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 I q11 q15) _ q22 :); (Transfer.tr_eq _ _ _
                                         (ieval q11 q15) _ _ (Rep.reidx (Rep.reidx q6 q12) q16) q23 :) :); (@Transfer.tr_all q12.stage q7 (fun i => PUnit.{4}) (fun i_1 => i = ieval q11 i_1) (fun i i_1 => q5 (q12.run i) = q13 i i_1)
                                         (@Transfer.tr_std q12.stage (Type 3) (PUnit.{4})) q25 :) :); have q28 := (@Transfer.tr_ex q4.stage (Arr q7 I) (fun i => PUnit.{4} → q2 (q4.run i)) (fun g => ∀ (i_1 : NSA.Obj.El q7), i = ieval g i_1)
                                         (fun i g => ∀ (i_1 : PUnit.{4}), q5 i = g i_1) q10 q27 :); have q31 := (fun (q29 : ShelfModel.Sample) => @AutoInt.solve (PUnit.{4}) (q2 (q4.run q29)) (fun i => q5 q29) :);
                                         (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q28 q31) :) :); (Transfer.discharge _ _ _ _ _ q3 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q34 :)
                                       exact AutoInt.of_spec (Transfer.doneClose _ _ q36))) (fun _ => k)
      ((isInternal_const ..).boxed)).script (std PUnit.unit))

end

theorem lag_pi {I : NSA.Obj.{3}} {P : Probe} (g : I → P) (hg : IsInternal g)
    {D : P → NSA.Obj.{0}} [∀ p, r.L.Small (D p)]
    (A : ∀ p, D p → r.sig.Wire) (hD : Legal D) (hA : Legal A)
    {U : ∀ i k, Film h (A (g i) k)}
    (hU : s.Round U) :
    s.Stock (fun i => s.lag (Film.pi (U i))) :=
  lag_stock (hA := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J) (Plot.app (hD J) ‹Plot x›)) (plot_proof fun i => arLow)) (Plot.app (hA J) ‹Plot x›)) g (fun p => Knobs.pi (A p))
    (Rush.pi (hD := by exact fun I => hD I) (hA := by exact fun I => hA I) g A U (fun u hu k hk => (hU u hu k hk).rush)
      (fun i => hU.legal i (by exact fun I => Plot.app (hA I) (legal_auto (g i) I))) s.pos hg)
    (by intro; linarith) (fun i => hU.script_pi i (by exact fun I => Plot.app (hA I) (legal_auto (g i) I))) hg

theorem round_joint [Ready s t]
    {P : Probe} {D : P → NSA.Obj.{0}} [∀ p, Testable (D p)]
    {A : ∀ p, D p → r.sig.Wire} {U : ∀ p k, Film h (A p k)}
    (hD : Legal D) (hA : Legal A) (hU : Legal U)
    (all : ∀ p k, s.Dubs t (U p k)) :
    ∃ V : ∀ p k, Film h (A p k), s.Round V ∧ ∀ p k, (V p k).Same t (U p k) := by
  have d := hD.internal
  have l := d.boxed_slot.legal
  have l' := d.index_internal.legal
  exact round_choose d (fun i k v => v.Same t (U i k)) (Ready.joint (U := fun p => U (Extend.index p) (d.slot p)) (P := ⟨_,d.testable_extend⟩)
    (by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (hA J) (Plot.app (l' J) ‹Plot x›)) (Plot.app (l J) ‹Plot x›)) (by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (hU J) (Plot.app (l' J) ‹Plot x›)) (Plot.app
      (l J) ‹Plot x›)) (fun p => all _ _))

variable [Sized h t] [Ready s t]

set_option maxHeartbeats 4000000 in
theorem Cheap.io {U : Film h a} (hU : s.Cheap U) (f : r.sig.Arr a b) :
    s.Cheap (s.lag (U.image f)) ∧ s.Cheap (s.lag (U.ker f)) :=
  lag_io (hA := by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto a J) (hB := by exact fun I => plot_fun fun J r_1 x a => legal_auto b J) (hf := by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto f J) (fun i : Probe.solo => i)
    (fun _ => a) (fun _ => b) (fun _ => f)
    hU (by (set_option backward.isDefEq.respectTransparency false in
            have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
            have q2 := @Transfer.tr_std ShelfModel.Stage.first (Type 3) (PUnit.{4})
            let q3 := Probe.solo.obj
            have q4 := Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q1 q2
            have q5 := Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q4 q2
            have q6 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5
            let q8 := Arr q3 q3
            have q23 := fun (q7 : NSA.Obj.El q8) (q9 : Reidx ShelfModel.Stage.first) (q10 : ShelfModel.Sample → PUnit.{4} → PUnit.{4}) (q11 : Rep q9.stage q7 q10) => have q21 := (fun (q12 : NSA.Obj.El q3) (q13 : Reidx q9.stage)
              (q14 : ShelfModel.Sample → PUnit.{4}) (q15 : Rep q13.stage q12 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4})
              (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage (Type 3) (PUnit.{4})) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q16
              (@Transfer.tr_std q13.stage (Type 3) (PUnit.{4})) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q8 _ q7 _ (fun i => q10 (q13.run i)) q17 (Rep.reidx q11 q13) :); have q19 := (Transfer.Prog.models_push _
              (fun ρ => ρ.1.1.2) q3 _ q12 _ q14 q18 q15 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q3 q3 q7 q12) _ q19 :); (Transfer.tr_eq _ _ _ (ieval q7 q12) _ _ q15 q20 :) :);
              (@Transfer.tr_all q9.stage q3 (fun i => PUnit.{4}) (fun i => i = ieval q7 i) (fun i i_1 => i_1 = q10 i i_1) (@Transfer.tr_std q9.stage (Type 3) (PUnit.{4})) q21 :)
            have q24 := Transfer.tr_ex q8 _ (fun g => ∀ (i : NSA.Obj.El q3), i = ieval g i) (fun i g => ∀ (i : PUnit.{4}), i = g i) q6 q23
            have q26 := @AutoInt.solve (PUnit.{4}) (PUnit.{4}) (fun i => i)
            have q27 := Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q26)
            exact AutoInt.of_spec q27))

theorem Dubs.io {U : Film h a} (hU : s.Dubs t U) (f : r.sig.Arr a b) :
    s.Dubs t (U.image f) ∧ s.Dubs t (U.ker f) :=
  let ⟨_,hX,e⟩ := hU
  ⟨⟨_,(hX.io f).1,(Ready.lag (s.image f hX.script)).trans (e.image f)⟩,
   ⟨_,(hX.io f).2,(Ready.lag (s.ker f hX.script)).trans (e.ker f)⟩⟩

set_option maxHeartbeats 4000000 in
def bill (s : Spool h) (t : Tune r.G r.L) [Sized h t] [Ready s t] : Playbill h t where
  OK := s.Dubs t
  sat e k := k.of_same e
  bot := s.cheap_bot.dubs
  top := s.cheap_top.dubs
  image f hU := (hU.io f).1
  ker f hU := (hU.io f).2
  prod {a b U V} hU hV := by
    obtain ⟨X,hX,e⟩ := hU; obtain ⟨Y,hY,f⟩ := hV
    exact ⟨_, lag_prod (hA := by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto a J) (hB := by exact fun I => plot_fun fun J r_1 x a => legal_auto b J) (fun i : Probe.solo => i) (fun _ => a) (fun _ => b) hX hY (by 
                                                                                     (set_option backward.isDefEq.respectTransparency false in
                                                                                      have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                                      have q2 := @Transfer.tr_std ShelfModel.Stage.first (Type 3) (PUnit.{4})
                                                                                      let q3 := Probe.solo.obj
                                                                                      have q4 := Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q1 q2
                                                                                      have q5 := Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q4 q2
                                                                                      have q6 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5
                                                                                      let q8 := Arr q3 q3
                                                                                      have q23 := fun (q7 : NSA.Obj.El q8) (q9 : Reidx ShelfModel.Stage.first) (q10 : ShelfModel.Sample → PUnit.{4} → PUnit.{4}) (q11 : Rep q9.stage q7 q10) =>
                                                                                        have q21 := (fun (q12 : NSA.Obj.El q3) (q13 : Reidx q9.stage) (q14 : ShelfModel.Sample → PUnit.{4}) (q15 : Rep q13.stage q12 q14) =>
                                                                                        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4})
                                                                                        (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage (Type 3) (PUnit.{4})) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                        (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q16 (@Transfer.tr_std q13.stage (Type 3) (PUnit.{4})) :);
                                                                                        have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q8 _ q7 _ (fun i => q10 (q13.run i)) q17 (Rep.reidx q11 q13) :);
                                                                                        have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q3 _ q12 _ q14 q18 q15 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                        (@ieval._proof_1 q3 q3 q7 q12) _ q19 :); (Transfer.tr_eq _ _ _ (ieval q7 q12) _ _ q15 q20 :) :);
                                                                                        (@Transfer.tr_all q9.stage q3 (fun i => PUnit.{4}) (fun i => i = ieval q7 i) (fun i i_1 => i_1 = q10 i i_1) (@Transfer.tr_std q9.stage (Type 3)
                                                                                           (PUnit.{4})) q21 :)
                                                                                      have q24 := Transfer.tr_ex q8 _ (fun g => ∀ (i : NSA.Obj.El q3), i = ieval g i) (fun i g => ∀ (i : PUnit.{4}), i = g i) q6 q23
                                                                                      have q26 := @AutoInt.solve (PUnit.{4}) (PUnit.{4}) (fun i => i)
                                                                                      have q27 := Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q26)
                                                                                      exact AutoInt.of_spec q27)),
      (Ready.lag (s.prod hX.script hY.script)).trans (e.prod f)⟩
  pi {I} _ {A U} hA hU k := by
    obtain ⟨V,hV,e⟩ := round_joint (U := fun _ : Probe.solo => U)
      (by exact fun I_1 => plot_fun fun J r x a => legal_auto I J) (by exact fun I_1 => plot_fun fun J r x a => hA J) (by exact fun I_1 => plot_fun fun J r x a => hU J) (fun _ => k)
    let j : (Probe.solo : NSA.Obj) := std PUnit.unit
    exact ⟨_, (lag_pi (fun i : Probe.solo => i) (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                     have q2 := @Transfer.tr_std ShelfModel.Stage.first (Type 3) (PUnit.{4})
                                                     let q3 := Probe.solo.obj
                                                     have q4 := Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q1 q2
                                                     have q5 := Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q4 q2
                                                     have q6 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5
                                                     let q8 := Arr q3 q3
                                                     have q23 := fun (q7 : NSA.Obj.El q8) (q9 : Reidx ShelfModel.Stage.first) (q10 : ShelfModel.Sample → PUnit.{4} → PUnit.{4}) (q11 : Rep q9.stage q7 q10) => have q21 := (fun
                                                       (q12 : NSA.Obj.El q3) (q13 : Reidx q9.stage) (q14 : ShelfModel.Sample → PUnit.{4}) (q15 : Rep q13.stage q12 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                       (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage (Type 3) (PUnit.{4})) :);
                                                       have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q16 (@Transfer.tr_std q13.stage (Type 3) (PUnit.{4})) :);
                                                       have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q8 _ q7 _ (fun i => q10 (q13.run i)) q17 (Rep.reidx q11 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       ρ.1.1.2) q3 _ q12 _ q14 q18 q15 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q3 q3 q7 q12) _ q19 :); (Transfer.tr_eq _ _ _ (ieval q7 q12) _ _ q15 q20 :) :);
                                                       (@Transfer.tr_all q9.stage q3 (fun i => PUnit.{4}) (fun i => i = ieval q7 i) (fun i i_1 => i_1 = q10 i i_1) (@Transfer.tr_std q9.stage (Type 3) (PUnit.{4})) q21 :)
                                                     have q24 := Transfer.tr_ex q8 _ (fun g => ∀ (i : NSA.Obj.El q3), i = ieval g i) (fun i g => ∀ (i : PUnit.{4}), i = g i) q6 q23
                                                     have q26 := @AutoInt.solve (PUnit.{4}) (PUnit.{4}) (fun i => i)
                                                     have q27 := Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q26)
                                                     exact AutoInt.of_spec q27))
        (fun _ => A) (by exact fun I_1 => plot_fun fun J r x a => legal_auto I J) (by exact fun I_1 => plot_fun fun J r x a => hA J) hV).cheap j,
      (Ready.lag (hV.script_pi j hA)).trans (Film.Same.pi hA (hV.legal j hA) hU (e j))⟩
  Stock := s.Stock

abbrev low (s : Spool h) (t : Tune r.G r.L) [Sized h t] [Ready s t] : HX r.L r.sig :=
  (s.bill t).theater

end Spool
