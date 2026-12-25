-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Read
public import OAI.NumberTheory.EllipticRank.Oracle.Ops
public import OAI.NumberTheory.RankCircuits.Rich.Optimization

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

variable {s : Spool h}

def Fed (s : Spool h) {I : NSA.Obj.{3}} {A : I → r.sig.Wire}
    (U : ∀ i, Film h (A i)) :=
  ∃ d, s.compiler.Fast d (fun i => (U i).montage.zone)

theorem Fed.pull {I : NSA.Obj.{3}} {A : I → r.sig.Wire} {U : ∀ i, Film h (A i)}
    (hU : Fed s U) {K : NSA.Obj.{3}} (g : K → I) (hg : IsInternal g) :
    Fed s (fun k => U (g k)) :=
  let ⟨_,w⟩ := hU
  ⟨_,w.pull g hg⟩

namespace Film

def gap (U V : Film h a) (t : Tune r.G r.L) :=
  (U.len t - (U ⊓ V).len t) + (V.len t - (V ⊓ U).len t)

variable [Sized h t]

theorem le_gap (U V : Film h a) : U.Same t V ↔ U.gap V t ≤ 0 := by
  have m (U V : Film h a) : (U ⊓ V).len t ≤ U.len t :=
    Film.len_mono (.of_le (by rw [montage_inf]; exact inf_le_left))
  rw [Same, EqAt, incl_top, incl_top]
  unfold gap
  constructor
  · rintro ⟨_,_⟩; linarith
  · intro _; constructor <;> linarith [m U V,m V U]

end Film

section
variable {I : NSA.Obj.{3}} {P : Probe} (g : I → P) (A : P → r.sig.Wire)
  {U V : ∀ i, Film h (A (g i))}

theorem Spool.Stock.fed (hU : s.Stock U) (hg : IsInternal g) (hA : Legal A) : Fed s U :=
  ⟨_,hU.rush.montage (hA := by exact fun I => hA I) g A hg _ s.cap_nonneg s.capped⟩

theorem Fed.inf (hU : Fed s U) (hV : Fed s V) (hg : IsInternal g) (hA : Legal A) :
    Fed s (fun i => U i ⊓ V i) := by
  obtain ⟨d,u⟩ := hU; obtain ⟨e,v⟩ := hV
  simp only [Fed, Film.montage_inf, Sub.zone_inf]
  exact ⟨_,(u.relax (fun i => le_max_left _ (e i))).inf (ha := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_wire J) (Plot.app (Hall.legal_box h J) (Plot.app (hA J) ‹Plot x›))) g (fun p => (h.box (A p)).wire)
    (v.relax (fun i => le_max_right _ _)) hg⟩

variable [Sized h t]

theorem Fed.length (hU : Fed s U) (low : Oracle.Low r.L) (hg : IsInternal g)
    (hA : Legal A) :
    TwoWay (fun i => (U i).len t) :=
  let ⟨_,u⟩ := hU
  s.compiler.twoWay (hA := by exact fun I => hA I) g A u low hg

theorem Fed.penalty (hU : Fed s U) (hV : Fed s V)
    (low : Oracle.Low r.L) (hg : IsInternal g) (hA : Legal A) :
    Penalty (fun i => (U i).gap (V i) t) := by
  simp only [Penalty, Film.gap, neg_add, sub_eq_add_neg, neg_neg]
  exact Reward.add (Reward.add (hU.length g A low hg hA).2
      ((hU.inf g A hV hg hA).length g A low hg hA).1)
    (Reward.add (hV.length g A low hg hA).2
      ((hV.inf g A hU hg hA).length g A low hg hA).1)
end

namespace Spool

/-- Film tokens covering the lag operator. -/
structure Shelf (s : Spool h) {P : Probe} (A : P → r.sig.Wire) where
  T : NSA.Obj.{3}
  ne : Nonempty T
  give : ∀ p, T → Film h (A p)
  stock {I : NSA.Obj.{3}} (g : I → P) (k : I → T) :
    IsInternal g → IsInternal k → s.Stock (fun i => give (g i) (k i))
  cover {I : NSA.Obj.{3}} (g : I → P) {U : ∀ i, Film h (A (g i))} :
    IsInternal g → s.Stock U →
    ∃ k : I → T, IsInternal k ∧ ∀ i, give (g i) (k i) = s.lag (U i)

namespace Shelf
variable {P : Probe} {A : P → r.sig.Wire} (m : Shelf s A)

theorem cheap (p k) : s.Cheap (m.give p k) :=
  m.stock (fun _ => p) (fun _ => k) (by (set_option backward.isDefEq.respectTransparency false in
                                         let q11 := Arr Probe.solo.obj P.obj
                                         have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q33 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                           (q6 : Rep q4.stage p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ Probe.solo.obj _ (fun i => PUnit.{4}) (@Transfer.Prog.models_empty q4.stage)
                                           (@Transfer.tr_std q4.stage (Type 3) (PUnit.{4})) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q4.run i)) q7
                                           (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q27 := (fun (q10 : NSA.Obj.El q11) (q12 : Reidx q4.stage)
                                           (q13 : (i : ShelfModel.Sample) → PUnit.{4} → q2 (q4.run (q12.run i))) (q14 : Rep q12.stage q10 q13) => have q25 := (fun (q15 : NSA.Obj.El Probe.solo.obj) (q16 : Reidx q12.stage)
                                           (q17 : ShelfModel.Sample → PUnit.{4}) (q18 : Rep q16.stage q15 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ Probe.solo.obj _ (fun i =>
                                           PUnit.{4}) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage (Type 3) (PUnit.{4})) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                           (Type 3)) _ P.obj _ (fun i => q2 (q4.run (q12.run (q16.run i)))) q19 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                           ρ.1.2 → ρ.2) q11 _ q10 _ (fun i => q13 (q16.run i)) q20 (Rep.reidx q14 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Probe.solo.obj _ q15 _ q17 q21 q18 :);
                                           have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Probe.solo.obj P.obj q10 q15) _ q22 :); (Transfer.tr_eq _ _ _ (ieval q10 q15) _ _ (Rep.reidx (Rep.reidx q6 q12) q16) q23 :) :);
                                           (@Transfer.tr_all q12.stage Probe.solo.obj (fun i => PUnit.{4}) (fun i => p = ieval q10 i) (fun i i_1 => q5 (q12.run i) = q13 i i_1) (@Transfer.tr_std q12.stage (Type 3) (PUnit.{4})) q25 :) :);
                                           have q28 := (@Transfer.tr_ex q4.stage q11 (fun i => PUnit.{4} → q2 (q4.run i)) (fun g => ∀ (i : NSA.Obj.El Probe.solo.obj), p = ieval g i) (fun i g => ∀ (i_1 : PUnit.{4}), q5 i = g i_1) q9 q27 :);
                                           have q31 := (fun (q29 : ShelfModel.Sample) => @AutoInt.solve (PUnit.{4}) (q2 (q4.run q29)) (fun i => q5 q29) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q28 q31) :) :);
                                           (Transfer.discharge _ _ _ _ _ q3 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q34 :)
                                         exact AutoInt.of_spec (Transfer.doneClose _ _ q36))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                   let q11 := Arr Probe.solo.obj m.T
                                                                                                   have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 m.T q2) => have q33 := (fun
                                                                                                     (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage k q5) => have q7 := (Transfer.Prog.models_push _
                                                                                                     (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ Probe.solo.obj _ (fun i => PUnit.{4}) (@Transfer.Prog.models_empty q4.stage)
                                                                                                     (@Transfer.tr_std q4.stage (Type 3) (PUnit.{4})) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                                     (Type 3)) _ m.T _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                     ρ.1.2 → ρ.2) _ _ q8 :); have q27 := (fun (q10 : NSA.Obj.El q11) (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → PUnit.{4} → q2
                                                                                                     (q4.run (q12.run i))) (q14 : Rep q12.stage q10 q13) => have q25 := (fun (q15 : NSA.Obj.El Probe.solo.obj) (q16 : Reidx q12.stage)
                                                                                                     (q17 : ShelfModel.Sample → PUnit.{4}) (q18 : Rep q16.stage q15 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                                     (GermKit.U.standard (Type 3)) _ Probe.solo.obj _ (fun i => PUnit.{4}) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage
                                                                                                     (Type 3) (PUnit.{4})) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q2
                                                                                                     (q4.run (q12.run (q16.run i)))) q19 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q16) :); have q21 := (Transfer.Prog.models_push _
                                                                                                     (fun ρ => ρ.1.2 → ρ.2) q11 _ q10 _ (fun i => q13 (q16.run i)) q20 (Rep.reidx q14 q16) :); have q22 := (Transfer.Prog.models_push _
                                                                                                     (fun ρ => ρ.1.1.2) Probe.solo.obj _ q15 _ q17 q21 q18 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                     (@ieval._proof_1 Probe.solo.obj m.T q10 q15) _ q22 :); (Transfer.tr_eq _ _ _ (ieval q10 q15) _ _ (Rep.reidx
                                                                                                     (Rep.reidx q6 q12) q16) q23 :) :); (@Transfer.tr_all q12.stage Probe.solo.obj (fun i => PUnit.{4}) (fun i => k = ieval q10 i) (fun i i_1 =>
                                                                                                     q5 (q12.run i) = q13 i i_1) (@Transfer.tr_std q12.stage (Type 3) (PUnit.{4})) q25 :) :); have q28 := (@Transfer.tr_ex q4.stage q11
                                                                                                     (fun i => PUnit.{4} → q2 (q4.run i)) (fun g => ∀ (i : NSA.Obj.El Probe.solo.obj), k = ieval g i) (fun i g =>
                                                                                                     ∀ (i_1 : PUnit.{4}), q5 i = g i_1) q9 q27 :); have q31 := (fun (q29 : ShelfModel.Sample) => @AutoInt.solve (PUnit.{4}) (q2 (q4.run q29))
                                                                                                     (fun i => q5 q29) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q28 q31) :) :); (Transfer.discharge _ _ _ _ _ q3 q33 :) :);
                                                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q34 :)
                                                                                                   exact AutoInt.of_spec (Transfer.doneClose _ _ q36)))

theorem get_lag (p) {V : Film h (A p)} (hV : s.Cheap V) :
    ∃ k, m.give p k = s.lag V :=
  let ⟨_,_,e⟩ := m.cover (fun _ : Probe.solo => p) (by (set_option backward.isDefEq.respectTransparency false in
                                                        let q11 := Arr Probe.solo.obj P.obj
                                                        have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q33 := (fun (q4 : Reidx q1)
                                                          (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ Probe.solo.obj _
                                                          (fun i => PUnit.{4}) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage (Type 3) (PUnit.{4})) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                          (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q27 := (fun
                                                          (q10 : NSA.Obj.El q11) (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → PUnit.{4} → q2 (q4.run (q12.run i))) (q14 : Rep q12.stage q10 q13) => have q25 := (fun
                                                          (q15 : NSA.Obj.El Probe.solo.obj) (q16 : Reidx q12.stage) (q17 : ShelfModel.Sample → PUnit.{4}) (q18 : Rep q16.stage q15 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Type 3) (GermKit.U.standard (Type 3)) _ Probe.solo.obj _ (fun i => PUnit.{4}) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage (Type 3) (PUnit.{4})) :);
                                                          have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q4.run (q12.run (q16.run i)))) q19 (Rep.reidx (Rep.reidx
                                                          (Rep.reidx q3 q4) q12) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ q10 _ (fun i => q13 (q16.run i)) q20 (Rep.reidx q14 q16) :);
                                                          have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Probe.solo.obj _ q15 _ q17 q21 q18 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
                                                          (@ieval._proof_1 Probe.solo.obj P.obj q10 q15) _ q22 :); (Transfer.tr_eq _ _ _ (ieval q10 q15) _ _ (Rep.reidx (Rep.reidx q6 q12) q16) q23 :) :);
                                                          (@Transfer.tr_all q12.stage Probe.solo.obj (fun i => PUnit.{4}) (fun i => p = ieval q10 i) (fun i i_1 => q5 (q12.run i) = q13 i i_1) (@Transfer.tr_std q12.stage (Type 3)
                                                          (PUnit.{4})) q25 :) :); have q28 := (@Transfer.tr_ex q4.stage q11 (fun i => PUnit.{4} → q2 (q4.run i)) (fun g => ∀ (i : NSA.Obj.El Probe.solo.obj), p = ieval g i) (fun i g =>
                                                          ∀ (i_1 : PUnit.{4}), q5 i = g i_1) q9 q27 :); have q31 := (fun (q29 : ShelfModel.Sample) => @AutoInt.solve (PUnit.{4}) (q2 (q4.run q29)) (fun i => q5 q29) :);
                                                          (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q28 q31) :) :); (Transfer.discharge _ _ _ _ _ q3 q33 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q34 :)
                                                        exact AutoInt.of_spec (Transfer.doneClose _ _ q36))) hV
  ⟨_, e (std PUnit.unit)⟩

variable [Sized h t]

include m in
theorem fit (low : Oracle.Low r.L)
    (delay : ∀ {x} {V : Film h x}, s.Script V → (s.lag V).Same t V)
    (hA : Legal A) {U : ∀ p, Film h (A p)}
    (fed : Fed s U)
    (ok : ∀ p, s.Dubs t (U p)) :
    ∃ V : ∀ p, Film h (A p), s.Stock V ∧ ∀ p, (V p).Same t (U p) := by
  have st := m.stock ifst isnd (by (set_option backward.isDefEq.respectTransparency false in
                                    let q6 := ProdObj P.obj m.T
                                    let q14 := Arr q6 P.obj
                                    have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                      (Type 3)) _ P.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q43 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 m.T q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                      (GermKit.U.standard (Type 3)) _ m.T _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                      (GermKit.U.standard (Type 3)) _ q6 _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                      (Type 3)) _ P.obj _ q2 q10 q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q37 := (fun (q13 : NSA.Obj.El q14) (q15 : Reidx q1)
                                      (q16 : (i : ShelfModel.Sample) → q2 (q15.run i) × q4 (q15.run i) → q2 (q15.run i)) (q17 : Rep q15.stage q13 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                      (Type 3)) _ P.obj _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                      (Type 3)) _ m.T _ (fun i => q4 (q15.run i)) q18 (Rep.reidx q5 q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q35 := (fun (q21 : NSA.Obj.El q6)
                                      (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2 (q15.run (q22.run i)) × q4 (q15.run (q22.run i))) (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                      (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q15) q22) :); have q26 := (Transfer.Prog.models_push _
                                      (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4 (q15.run (q22.run i))) q25 (Rep.reidx (Rep.reidx q5 q15) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                      ρ.1.2 × ρ.2) q6 _ q21 _ q23 q26 q24 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 P.obj m.T q21) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                      (GermKit.U.standard (Type 3)) _ q6 _ (fun i => q2 (q15.run (q22.run i)) × q4 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q26) :);
                                      have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q15.run (q22.run i))) q29 (Rep.reidx (Rep.reidx q3 q15) q22) :);
                                      have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ q13 _ (fun i => q16 (q22.run i)) q30 (Rep.reidx q17 q22) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
                                      ρ.1.1.2) q6 _ q21 _ q23 q31 q24 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 P.obj q13 q21) _ q32 :); (Transfer.tr_eq _ _ (ifst q21) (ieval q13 q21) _ _ q28 q33 :) :);
                                      (Transfer.tr_all q6 _ (fun i => ifst i = ieval q13 i) (fun i i_1 => i_1.1 = q16 i i_1) q20 q35 :) :); have q38 := (@Transfer.tr_ex q1 q14 (fun i => q2 i × q4 i → q2 i) (fun g =>
                                      ∀ (i : NSA.Obj.El q6), ifst i = ieval g i) (fun i g => ∀ (i_1 : q2 i × q4 i), i_1.1 = g i_1) q12 q37 :); have q41 := (fun (q39 : ShelfModel.Sample) => @AutoInt.solve (q2 q39 × q4 q39)
                                      (q2 q39) Prod.fst :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q38 q41) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q43 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q45 :)
                                    exact AutoInt.of_spec (Transfer.doneClose _ _ q47))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                              let q6 := ProdObj P.obj m.T
                                                                                              let q14 := Arr q6 m.T
                                                                                              have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) =>
                                                                                                have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                                have q43 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 m.T q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                                (GermKit.U.standard (Type 3)) _ m.T _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :);
                                                                                                have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q6 _ (fun i => q2 i × q4 i)
                                                                                                (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                                (Type 3)) _ m.T _ q4 q10 q5 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q37 := (fun
                                                                                                (q13 : NSA.Obj.El q14) (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q2 (q15.run i) × q4 (q15.run i) → q4 (q15.run i))
                                                                                                (q17 : Rep q15.stage q13 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2
                                                                                                (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                                (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4 (q15.run i)) q18 (Rep.reidx q5 q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                ρ.1.2 × ρ.2) _ _ q19 :); have q35 := (fun (q21 : NSA.Obj.El q6) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2 (q15.run
                                                                                                (q22.run i)) × q4 (q15.run (q22.run i))) (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                                (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx
                                                                                                (Rep.reidx q3 q15) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4
                                                                                                (q15.run (q22.run i))) q25 (Rep.reidx (Rep.reidx q5 q15) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                ρ.1.2 × ρ.2) q6 _ q21 _ q23 q26 q24 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 P.obj m.T q21) _ q27 :);
                                                                                                have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q6 _ (fun i => q2 (q15.run (q22.run i)) × q4 (q15.run
                                                                                                (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q26) :); have q30 := (Transfer.Prog.models_push _
                                                                                                (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4 (q15.run (q22.run i))) q29 (Rep.reidx (Rep.reidx q5 q15) q22) :);
                                                                                                have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ q13 _ (fun i => q16 (q22.run i)) q30 (Rep.reidx q17 q22) :);
                                                                                                have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q21 _ q23 q31 q24 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                (@ieval._proof_1 q6 m.T q13 q21) _ q32 :); (Transfer.tr_eq _ _ (isnd q21) (ieval q13 q21) _ _ q28 q33 :) :); (Transfer.tr_all q6 _ (fun i =>
                                                                                                isnd i = ieval q13 i) (fun i i_1 => i_1.2 = q16 i i_1) q20 q35 :) :); have q38 := (@Transfer.tr_ex q1 q14 (fun i => q2 i × q4 i → q4 i)
                                                                                                (fun g => ∀ (i : NSA.Obj.El q6), isnd i = ieval g i) (fun i g => ∀ (i_1 : q2 i × q4 i), i_1.2 = g i_1) q12 q37 :); have q41 := (fun
                                                                                                (q39 : ShelfModel.Sample) => @AutoInt.solve (q2 q39 × q4 q39) (q4 q39) Prod.snd :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q38 q41) :) :);
                                                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q43 :) :);
                                                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q45 :)
                                                                                              exact AutoInt.of_spec (Transfer.doneClose _ _ q47)))
  obtain ⟨key,w⟩ := Reward.which_max (f := fun p k => -(m.give p k).gap (U p) t)
    m.ne ((st.fed ifst A (by (set_option backward.isDefEq.respectTransparency false in
                              let q6 := ProdObj P.obj m.T
                              let q14 := Arr q6 P.obj
                              have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                (Type 3)) _ P.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q43 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 m.T q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                (GermKit.U.standard (Type 3)) _ m.T _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                (Type 3)) _ q6 _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q2 q10 q3 :);
                                have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q37 := (fun (q13 : NSA.Obj.El q14) (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q2 (q15.run i) × q4 (q15.run i) → q2
                                (q15.run i)) (q17 : Rep q15.stage q13 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q15.run i))
                                (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4 (q15.run i)) q18
                                (Rep.reidx q5 q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q35 := (fun (q21 : NSA.Obj.El q6) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2 (q15.run
                                (q22.run i)) × q4 (q15.run (q22.run i))) (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q15.run (q22.run i)))
                                (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q15) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4 (q15.run
                                (q22.run i))) q25 (Rep.reidx (Rep.reidx q5 q15) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q6 _ q21 _ q23 q26 q24 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@ifst._proof_1 P.obj m.T q21) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q6 _ (fun i => q2 (q15.run (q22.run i)) × q4 (q15.run (q22.run i)))
                                (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q15.run
                                (q22.run i))) q29 (Rep.reidx (Rep.reidx q3 q15) q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ q13 _ (fun i => q16 (q22.run i)) q30 (Rep.reidx q17 q22) :);
                                have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q21 _ q23 q31 q24 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 P.obj q13 q21) _ q32 :); (Transfer.tr_eq _ _ (ifst q21)
                                (ieval q13 q21) _ _ q28 q33 :) :); (Transfer.tr_all q6 _ (fun i => ifst i = ieval q13 i) (fun i i_1 => i_1.1 = q16 i i_1) q20 q35 :) :); have q38 := (@Transfer.tr_ex q1 q14 (fun i => q2 i × q4 i → q2 i)
                                (fun g => ∀ (i : NSA.Obj.El q6), ifst i = ieval g i) (fun i g => ∀ (i_1 : q2 i × q4 i), i_1.1 = g i_1) q12 q37 :); have q41 := (fun (q39 : ShelfModel.Sample) => @AutoInt.solve (q2 q39 × q4 q39)
                                (q2 q39) Prod.fst :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q38 q41) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q43 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q45 :)
                              exact AutoInt.of_spec (Transfer.doneClose _ _ q47))) hA).penalty ifst A
      (fed.pull ifst (by (set_option backward.isDefEq.respectTransparency false in
                          let q6 := ProdObj P.obj m.T
                          let q14 := Arr q6 P.obj
                          have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                            (Type 3)) _ P.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q43 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 m.T q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                            (GermKit.U.standard (Type 3)) _ m.T _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                            (Type 3)) _ q6 _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q2 q10 q3 :);
                            have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q37 := (fun (q13 : NSA.Obj.El q14) (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q2 (q15.run i) × q4 (q15.run i) → q2
                            (q15.run i)) (q17 : Rep q15.stage q13 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                            (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4 (q15.run i)) q18 (Rep.reidx q5 q15) :);
                            have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q35 := (fun (q21 : NSA.Obj.El q6) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2 (q15.run (q22.run i)) × q4 (q15.run
                            (q22.run i))) (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q15.run (q22.run i)))
                            (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q15) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4 (q15.run
                            (q22.run i))) q25 (Rep.reidx (Rep.reidx q5 q15) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q6 _ q21 _ q23 q26 q24 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
                            (@ifst._proof_1 P.obj m.T q21) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q6 _ (fun i => q2 (q15.run (q22.run i)) × q4 (q15.run (q22.run i)))
                            (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q15.run
                            (q22.run i))) q29 (Rep.reidx (Rep.reidx q3 q15) q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ q13 _ (fun i => q16 (q22.run i)) q30 (Rep.reidx q17 q22) :);
                            have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q21 _ q23 q31 q24 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 P.obj q13 q21) _ q32 :); (Transfer.tr_eq _ _ (ifst q21)
                            (ieval q13 q21) _ _ q28 q33 :) :); (Transfer.tr_all q6 _ (fun i => ifst i = ieval q13 i) (fun i i_1 => i_1.1 = q16 i i_1) q20 q35 :) :); have q38 := (@Transfer.tr_ex q1 q14 (fun i => q2 i × q4 i → q2 i) (fun g =>
                            ∀ (i : NSA.Obj.El q6), ifst i = ieval g i) (fun i g => ∀ (i_1 : q2 i × q4 i), i_1.1 = g i_1) q12 q37 :); have q41 := (fun (q39 : ShelfModel.Sample) => @AutoInt.solve (q2 q39 × q4 q39) (q2 q39) Prod.fst :);
                            (Transfer.doneBase q1 _ (Transfer.finish _ _ q38 q41) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q43 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q45 :)
                          exact AutoInt.of_spec (Transfer.doneClose _ _ q47)))) low (by (set_option backward.isDefEq.respectTransparency false in
                                                                                         let q6 := ProdObj P.obj m.T
                                                                                         let q14 := Arr q6 P.obj
                                                                                         have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) =>
                                                                                           have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                           have q43 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 m.T q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                           (GermKit.U.standard (Type 3)) _ m.T _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :);
                                                                                           have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q6 _ (fun i => q2 i × q4 i)
                                                                                           (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                           (Type 3)) _ P.obj _ q2 q10 q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q37 := (fun
                                                                                           (q13 : NSA.Obj.El q14) (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q2 (q15.run i) × q4 (q15.run i) → q2 (q15.run i))
                                                                                           (q17 : Rep q15.stage q13 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2
                                                                                           (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                           (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4 (q15.run i)) q18 (Rep.reidx q5 q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                           ρ.1.2 × ρ.2) _ _ q19 :); have q35 := (fun (q21 : NSA.Obj.El q6) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2 (q15.run
                                                                                           (q22.run i)) × q4 (q15.run (q22.run i))) (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                           (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx
                                                                                           (Rep.reidx q3 q15) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4 (q15.run
                                                                                           (q22.run i))) q25 (Rep.reidx (Rep.reidx q5 q15) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q6 _ q21 _ q23 q26 q24 :);
                                                                                           have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 P.obj m.T q21) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                           (GermKit.U.standard (Type 3)) _ q6 _ (fun i => q2 (q15.run (q22.run i)) × q4 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage)
                                                                                           (@Transfer.Prog.rep_readType _ _ _ _ _ q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _
                                                                                           (fun i => q2 (q15.run (q22.run i))) q29 (Rep.reidx (Rep.reidx q3 q15) q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                           ρ.1.2 → ρ.2) q14 _ q13 _ (fun i => q16 (q22.run i)) q30 (Rep.reidx q17 q22) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                           ρ.1.1.2) q6 _ q21 _ q23 q31 q24 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 P.obj q13 q21) _ q32 :); (Transfer.tr_eq _ _
                                                                                           (ifst q21) (ieval q13 q21) _ _ q28 q33 :) :); (Transfer.tr_all q6 _ (fun i => ifst i = ieval q13 i) (fun i i_1 => i_1.1 = q16 i i_1) q20 q35 :) :);
                                                                                           have q38 := (@Transfer.tr_ex q1 q14 (fun i => q2 i × q4 i → q2 i) (fun g => ∀ (i : NSA.Obj.El q6), ifst i = ieval g i) (fun i g =>
                                                                                           ∀ (i_1 : q2 i × q4 i), i_1.1 = g i_1) q12 q37 :); have q41 := (fun (q39 : ShelfModel.Sample) => @AutoInt.solve (q2 q39 × q4 q39)
                                                                                           (q2 q39) Prod.fst :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q38 q41) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4)
                                                                                           (Type 3)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q45 :)
                                                                                         exact AutoInt.of_spec (Transfer.doneClose _ _ q47))) hA)
  refine ⟨_,m.stock (fun i => i) key (by (set_option backward.isDefEq.respectTransparency false in
                                          have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                            (Type 3)) _ P.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q2 q4 q3 :);
                                            have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q22 := (fun (q7 : NSA.Obj.El (Arr P.obj P.obj)) (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → q2
                                            (q8.run i)) (q10 : Rep q8.stage q7 q9) => have q20 := (fun (q11 : NSA.Obj.El P.obj) (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i)))
                                            (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q8.run (q12.run i)))
                                            (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2
                                            (q8.run (q12.run i))) q15 (Rep.reidx (Rep.reidx q3 q8) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj P.obj) _ q7 _ (fun i => q9 (q12.run i)) q16
                                            (Rep.reidx q10 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P.obj _ q11 _ q13 q17 q14 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
                                            (@ieval._proof_1 P.obj P.obj q7 q11) _ q18 :); (Transfer.tr_eq _ _ _ (ieval q7 q11) _ _ q14 q19 :) :); (Transfer.tr_all _ _ (fun i => i = ieval q7 i) (fun i i_1 => i_1 = q9 i i_1)
                                            (Rep.reidx q3 q8) q20 :) :); have q23 := (@Transfer.tr_ex q1 (Arr P.obj P.obj) (fun i => q2 i → q2 i) (fun g => ∀ (i : NSA.Obj.El P.obj), i = ieval g i) (fun i g =>
                                            ∀ (i_1 : q2 i), i_1 = g i_1) q6 q22 :); have q25 := (fun (q24 : ShelfModel.Sample) => @AutoInt.solve (q2 q24) (q2 q24) (fun i => i) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q23 q25) :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q27 :)
                                          exact AutoInt.of_spec (Transfer.doneClose _ _ q29))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                    let q12 := Arr P.obj m.T
                                                                                                    have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) =>
                                                                                                      have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q2
                                                                                                      (@Transfer.Prog.models_empty q1) q3 :); have q42 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 m.T q4) =>
                                                                                                      have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ q4 q6 q5 :);
                                                                                                      have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q41 := (fun (q9 : Reidx q1)
                                                                                                      (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage key q10) => have q13 := (Transfer.Prog.models_push _
                                                                                                      (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                                                                                                      (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4
                                                                                                      (q9.run i)) q13 (Rep.reidx q5 q9) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q35 := (fun
                                                                                                      (q16 : NSA.Obj.El q12) (q17 : Reidx q9.stage) (q18 : (i : ShelfModel.Sample) → q2 (q9.run (q17.run i)) → q4 (q9.run (q17.run i)))
                                                                                                      (q19 : Rep q17.stage q16 q18) => have q33 := (fun (q20 : NSA.Obj.El P.obj) (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → q2
                                                                                                      (q9.run (q17.run (q21.run i)))) (q23 : Rep q21.stage q20 q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                                      (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q9.run (q17.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx
                                                                                                      (Rep.reidx (Rep.reidx q3 q9) q17) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                                      (Type 3)) _ m.T _ (fun i => q4 (q9.run (q17.run (q21.run i)))) q24 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q17) q21) :);
                                                                                                      have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ key _ (fun i => q10 (q17.run (q21.run i))) q25 (Rep.reidx
                                                                                                      (Rep.reidx q11 q17) q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P.obj _ q20 _ q22 q26 q23 :);
                                                                                                      have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj m.T key q20) _ q27 :); have q29 := (Transfer.Prog.models_push _
                                                                                                      (fun ρ => ρ.1.2 → ρ.2) q12 _ q16 _ (fun i => q18 (q21.run i)) q25 (@Rep.reidx _ q12 _ q16 q18 q19 q21) :);
                                                                                                      have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P.obj _ q20 _ q22 q29 q23 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                      (@ieval._proof_1 P.obj m.T q16 q20) _ q30 :); (Transfer.tr_eq _ _ (ieval key q20) (ieval q16 q20) _ _ q28 q31 :) :); (Transfer.tr_all _ _
                                                                                                      (fun i => ieval key i = ieval q16 i) (fun i i_1 => q10 (q17.run i) i_1 = q18 i i_1) (Rep.reidx (Rep.reidx q3 q9) q17) q33 :) :);
                                                                                                      have q36 := (@Transfer.tr_ex q9.stage q12 (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g =>
                                                                                                      ∀ (i : NSA.Obj.El P.obj), ieval key i = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q15 q35 :); have q39 := (fun
                                                                                                      (q37 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run q37)) (q4 (q9.run q37)) (q10 q37) :); (Transfer.doneBase q9.stage _
                                                                                                      (Transfer.finish _ _ q36 q39) :) :); (Transfer.discharge _ _ q12 _ _ q8 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                                                                      (Type 4) (Type 3)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q44 :)
                                                                                                    exact AutoInt.of_spec (Transfer.doneClose _ _ q46))),fun p => ?_⟩
  obtain ⟨V,hV,e⟩ := ok p
  obtain ⟨k,hk⟩ := m.get_lag p hV
  rw [Film.le_gap]
  refine (neg_le_neg_iff.mp (w p k)).trans ?_
  rw [← Film.le_gap,hk]
  exact (delay hV.script).trans e

end Shelf
end Spool
