-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Code
public import OAI.NumberTheory.RankCircuits.NSA.Chain

/-!
# A joint apartment by rectangles
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {X Y : V.Flag} {s r : Grain G} {t : ℝˢ}

/-! ## Strict cuts -/

def above (s : Grain G) (t : ℝˢ) : ℝˢ :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × Finset ℝ) (fun ρ => ℝ) (fun ρ => let z := {x ∈ (delta% ρ.2) | (delta% (delta% ρ.1).2) < x}; if h : Finset.Nonempty z then Finset.min' z h else (delta% (delta% ρ.1).2) + 1)
    (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty t) (delta% s.1)) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Finset ℝ) (q3 : NSA.Rep q1 s.points q2) => have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : NSA.Rep q1 t q4) =>
         have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) _ s.points _ q2 q6 q3 :);
         have q8 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℝ) × Finset ℝ) (fun ρ => ℝ) (fun ρ => let z := {x ∈ ρ.2 | ρ.1.2 < x}; if h : Finset.Nonempty z then Finset.min' z h else ρ.1.2 + 1) (Transfer.Prog.push
         ((_ : PUnit.{1}) × ℝ) (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty t) s.points) (fixed ℝ) (fun i => ⟨⟨PUnit.unit, q4 i⟩, q2 i⟩) q7 (@Transfer.tr_std q1 Type ℝ) :);
         (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q9 :) :);
         (Transfer.dischargeFixed _ _ (HFinset (fixed ℝ)) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q11 :)
       exact Transfer.doneClose _ _ q13))

set_option maxHeartbeats 4000000 in
theorem above_spec (s : Grain G) (t) :
    t < above s t ∧ ∀ a ∈ s, t < a → above s t ≤ a := by
  (suffices q0 : ∀ (t : ℝ) (capture : Finset ℝ), (t < have z := {x ∈ capture | t < x}; if h : Finset.Nonempty z then Finset.min' z h else t + 1) ∧ ∀ a ∈ capture, t < a → (have z := {x ∈ capture | t < x};
     if h : Finset.Nonempty z then Finset.min' z h else t + 1) ≤ a from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q7 := HFinset q4
      have q21 := fun (q9 : ShelfModel.Stage) => have q19 := (fun (q10 : ShelfModel.Sample → Finset ℝ) (q11 : NSA.Rep q9 s.points q10) => have q17 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : NSA.Rep q9 t q12) =>
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q12 (@Transfer.Prog.models_empty q9) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q7 _ s.points _ q10 q14 q11 :);
        have q16 := (@Transfer.Prog.fits q9 ((_ : (_ : PUnit.{1}) × ℝ) × Finset ℝ) (fun ρ => ℝ) (fun ρ => let z := {x ∈ ρ.2 | ρ.1.2 < x}; if h : Finset.Nonempty z then Finset.min' z h else ρ.1.2 + 1) (Transfer.Prog.push
        ((_ : PUnit.{1}) × ℝ) (fun ρ => Finset ℝ) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty t) s.points) q4 (fun i => ⟨⟨PUnit.unit, q12 i⟩, q10 i⟩) q15 (@Transfer.tr_std q9 Type ℝ) :);
        (Transfer.doneBase q9 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type ℝ) q17 :) :);
        (Transfer.dischargeFixed _ _ q7 _ _ (@Transfer.Prog.rep_readType q9 _ _ _ _ (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q9) (@Transfer.tr_std q9 Type ℝ))) q19 :)
      have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : NSA.Rep q1 t q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q46 := (fun (q5 : ShelfModel.Sample → Finset ℝ) (q6 : NSA.Rep q1 s.points q5) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q7 _ s.points _ q5 q8 q6 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q21) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (above s t) _ (fun i => have z := {x ∈ q5 i | q2 i < x}; if h : Finset.Nonempty z then Finset.min' z h else q2 i + 1) q8 q23 :);
        have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :); have q41 := (fun (q26 : NSA.Obj.El q4) (q27 : Reidx q1) (q28 : ShelfModel.Sample → ℝ) (q29 : NSA.Rep q27.stage q26 q28) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage Type ℝ) :); have q31 := (Transfer.Prog.models_push _
        (fun ρ => Finset ρ.2) q7 _ s.points _ (fun i => q5 (q27.run i)) q30 (Rep.reidx q6 q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q4 _ q26 _ q28 q31 q29 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ (fun i => q2 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q3 q27) :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ q26 _ q28 q34 q29 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (above s t) _ (fun i =>
        have z := {x ∈ q5 (q27.run i) | q2 (q27.run i) < x}; if h : Finset.Nonempty z then Finset.min' z h else q2 (q27.run i) + 1) (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q4 (Transfer.doneClose _ _ q21) _
        (@Transfer.Prog.models_push _ _ _ q7 _ s.points _ _ q34 (Rep.reidx q6 q27))) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q26 _ q28 q37 q29 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q38 :); (Transfer.tr_arrow _ _ _ _ q33 (Transfer.tr_arrow _ _ _ _ q36 q39) :) :); have q42 := (Transfer.tr_all _ _ (fun a => a ∈ s → t < a → above s t ≤ a) (fun i a =>
        a ∈ q5 i → q2 i < a → (have z := {x ∈ q5 i | q2 i < x}; if h : Finset.Nonempty z then Finset.min' z h else q2 i + 1) ≤ a) (@Transfer.tr_std q1 Type ℝ) q41 :); have q44 := (fun (q43 : ShelfModel.Sample) => q0 (q2 q43) (q5 q43) :);
        have q45 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q25 q42) q44 :); (Transfer.doneBase q1 _ q45 :) :); (Transfer.dischargeFixed _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q48 :)
      exact Transfer.doneClose _ _ q50); clear t; intro t capture); dsimp only
  split
  · exact ⟨(Finset.mem_filter.mp (Finset.min'_mem ..)).2, fun a m l =>
      Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨m,l⟩)⟩
  · next h =>
      exact ⟨lt_add_one _, fun a m l => (h ⟨a,Finset.mem_filter.mpr ⟨m,l⟩⟩).elim⟩

def after (X : V.Flag) (t : ℝˢ) := X.cut (above X.grain.choose t)

theorem after_is_cut (X : V.Flag) (t) : ∃ a, t < a ∧ X.after t = X.cut a :=
  ⟨_,(above_spec ..).1,rfl⟩

theorem On.le_cut_above (hx : X.On s) {a} (h : t < a) : X.cut a ≤ X.cut (above s t) :=
  hx.le fun b m l => (above_spec s t).2 b m (h.trans_le l)

theorem le_after {a} (h : t < a) : X.cut a ≤ X.after t :=
  X.grain.choose_spec.le_cut_above h

theorem after_le {u} : X.after t ≤ u ↔ ∀ a, t < a → X.cut a ≤ u :=
  ⟨fun k _ h => (le_after h).trans k, fun k => k _ (above_spec ..).1⟩

theorem after_le_cut : X.after t ≤ X.cut t := after_le.mpr fun _ h => X.antitone h.le

theorem On.after (hx : X.On s) (t) : X.after t = X.cut (above s t) :=
  le_antisymm (after_le.mpr fun _ => hx.le_cut_above) (le_after (above_spec ..).1)

theorem legal_after : Legal (@after G κ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Flag (x i)), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → NSA.Obj.El (fixed ℝ)), Plot x_2 → Plot fun i => after (x_1 i) (x_2 i) from fun I =>
    plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun I v hv x hx t ht => (?_ : Plot fun i => after (x i) (t i))
  obtain ⟨_,_,k⟩ := grains hx.asLegal
  rw [funext fun i => (k i).after (t i)]
  rename_i p4_1 p4_2
  exact Plot.app (Plot.app (Plot.app (legal_cut I) hv) hx)
          (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × Finset ℝ) (fun ρ => ℝ)
            (fun ρ =>
              have z := {x ∈ ρ.2 | ρ.1.2 < x};
              if h : Finset.Nonempty z then Finset.min' z h else ρ.1.2 + 1)
            (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => Finset ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty I) ht) (Plot.app (Grain.legal_points I) (Plot.app (‹Legal p4_1› I)
              (plot_id I)))))

/-! ## Staircase -/
namespace Rect
open IPred

def high (X Y : V.Flag) (p : grid s r) := X.after (x p) ⊔ Y.after (y p)

def total (p : grid s r) := x p + y p

def before (p : grid s r) : IPred (grid s r) :=
  opack (fun q => truthData (total p < total q ∨ (total p = total q ∧ x p < x q)))

variable {p q : grid s r}

theorem before_iff : p ∈ before q ↔
    x q + y q < x p + y p ∨ (x q + y q = x p + y p ∧ x q < x p) := by
  (suffices qqq0 : ∀ (capture capture_1 : Finset ℝ) {q p : ↥capture × ↥capture_1}, (fun q_1 =>
     q.1.val + q.2.val < q_1.1.val + q_1.2.val ∨ q.1.val + q.2.val = q_1.1.val + q_1.2.val ∧ q.1.val < q_1.1.val) p ↔ q.1.val + q.2.val < p.1.val + p.2.val ∨ q.1.val + q.2.val = p.1.val + p.2.val ∧ q.1.val < p.1.val from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq4 := fixed ℝ
      let qq7 := GermKit.U.standard Type
      let qq11 := IPred qq4
      let qq12 := HFinset.pred s.points
      let qq15 := Grain.index s
      let qq19 := HFinset.pred r.points
      let qq22 := Grain.index r
      let qq28 := grid s r
      let qq70 := ISub qq12
      let qq75 := ISub qq19
      have qq138 := fun (qq1 : ShelfModel.Stage) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq4 _ (fun i => ℝ) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 Type ℝ) :); have qq136 := (fun
        (qq2 : ShelfModel.Sample → Finset ℝ) (qq3 : NSA.Rep qq1 s.points qq2) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset qq4) _ s.points _ qq2 qq8 qq3 :); have qq10 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.pred._proof_1 qq4 s.points) _ qq9 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) qq11 _ qq12 _ (fun i i_1 => i_1 ∈ qq2 i) qq8 qq10 :); have qq14 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Subtype ρ.2) _ _ qq13 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq15 _ (fun i => ↥(qq2 i)) (@Transfer.Prog.models_empty qq1) qq14 :); have qq134 := (fun (qq5 : ShelfModel.Sample → Finset ℝ)
        (qq6 : NSA.Rep qq1 r.points qq5) => have qq17 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset qq4) _ r.points _ qq5 qq8 qq6 :); have qq18 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.pred._proof_1 qq4 r.points) _ qq17 :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) qq11 _ qq19 _ (fun i i_1 => i_1 ∈ qq5 i) qq8 qq18 :); have qq21 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Subtype ρ.2) _ _ qq20 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq22 _ (fun i => ↥(qq5 i)) qq16 qq21 :); have qq24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq23 :); have qq133 := (fun
        (qq25 : Reidx qq1) (qq26 : (i : ShelfModel.Sample) → ↥(qq2 (qq25.run i)) × ↥(qq5 (qq25.run i))) (qq27 : NSA.Rep qq25.stage q qq26) => have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq4 _ (fun i => ℝ)
        (@Transfer.Prog.models_empty qq25.stage) (@Transfer.tr_std qq25.stage Type ℝ) :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) qq11 _ qq12 _ (fun i i_1 => i_1 ∈ qq2 (qq25.run i)) qq29
        (@Transfer.Prog.rep_read _ _ _ _ _ qq11 (@HFinset.pred._proof_1 qq4 s.points) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ qq29 (@Rep.reidx qq1 _ _ s.points qq2 qq3 qq25))) :); have qq31 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Subtype ρ.2) _ _ qq30 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq15 _ (fun i => ↥(qq2 (qq25.run i))) (@Transfer.Prog.models_empty qq25.stage) qq31 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Prop) qq11 _ qq19 _ (fun i i_1 => i_1 ∈ qq5 (qq25.run i)) qq29 (@Transfer.Prog.rep_read _ _ _ _ _ qq11 (@HFinset.pred._proof_1 qq4 r.points) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ qq29
        (@Rep.reidx qq1 _ _ r.points qq5 qq6 qq25))) :); have qq34 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq33 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq22 _ (fun i => ↥(qq5
        (qq25.run i))) qq32 qq34 :); have qq36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq35 :); have qq132 := (fun (qq37 : Reidx qq25.stage) (qq38 : (i : ShelfModel.Sample) → ↥(qq2 (qq25.run (qq37.run i))) × ↥(qq5
        (qq25.run (qq37.run i)))) (qq39 : NSA.Rep qq37.stage p qq38) => have qq40 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq4 _ (fun i => ℝ) (@Transfer.Prog.models_empty qq37.stage) (@Transfer.tr_std qq37.stage Type ℝ) :);
        have qq41 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 qq4 s.points) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ qq40 (@Rep.reidx _ _ _ s.points _ (@Rep.reidx qq1 _ _ s.points qq2 qq3 qq25) qq37)) :);
        have qq42 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) qq11 _ qq12 _ (fun i i_1 => i_1 ∈ qq2 (qq25.run (qq37.run i))) qq40 qq41 :); have qq43 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq42 :);
        have qq44 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq15 _ (fun i => ↥(qq2 (qq25.run (qq37.run i)))) (@Transfer.Prog.models_empty qq37.stage) qq43 :); have qq45 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.pred._proof_1 qq4 r.points) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ qq40 (@Rep.reidx _ _ _ r.points _ (@Rep.reidx qq1 _ _ r.points qq5 qq6 qq25) qq37)) :); have qq46 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Prop) qq11 _ qq19 _ (fun i i_1 => i_1 ∈ qq5 (qq25.run (qq37.run i))) qq40 qq45 :); have qq47 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq46 :); have qq48 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq7 _ qq22 _ (fun i => ↥(qq5 (qq25.run (qq37.run i)))) qq44 qq47 :); have qq49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq48 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq28 _
        (fun i => ↥(qq2 (qq25.run (qq37.run i))) × ↥(qq5 (qq25.run (qq37.run i)))) (@Transfer.Prog.models_empty qq37.stage) qq49 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ (fixed Prop) _ (fun i => Prop) qq50
        (@Transfer.tr_std qq37.stage Type Prop) :); have qq96 := (fun (qq52 : NSA.Obj.El qq28) (qq53 : Reidx qq37.stage) (qq54 : (i : ShelfModel.Sample) → ↥(qq2 (qq25.run (qq37.run (qq53.run i)))) × ↥(qq5 (qq25.run (qq37.run
        (qq53.run i))))) (qq55 : NSA.Rep qq53.stage qq52 qq54) => have qq56 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq4 _ (fun i => ℝ) (@Transfer.Prog.models_empty qq53.stage) (@Transfer.tr_std qq53.stage Type ℝ) :);
        have qq57 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq25) qq37) qq53 :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset qq4) _ s.points _ (fun i => qq2 (qq25.run (qq37.run (qq53.run i)))) qq56 qq57 :);
        have qq59 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 qq4 s.points) _ qq58 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) qq11 _ qq12 _ (fun i i_1 => i_1 ∈ qq2 (qq25.run (qq37.run
        (qq53.run i)))) qq56 qq59 :); have qq61 := (Rep.reidx (Rep.reidx (Rep.reidx qq6 qq25) qq37) qq53 :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset qq4) _ r.points _ (fun i => qq5 (qq25.run (qq37.run
        (qq53.run i)))) qq56 qq61 :); have qq63 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 qq4 r.points) _ qq62 :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) qq11 _ qq19 _ (fun i i_1 => i_1 ∈ qq5
        (qq25.run (qq37.run (qq53.run i)))) qq56 qq63 :); have qq65 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq64 :); have qq66 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq15 _ (fun i => ↥(qq2 (qq25.run
        (qq37.run (qq53.run i))))) (@Transfer.Prog.models_empty qq53.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq60) :); have qq67 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq22 _ (fun i => ↥(qq5 (qq25.run (qq37.run
        (qq53.run i))))) qq66 qq65 :); have qq68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj qq15 qq22) _ q _ (fun i => qq26 (qq37.run (qq53.run i))) qq67 (@Rep.reidx _ qq28 _ q _
        (@Rep.reidx _ qq28 _ q qq26 qq27 qq37) qq53) :); have qq69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 qq15 qq22 q) _ qq68 :); have qq71 := (@Transfer.Prog.models_push qq53.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) qq70 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) qq11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq4) qq12)
        (ifst q) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ qq2 (qq25.run (qq37.run (qq53.run i)))⟩) (fun i => (qq26 (qq37.run (qq53.run i))).1) qq60 qq69 :); have qq72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 qq4 qq12
        (ifst q)) _ qq71 :); have qq73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (x q) _ (fun i => (qq26 (qq37.run (qq53.run i))).1.val) (@Transfer.Prog.models_empty qq53.stage) qq72 :);
        have qq74 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 qq15 qq22 q) _ qq68 :); have qq76 := (@Transfer.Prog.models_push qq53.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) qq75 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) qq11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq4) qq19) (isnd q) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ qq5 (qq25.run (qq37.run (qq53.run i)))⟩)
        (fun i => (qq26 (qq37.run (qq53.run i))).2) qq64 qq74 :); have qq77 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 qq4 qq19 (isnd q)) _ qq76 :); have qq78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (y q) _ (fun i =>
        (qq26 (qq37.run (qq53.run i))).2.val) qq73 qq77 :); have qq79 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (x q) (y q)) _ qq78 :); have qq80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (total q) _
        (fun i => (qq26 (qq37.run (qq53.run i))).1.val + (qq26 (qq37.run (qq53.run i))).2.val) (@Transfer.Prog.models_empty qq53.stage) qq79 :); have qq81 := (@instAddHy._proof_1 ℝ Real.instAdd (x qq52) (y qq52) :);
        have qq82 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 qq15 qq22 qq52) _ (@Transfer.Prog.models_push _ _ _ _ _ qq52 _ qq54 qq67 qq55) :); have qq83 := (@Transfer.Prog.models_push qq53.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) qq70 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) qq11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq4) qq12)
        (ifst qq52) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ qq2 (qq25.run (qq37.run (qq53.run i)))⟩) (fun i => (qq54 i).1) qq60 qq82 :); have qq84 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 qq4 qq12 (ifst qq52)) _ qq83 :);
        have qq85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (x qq52) _ (fun i => (qq54 i).1.val) (@Transfer.Prog.models_empty qq53.stage) qq84 :); have qq86 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 qq15 qq22 qq52) _
        (@Transfer.Prog.models_push _ _ _ _ _ qq52 _ qq54 qq67 qq55) :); have qq87 := (@Transfer.Prog.models_push qq53.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) qq75 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) qq11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq4) qq19) (isnd qq52) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ qq5 (qq25.run (qq37.run (qq53.run i)))⟩)
        (fun i => (qq54 i).2) qq64 qq86 :); have qq88 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 qq4 qq19 (isnd qq52)) _ qq87 :); have qq89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (y qq52) _ (fun i =>
        (qq54 i).2.val) qq85 qq88 :); have qq90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (total qq52) _ (fun i => (qq54 i).1.val + (qq54 i).2.val) qq80 (Transfer.Prog.rep_read _ _ _ _ _ qq81 _ qq89) :);
        have qq91 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq90 :); have qq92 := (Transfer.tr_eq _ _ (total q) (total qq52) _ _ qq79 (Transfer.Prog.rep_read _ _ _ _ _ qq81 _ qq89) :);
        have qq93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (x qq52) _ (fun i => (qq54 i).1.val) qq73 qq84 :); have qq94 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq93 :); have qq95 := (Transfer.tr_or _ _ _ _ qq91
        (Transfer.tr_and _ _ _ _ qq92 qq94) :); (Transfer.rep_truthData _ _ qq95 :) :); have qq97 := (opack_rep qq28 _ (fun q_1 => truthData (total q < total q_1 ∨ total q = total q_1 ∧ x q < x q_1)) _ _ (fun i q => (qq26
        (qq37.run i)).1.val + (qq26 (qq37.run i)).2.val < q.1.val + q.2.val ∨ (qq26 (qq37.run i)).1.val + (qq26 (qq37.run i)).2.val = q.1.val + q.2.val ∧ (qq26 (qq37.run i)).1.val < q.1.val) qq49
        (@Transfer.tr_std qq37.stage Type Prop) qq96 :); have qq98 := (@Transfer.Prog.models_push qq37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq28 (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) qq7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq28) (fixed Prop)) (before q) (fun i => ⟨⟨PUnit.unit, ↥(qq2 (qq25.run (qq37.run i))) × ↥(qq5 (qq25.run (qq37.run i)))⟩, Prop⟩) (fun i q =>
        (qq26 (qq37.run i)).1.val + (qq26 (qq37.run i)).2.val < q.1.val + q.2.val ∨ (qq26 (qq37.run i)).1.val + (qq26 (qq37.run i)).2.val = q.1.val + q.2.val ∧ (qq26 (qq37.run i)).1.val < q.1.val) qq51 qq97 :);
        have qq99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq28 _ p _ qq38 qq98 qq39 :); have qq100 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq28 (fixed Prop) (before q) p) _ qq99 :);
        have qq101 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (before q) p) _ (fun i => (qq26 (qq37.run i)).1.val + (qq26 (qq37.run i)).2.val < (qq38 i).1.val + (qq38 i).2.val ∨ (qq26 (qq37.run i)).1.val + (qq26
        (qq37.run i)).2.val = (qq38 i).1.val + (qq38 i).2.val ∧ (qq26 (qq37.run i)).1.val < (qq38 i).1.val) (@Transfer.Prog.models_empty qq37.stage) qq100 :); have qq102 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq101 :);
        have qq103 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 qq15 qq22 q) _ (@Transfer.Prog.models_push _ _ _ _ _ q _ _ qq48 (@Rep.reidx _ qq28 _ q qq26 qq27 qq37)) :); have qq104 := (@Transfer.Prog.models_push qq37.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) qq70 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) qq11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq4) qq12)
        (ifst q) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ qq2 (qq25.run (qq37.run i))⟩) (fun i => (qq26 (qq37.run i)).1) qq42 qq103 :); have qq105 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 qq4 qq12 (ifst q)) _ qq104 :);
        have qq106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (x q) _ (fun i => (qq26 (qq37.run i)).1.val) (@Transfer.Prog.models_empty qq37.stage) qq105 :); have qq107 := (Transfer.Prog.rep_read _ _ _ _ _
        (@isnd._proof_1 qq15 qq22 q) _ (@Transfer.Prog.models_push _ _ _ _ _ q _ _ qq48 (@Rep.reidx _ qq28 _ q qq26 qq27 qq37)) :); have qq108 := (@Transfer.Prog.models_push qq37.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ =>
        Subtype ρ.2) qq75 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) qq11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq4) qq19) (isnd q) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ qq5
        (qq25.run (qq37.run i))⟩) (fun i => (qq26 (qq37.run i)).2) qq46 qq107 :); have qq109 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 qq4 qq19 (isnd q)) _ qq108 :); have qq110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _
        (y q) _ (fun i => (qq26 (qq37.run i)).2.val) qq106 qq109 :); have qq111 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (x q) (y q)) _ qq110 :); have qq112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _
        (x q + y q) _ (fun i => (qq26 (qq37.run i)).1.val + (qq26 (qq37.run i)).2.val) (@Transfer.Prog.models_empty qq37.stage) qq111 :); have qq113 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 qq15 qq22 p) _
        (@Transfer.Prog.models_push _ _ _ _ _ p _ qq38 qq48 qq39) :); have qq114 := (@Transfer.Prog.models_push qq37.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) qq70 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) qq11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq4) qq12) (ifst p) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ qq2 (qq25.run (qq37.run i))⟩) (fun i =>
        (qq38 i).1) qq42 qq113 :); have qq115 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 qq4 qq12 (ifst p)) _ qq114 :); have qq116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (x p) _ (fun i => (qq38 i).1.val)
        (@Transfer.Prog.models_empty qq37.stage) qq115 :); have qq117 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 qq15 qq22 p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ qq38 qq48 qq39) :);
        have qq118 := (@Transfer.Prog.models_push qq37.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) qq75 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) qq11
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq4) qq19) (isnd p) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ qq5 (qq25.run (qq37.run i))⟩) (fun i => (qq38 i).2) qq46 qq117 :);
        have qq119 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 qq4 qq19 (isnd p)) _ qq118 :); have qq120 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (y p) _ (fun i => (qq38 i).2.val) qq116 qq119 :);
        have qq121 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (x p) (y p)) _ qq120 :); have qq122 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (x p + y p) _ (fun i =>
        (qq38 i).1.val + (qq38 i).2.val) qq112 qq121 :); have qq123 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq122 :); have qq124 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (x p) _ (fun i =>
        (qq38 i).1.val) qq106 qq115 :); have qq125 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq124 :); have qq126 := (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ _ _ _ _ qq111 qq121) qq125 :); have qq127 := (Transfer.tr_iff
        (p ∈ before q) _ _ _ qq102 (Transfer.tr_or _ _ _ _ qq123 qq126) :); have qq130 := (fun (qq128 : ShelfModel.Sample) => @qqq0 (qq2 (qq25.run (qq37.run qq128))) (qq5 (qq25.run (qq37.run qq128))) (qq26 (qq37.run qq128)) (qq38 qq128) :);
        (Transfer.doneBase qq37.stage _ (Transfer.finish _ _ qq127 qq130) :) :); (Transfer.discharge _ _ qq28 _ _ qq36 qq132 :) :); (Transfer.discharge _ _ qq28 _ _ qq24 qq133 :) :); (Transfer.dischargeFixed _ _ (HFinset qq4) _ _
        (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ qq4 _ _ (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 Type ℝ))) qq134 :) :);
        (Transfer.dischargeFixed _ _ (HFinset qq4) _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 Type ℝ))) qq136 :)
      exact Transfer.doneClose _ _ qq138); clear p q before_iff; intro capture capture q p); rfl

theorem ext (a : x p = x q) (b : y p = y q) : p = q := by
  (suffices qqq0 : ∀ (capture capture_1 : Finset ℝ) {p q : ↥capture × ↥capture_1}, p.1.val = q.1.val → p.2.val = q.2.val → p = q from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq4 := fixed ℝ
      let qq5 := HFinset qq4
      let qq8 := GermKit.U.standard Type
      let qq12 := IPred qq4
      let qq13 := HFinset.pred s.points
      let qq16 := Grain.index s
      let qq20 := HFinset.pred r.points
      let qq23 := Grain.index r
      let qq50 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq8 Transfer.Prog.empty qq4
      let qq51 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) qq12 qq50 qq13
      let qq73 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) qq12 qq50 qq20
      have qq95 := fun (qq1 : ShelfModel.Stage) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq4 _ (fun i => ℝ) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 Type ℝ) :); have qq93 := (fun
        (qq2 : ShelfModel.Sample → Finset ℝ) (qq3 : NSA.Rep qq1 s.points qq2) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq5 _ s.points _ qq2 qq9 qq3 :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.pred._proof_1 qq4 s.points) _ qq10 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) qq12 _ qq13 _ (fun i i_1 => i_1 ∈ qq2 i) qq9 qq11 :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Subtype ρ.2) _ _ qq14 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq16 _ (fun i => ↥(qq2 i)) (@Transfer.Prog.models_empty qq1) qq15 :); have qq91 := (fun (qq6 : ShelfModel.Sample → Finset ℝ)
        (qq7 : NSA.Rep qq1 r.points qq6) => have qq18 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) qq5 _ r.points _ qq6 qq9 qq7 :); have qq19 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 qq4 r.points) _ qq18 :);
        have qq21 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) qq12 _ qq20 _ (fun i i_1 => i_1 ∈ qq6 i) qq9 qq19 :); have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq21 :);
        have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq23 _ (fun i => ↥(qq6 i)) qq17 qq22 :); have qq25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq24 :); have qq90 := (fun (qq26 : Reidx qq1)
        (qq27 : (i : ShelfModel.Sample) → ↥(qq2 (qq26.run i)) × ↥(qq6 (qq26.run i))) (qq28 : NSA.Rep qq26.stage p qq27) => have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq4 _ (fun i => ℝ)
        (@Transfer.Prog.models_empty qq26.stage) (@Transfer.tr_std qq26.stage Type ℝ) :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) qq12 _ qq13 _ (fun i i_1 => i_1 ∈ qq2 (qq26.run i)) qq29
        (@Transfer.Prog.rep_read _ _ _ _ _ qq12 (@HFinset.pred._proof_1 qq4 s.points) _ (@Transfer.Prog.models_push _ _ _ qq5 _ _ _ _ qq29 (@Rep.reidx qq1 qq5 _ s.points qq2 qq3 qq26))) :); have qq31 := (Transfer.Prog.rep_readType _
        (fun ρ => Subtype ρ.2) _ _ qq30 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq16 _ (fun i => ↥(qq2 (qq26.run i))) (@Transfer.Prog.models_empty qq26.stage) qq31 :); have qq33 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Prop) qq12 _ qq20 _ (fun i i_1 => i_1 ∈ qq6 (qq26.run i)) qq29 (@Transfer.Prog.rep_read _ _ _ _ _ qq12 (@HFinset.pred._proof_1 qq4 r.points) _ (@Transfer.Prog.models_push _ _ _ qq5 _ _ _ _ qq29
        (@Rep.reidx qq1 qq5 _ r.points qq6 qq7 qq26))) :); have qq34 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq33 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq23 _ (fun i => ↥(qq6
        (qq26.run i))) qq32 qq34 :); have qq36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq35 :); have qq89 := (fun (qq37 : Reidx qq26.stage) (qq38 : (i : ShelfModel.Sample) → ↥(qq2 (qq26.run (qq37.run i))) × ↥(qq6
        (qq26.run (qq37.run i)))) (qq39 : NSA.Rep qq37.stage q qq38) => have qq40 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq4 _ (fun i => ℝ) (@Transfer.Prog.models_empty qq37.stage) (@Transfer.tr_std qq37.stage Type ℝ) :);
        have qq41 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 qq4 s.points) _ (@Transfer.Prog.models_push _ _ _ qq5 _ _ _ _ qq40 (@Rep.reidx _ qq5 _ s.points _ (@Rep.reidx qq1 qq5 _ s.points qq2 qq3 qq26) qq37)) :);
        have qq42 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) qq12 _ qq13 _ (fun i i_1 => i_1 ∈ qq2 (qq26.run (qq37.run i))) qq40 qq41 :); have qq43 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 qq4 r.points) _
        (@Transfer.Prog.models_push _ _ _ qq5 _ _ _ _ qq40 (@Rep.reidx _ qq5 _ r.points _ (@Rep.reidx qq1 qq5 _ r.points qq6 qq7 qq26) qq37)) :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) qq12 _ qq20 _ (fun i i_1 =>
        i_1 ∈ qq6 (qq26.run (qq37.run i))) qq40 qq43 :); have qq45 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq44 :); have qq46 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq16 _ (fun i => ↥(qq2 (qq26.run
        (qq37.run i)))) (@Transfer.Prog.models_empty qq37.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq42) :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq23 _ (fun i => ↥(qq6 (qq26.run (qq37.run i)))) qq46 qq45 :);
        have qq48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj qq16 qq23) _ p _ (fun i => qq27 (qq37.run i)) qq47 (@Rep.reidx _ _ _ p qq27 qq28 qq37) :); have qq49 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ifst._proof_1 qq16 qq23 p) _ qq48 :); have qq52 := (@Transfer.Prog.models_push qq37.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub qq13) qq51 (ifst p) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 =>
        i_1 ∈ qq2 (qq26.run (qq37.run i))⟩) (fun i => (qq27 (qq37.run i)).1) qq42 qq49 :); have qq53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 qq4 qq13 (ifst p)) _ qq52 :); have qq54 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ifst._proof_1 qq16 qq23 q) _ (@Transfer.Prog.models_push _ _ _ _ _ q _ qq38 qq47 qq39) :); have qq55 := (@Transfer.Prog.models_push qq37.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub qq13) qq51
        (ifst q) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ qq2 (qq26.run (qq37.run i))⟩) (fun i => (qq38 i).1) qq42 qq54 :); have qq56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 qq4 qq13 (ifst q)) _ qq55 :); have qq87 := (fun
        (qq57 : Reidx qq37.stage) (qq58 : ∀ (i : ShelfModel.Sample), (qq27 (qq37.run (qq57.run i))).1.val = (qq38 (qq57.run i)).1.val) => have qq59 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq4 _ (fun i => ℝ)
        (@Transfer.Prog.models_empty qq57.stage) (@Transfer.tr_std qq57.stage Type ℝ) :); have qq60 := (Rep.reidx (Rep.reidx (Rep.reidx qq7 qq26) qq37) qq57 :); have qq61 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.2) qq5 _ r.points _ (fun i => qq6 (qq26.run (qq37.run (qq57.run i)))) qq59 qq60 :); have qq62 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 qq4 r.points) _ qq61 :); have qq63 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Prop) qq12 _ qq20 _ (fun i i_1 => i_1 ∈ qq6 (qq26.run (qq37.run (qq57.run i)))) qq59 qq62 :); have qq64 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq26) qq37) qq57 :); have qq65 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.2) qq5 _ s.points _ (fun i => qq2 (qq26.run (qq37.run (qq57.run i)))) qq59 qq64 :); have qq66 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 qq4 s.points) _ qq65 :); have qq67 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Prop) qq12 _ qq13 _ (fun i i_1 => i_1 ∈ qq2 (qq26.run (qq37.run (qq57.run i)))) qq59 qq66 :); have qq68 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq67 :); have qq69 := (Transfer.Prog.models_push _
        (fun ρ => Type) qq8 _ qq16 _ (fun i => ↥(qq2 (qq26.run (qq37.run (qq57.run i))))) (@Transfer.Prog.models_empty qq57.stage) qq68 :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq23 _ (fun i => ↥(qq6 (qq26.run
        (qq37.run (qq57.run i))))) qq69 (@Transfer.Prog.rep_readType _ _ _ _ _ qq63) :); have qq71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj qq16 qq23) _ p _ (fun i => qq27 (qq37.run (qq57.run i))) qq70
        (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p qq27 qq28 qq37) qq57) :); have qq72 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 qq16 qq23 p) _ qq71 :); have qq74 := (@Transfer.Prog.models_push qq57.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub qq20) qq73 (isnd p) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ qq6 (qq26.run (qq37.run (qq57.run i)))⟩) (fun i => (qq27 (qq37.run
        (qq57.run i))).2) qq63 qq72 :); have qq75 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 qq4 qq20 (isnd p)) _ qq74 :); have qq76 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 qq16 qq23 q) _
        (@Transfer.Prog.models_push _ _ _ _ _ q _ _ qq70 (@Rep.reidx _ _ _ q qq38 qq39 qq57)) :); have qq77 := (@Transfer.Prog.models_push qq57.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub qq20) qq73
        (isnd q) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ qq6 (qq26.run (qq37.run (qq57.run i)))⟩) (fun i => (qq38 (qq57.run i)).2) qq63 qq76 :); have qq78 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 qq4 qq20
        (isnd q)) _ qq77 :); have qq85 := (fun (qq79 : Reidx qq57.stage) (qq80 : ∀ (i : ShelfModel.Sample), (qq27 (qq37.run (qq57.run (qq79.run i)))).2.val = (qq38 (qq57.run (qq79.run i))).2.val) => have qq81 := (Transfer.tr_eq _ _ _ _ _ _
        (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p qq27 qq28 qq37) qq57) qq79) (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q qq38 qq39 qq57) qq79) :); have qq83 := (fun (qq82 : ShelfModel.Sample) => qqq0 _ _ (qq58
        (qq79.run qq82)) (qq80 qq82) :); (Transfer.doneBase qq79.stage _ (Transfer.finish _ _ qq81 qq83) :) :); (Transfer.dischargeProof _ _ _ b _ (Transfer.tr_eq _ _ (y p) (y q) _ _ qq75 qq78) qq85 :) :); (Transfer.dischargeProof _ _ _ a _
        (Transfer.tr_eq _ _ (x p) (x q) _ _ qq53 qq56) qq87 :) :); (Transfer.discharge _ _ (grid s r) _ _ qq36 qq89 :) :); (Transfer.discharge _ _ (grid s r) _ _ qq25 qq90 :) :); (Transfer.dischargeFixed _ _ qq5 _ _
        (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ qq4 _ _ (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 Type ℝ))) qq91 :) :);
        (Transfer.dischargeFixed _ _ qq5 _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 Type ℝ))) qq93 :)
      exact Transfer.doneClose _ _ qq95); clear p q ext a b; intro capture capture p q a b); exact Prod.ext (Subtype.ext a) (Subtype.ext b)

open Classical in
def span (X Y : V.Flag) (u : IPred (grid s r)) :=
  ⋁ₕ i, if i ∈ u then lo X Y i else ⊥

def pre (X Y : V.Flag) (p : grid s r) := span X Y (before p)
def post (X Y : V.Flag) (p : grid s r) := span X Y (plus p (before p))

theorem legal_high : Legal (@high G κ C) := by unfold high; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                                 fun J_5 r_4 x_5 a_5 => Plot.app (Plot.app (Plot.app (Sub.legal_sup J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
  (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.app (Plot.app (legal_after J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app
  (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_3 J_5)
  (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2)
  (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ =>
  Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Plot.app (Grain.legal_points J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5)
  (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
  (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type)
  (legal_auto Transfer.Prog.empty J_5) (Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Plot.app (Grain.legal_points J_5) (Plot.app
  (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5)
                                                          (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                            (plot_id J_5)))))))))))) (Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Plot.app (Grain.legal_points J_5) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))))) a_5)))))) (Plot.app (Plot.app (Plot.app (legal_after J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Plot.app (Grain.legal_points J_5) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_5) (Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Transfer.Prog.plot_read
  ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Plot.app (Grain.legal_points J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
    (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
    (plot_id J_5)))))))))))) (Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Plot.app (Grain.legal_points J_5) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))))) a_5)))))
set_option maxRecDepth 100000 in
theorem legal_span : Legal (@span G κ C) := by unfold span; (set_option backward.isDefEq.respectTransparency false in
                                                                      let q10 := internalSpace Dyn
                                                                      have q28 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                      let q29 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)
                                                                      let q39 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop
                                                                      have q104 := fun {q101 : Grain G} {q102 : Grain G} => @Scale.instSmallProdObj _ _ _ (@Grain.instSmallIndex G q101) (@Grain.instSmallIndex G q102)
                                                                      let q109 := Space.hom (space C) (Space.hom q10 C.zoneSpace)
                                                                      let q112 := Space.hom (space C) q109
                                                                      let q115 := Space.hom q10 q112
                                                                      exact fun (q1 : Probe) => have q117 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q114 := (fun
                                                                        (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → Grain G) (q9 : Plot q8) => have q111 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                        (Arr q11.obj q6.obj)) (q13 : NSA.Obj.El q11.obj → Grain G) (q14 : Plot q13) => have q108 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj))
                                                                        (q17 : (j : NSA.Obj.El q15.obj) → Flag (q4 (ieval q7 (ieval q12 (ieval q16 j))))) (q18 : Plot q17) => have q106 := (fun (q19 : Probe) (q20 : NSA.Obj.El
                                                                        (Arr q19.obj q15.obj)) (q21 : (j : NSA.Obj.El q19.obj) → Flag (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 j)))))) (q22 : Plot q21) => have q100 := (fun (q23 : Probe)
                                                                        (q24 : NSA.Obj.El (Arr q23.obj q19.obj)) (q25 : (j : NSA.Obj.El q23.obj) → NSA.Obj.El (IPred (grid (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 j))))) (q13
                                                                        (ieval q16 (ieval q20 (ieval q24 j))))))) (q26 : Plot q25) => have q27 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q23 :);
                                                                        have q32 := (fun (q30 : NSA.Obj.El q23.obj) => @HFinset.pred._proof_1 (fixed ℝ) ((q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q30))))).points) :);
                                                                        have q33 := (Plot.app (@legal_ieval_const q23.obj q19.obj q24 q23) (plot_id q23) :); have q34 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q23) q33 :);
                                                                        have q35 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q23) q34 :); have q36 := (Plot.app (@legal_ieval_const q11.obj q6.obj q12 q23) q35 :);
                                                                        have q37 := (Plot.app (@Grain.legal_points G q23) (Plot.app (Plot.asLegal q9 q23) q36) :); have q38 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2)
                                                                        (@legal_auto _ _ _ q28 q29 q23) q37 :); have q40 := (@Transfer.Prog.plot_push _ _ q39 _ _ (fun i => HFinset.pred (q8 (ieval q12 (ieval q16 (ieval q20
                                                                        (ieval q24 i))))).points) (@legal_auto _ _ _ q28 q29 q23) (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q38) :); have q41 := (Transfer.Prog.plot_readType _ (fun ρ =>
                                                                        Subtype ρ.2) q40 :); have q42 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index (q8 (ieval q12 (ieval q16 (ieval q20
                                                                        (ieval q24 i)))))) q27 q41 :); have q45 := (fun (q43 : NSA.Obj.El q23.obj) => @HFinset.pred._proof_1 (fixed ℝ) ((q13 (ieval q16 (ieval q20
                                                                        (ieval q24 q43)))).points) :); have q46 := (Plot.app (@Grain.legal_points G q23) (Plot.app (Plot.asLegal q14 q23) q35) :); have q47 := (Transfer.Prog.plot_push _
                                                                        (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q28 q29 q23) q46 :); have q48 := (@Transfer.Prog.plot_push _ _ q39 _ _ (fun i => HFinset.pred (q13 (ieval q16 (ieval q20
                                                                        (ieval q24 i)))).points) (@legal_auto _ _ _ q28 q29 q23) (@Transfer.Prog.plot_read _ _ _ _ _ _ q45 q47) :); have q49 := (Transfer.Prog.plot_readType _ (fun ρ =>
                                                                        Subtype ρ.2) q48 :); have q50 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index (q13 (ieval q16 (ieval q20 (ieval q24 i))))) q42 q49 :);
                                                                        have q51 := (Transfer.Prog.plot_readType _ (fun ρ => ρ.1.2 × ρ.2) q50 :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ (@Sub.legal_join G κ C q23) (fun i => grid (q8
                                                                        (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))) (q13 (ieval q16 (ieval q20 (ieval q24 i))))) q51 :); have q56 := (fun (q53 : NSA.Obj.El q23.obj) =>
                                                                        have q54 := (@Grain.instSmallIndex G (q13 (ieval q16 (ieval q20 (ieval q24 q53)))) :); have q55 := (@Grain.instSmallIndex G (q8 (ieval q12 (ieval q16 (ieval q20
                                                                        (ieval q24 q53))))) :); (@Scale.instSmallProdObj _ _ _ q55 q54 :) :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ q52 q56 (@plot_proof q23 _ q56) :); have q58 := (Plot.app
                                                                        (@legal_ieval_const q6.obj q2.obj q7 q23) q36 :); have q59 := (Plot.app q57 (Plot.app (Plot.asLegal q5 q23) q58) :); have q98 := (fun (q60 : Probe) (q61 : NSA.Obj.El
                                                                        (Arr q60.obj q23.obj)) (q62 : (j : NSA.Obj.El q60.obj) → NSA.Obj.El (grid (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q61 j)))))) (q13 (ieval q16 (ieval q20
                                                                        (ieval q24 (ieval q61 j))))))) (q63 : Plot q62) => have q64 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q60 :);
                                                                        have q67 := (fun (q65 : NSA.Obj.El q60.obj) => @HFinset.pred._proof_1 (fixed ℝ) ((q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q61 q65)))))).points) :);
                                                                        have q68 := (Plot.app (@legal_ieval_const q60.obj q23.obj q61 q60) (plot_id q60) :); have q69 := (Plot.app (@legal_ieval_const q23.obj q19.obj q24 q60) q68 :);
                                                                        have q70 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q60) q69 :); have q71 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q60) q70 :);
                                                                        have q72 := (Plot.app (@legal_ieval_const q11.obj q6.obj q12 q60) q71 :); have q73 := (Plot.app (@Grain.legal_points G q60) (Plot.app (Plot.asLegal q9 q60) q72) :);
                                                                        have q74 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q28 q29 q60) q73 :); have q75 := (@Transfer.Prog.plot_push _ _ q39 _ _ (fun i =>
                                                                        HFinset.pred (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q61 i)))))).points) (@legal_auto _ _ _ q28 q29 q60)
                                                                        (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q74) :); have q76 := (Transfer.Prog.plot_readType _ (fun ρ => Subtype ρ.2) q75 :); have q77 := (@Transfer.Prog.plot_push _ _
                                                                        (fun ρ => Type) _ _ (fun i => Grain.index (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q61 i))))))) q64 q76 :); have q80 := (fun (q78 : NSA.Obj.El q60.obj) =>
                                                                        @HFinset.pred._proof_1 (fixed ℝ) ((q13 (ieval q16 (ieval q20 (ieval q24 (ieval q61 q78))))).points) :); have q81 := (Plot.app (@Grain.legal_points G q60) (Plot.app
                                                                        (Plot.asLegal q14 q60) q71) :); have q82 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q28 q29 q60) q81 :);
                                                                        have q83 := (@Transfer.Prog.plot_push _ _ q39 _ _ (fun i => HFinset.pred (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q61 i))))).points) (@legal_auto _ _ _ q28 q29 q60)
                                                                        (@Transfer.Prog.plot_read _ _ _ _ _ _ q80 q82) :); have q84 := (Transfer.Prog.plot_readType _ (fun ρ => Subtype ρ.2) q83 :); have q85 := (@Transfer.Prog.plot_push _ _
                                                                        (fun ρ => Type) _ _ (fun i => Grain.index (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q61 i)))))) q77 q84 :); have q86 := (Transfer.Prog.plot_readType _ (fun ρ =>
                                                                        ρ.1.2 × ρ.2) q85 :); have q87 := (@Plot.app _ _ _ _ _ _ _ _ (legal_ieval q60) (fun i => grid (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q61 i)))))) (q13
                                                                        (ieval q16 (ieval q20 (ieval q24 (ieval q61 i)))))) q86 :); have q88 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (fixed Prop) q60 :);
                                                                        have q89 := (Plot.app (Plot.app q87 q88) (Plot.app (Plot.asLegal q26 q60) q68) :); have q90 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q60) q72 :);
                                                                        have q91 := (Plot.app (@legal_lo G κ C q60) (Plot.app (Plot.asLegal q5 q60) q90) :); have q92 := (Plot.app q91 (Plot.app (Plot.asLegal q9 q60) q72) :);
                                                                        have q93 := (Plot.app q92 (Plot.app (Plot.asLegal q14 q60) q71) :); have q94 := (Plot.app q93 (Plot.app (Plot.asLegal q18 q60) q70) :); have q95 := (Plot.app q94
                                                                        (Plot.app (Plot.asLegal q22 q60) q69) :); have q96 := (Plot.app (@Sub.legal_bot G κ C q60) (Plot.app (Plot.asLegal q5 q60) q90) :); (@plot_ite _ _ _ _ _ (fun i =>
                                                                        Classical.propDecidable (q62 i ∈ q25 (ieval q61 i))) _ _ (Plot.app (legal_truth q60) (Plot.app q89 q63)) (Plot.app q95 q63) q96 :) :); have q99 := (@plot_fun q23
                                                                        (fun i => NSA.Obj.El (grid (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))) (q13 (ieval q16 (ieval q20 (ieval q24 i)))))) (fun i x => Obj.Sub (q4 (ieval q7
                                                                        (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))))) q10 C.zoneSpace (fun i => instLawElInternalSpaceDyn (grid (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))
                                                                        (q13 (ieval q16 (ieval q20 (ieval q24 i)))))) (fun i x => Sub.instLawZoneSpace) (fun (i : NSA.Obj.El q23.obj) => fun (x58 : NSA.Obj.El (grid (q8 (ieval q12 (ieval q16
                                                                        (ieval q20 (ieval q24 i))))) (q13 (ieval q16 (ieval q20 (ieval q24 i)))))) => @ite (Obj.Sub (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))))
                                                                        (x58 ∈ q25 i) (Classical.propDecidable (x58 ∈ q25 i)) (lo (q17 (ieval q20 (ieval q24 i))) (q21 (ieval q24 i)) x58) ⊥) q98 :); (Plot.app q59 q99 :) :); (@plot_fun q19
                                                                        (fun i => NSA.Obj.El (IPred (grid (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q13 (ieval q16 (ieval q20 i)))))) (fun i x => Obj.Sub (q4 (ieval q7 (ieval q12 (ieval q16
                                                                        (ieval q20 i)))))) q10 C.zoneSpace (fun i => instLawElInternalSpaceDyn (IPred (grid (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q13 (ieval q16 (ieval q20 i))))))
                                                                        (fun i x => Sub.instLawZoneSpace) (fun (i : NSA.Obj.El q19.obj) => fun (u : NSA.Obj.El (IPred (grid (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q13 (ieval q16
                                                                        (ieval q20 i)))))) => @Sub.join G κ C (grid (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q13 (ieval q16 (ieval q20 i)))) _ (q4 (ieval q7 (ieval q12 (ieval q16
                                                                        (ieval q20 i))))) (fun (x33 : NSA.Obj.El (grid (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q13 (ieval q16 (ieval q20 i))))) => @ite (Obj.Sub (q4 (ieval q7 (ieval q12
                                                                        (ieval q16 (ieval q20 i)))))) (x33 ∈ u) (Classical.propDecidable (x33 ∈ u)) (lo (q17 (ieval q20 i)) (q21 i) x33) ⊥)) q100 :) :); (@plot_fun q15 (fun i => Flag (q4
                                                                        (ieval q7 (ieval q12 (ieval q16 i))))) (fun i x => NSA.Obj.El (IPred (grid (q8 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)))) → Obj.Sub (q4 (ieval q7 (ieval q12
                                                                        (ieval q16 i))))) (space C) (Space.hom q10 C.zoneSpace) (fun i => instLawSpace) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q15.obj) => fun (Y : Flag (q4
                                                                        (ieval q7 (ieval q12 (ieval q16 i))))) => fun (u : NSA.Obj.El (IPred (grid (q8 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i))))) => @Sub.join G κ C (grid (q8 (ieval q12
                                                                        (ieval q16 i))) (q13 (ieval q16 i))) _ (q4 (ieval q7 (ieval q12 (ieval q16 i)))) (fun (x30 : NSA.Obj.El (grid (q8 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)))) =>
                                                                        @ite (Obj.Sub (q4 (ieval q7 (ieval q12 (ieval q16 i))))) (x30 ∈ u) (Classical.propDecidable (x30 ∈ u)) (lo (q17 i) Y x30) ⊥)) q106 :) :); (@plot_fun q11 (fun i => Flag
                                                                        (q4 (ieval q7 (ieval q12 i)))) (fun i x => Flag (q4 (ieval q7 (ieval q12 i))) → NSA.Obj.El (IPred (grid (q8 (ieval q12 i)) (q13 i))) → Obj.Sub (q4 (ieval q7
                                                                        (ieval q12 i)))) (space C) q109 (fun i => instLawSpace) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q11.obj) => fun (X : Flag (q4 (ieval q7 (ieval q12 i)))) =>
                                                                        fun (Y : Flag (q4 (ieval q7 (ieval q12 i)))) => fun (u : NSA.Obj.El (IPred (grid (q8 (ieval q12 i)) (q13 i)))) => @Sub.join G κ C (grid (q8 (ieval q12 i)) (q13 i)) _
                                                                        (q4 (ieval q7 (ieval q12 i))) (fun (x28 : NSA.Obj.El (grid (q8 (ieval q12 i)) (q13 i))) => @ite (Obj.Sub (q4 (ieval q7 (ieval q12 i)))) (x28 ∈ u)
                                                                        (Classical.propDecidable (x28 ∈ u)) (lo X Y x28) ⊥)) q108 :) :); (@plot_fun q6 (fun i => Grain G) (fun i x => Flag (q4 (ieval q7 i)) → Flag (q4
                                                                        (ieval q7 i)) → NSA.Obj.El (IPred (grid (q8 i) x)) → Obj.Sub (q4 (ieval q7 i))) q10 q112 (fun i => Grain.instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun
                                                                        (i : NSA.Obj.El q6.obj) => fun {r : Grain G} => fun (X : Flag (q4 (ieval q7 i))) => fun (Y : Flag (q4 (ieval q7 i))) => fun (u : NSA.Obj.El (IPred (grid (q8 i) r))) =>
                                                                        @Sub.join G κ C (grid (q8 i) r) _ (q4 (ieval q7 i)) (fun (x26 : NSA.Obj.El (grid (q8 i) r)) => @ite (Obj.Sub (q4 (ieval q7 i))) (x26 ∈ u) (Classical.propDecidable
                                                                        (x26 ∈ u)) (lo X Y x26) ⊥)) q111 :) :); (@plot_fun q2 (fun i => Grain G) (fun i x => {r : Grain G} → Flag (q4 i) → Flag (q4 i) → NSA.Obj.El (IPred (grid x r)) → Obj.Sub
                                                                        (q4 i)) q10 q115 (fun i => Grain.instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q2.obj) => fun {s : Grain G} => fun {r : Grain G} => fun
                                                                        (X : Flag (q4 i)) => fun (Y : Flag (q4 i)) => fun (u : NSA.Obj.El (IPred (grid s r))) => @Sub.join G κ C (grid s r) _ (q4 i) (fun (x24 : NSA.Obj.El (grid s r)) => @ite
                                                                        (Obj.Sub (q4 i)) (x24 ∈ u) (Classical.propDecidable (x24 ∈ u)) (lo X Y x24) ⊥)) q114 :) :);
                                                                        (@plot_fun q1 (fun i => HX.Obj C) (fun i x => {s r : Grain G} → Flag x → Flag x → NSA.Obj.El (IPred (grid s r)) → Obj.Sub x)
                                                                           (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (Space.hom q10 q115) (fun i =>
                                                                           instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q1.obj) => fun {V : HX.Obj C} => fun {s : Grain G} => fun {r : Grain G} =>
                                                                           fun (X : Flag V) => fun (Y : Flag V) => fun (u : NSA.Obj.El (IPred (grid s r))) => @Sub.join G κ C (grid s r) _ V (fun (x21 : NSA.Obj.El (grid s r)) => @ite
                                                                           (Obj.Sub V) (x21 ∈ u) (Classical.propDecidable (x21 ∈ u)) (lo X Y x21) ⊥)) q117 :))
set_option maxRecDepth 100000 in
theorem legal_pre : Legal (@pre G κ C) := by unfold pre; (set_option backward.isDefEq.respectTransparency false in
                                                                   let q10 := internalSpace Dyn
                                                                   have q43 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                   let q44 := fixed ℝ
                                                                   let q45 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q44
                                                                   let q51 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop
                                                                   let q53 := fun (ρ : Sigma q51) => Subtype ρ.2
                                                                   let q147 := Space.hom (space C) (Space.hom q10 C.zoneSpace)
                                                                   let q150 := Space.hom (space C) q147
                                                                   let q153 := Space.hom q10 q150
                                                                   exact fun (q1 : Probe) => have q155 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q152 := (fun
                                                                     (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → Grain G) (q9 : Plot q8) => have q149 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                     (Arr q11.obj q6.obj)) (q13 : NSA.Obj.El q11.obj → Grain G) (q14 : Plot q13) => have q146 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj))
                                                                     (q17 : (j : NSA.Obj.El q15.obj) → Flag (q4 (ieval q7 (ieval q12 (ieval q16 j))))) (q18 : Plot q17) => have q144 := (fun (q19 : Probe) (q20 : NSA.Obj.El
                                                                     (Arr q19.obj q15.obj)) (q21 : (j : NSA.Obj.El q19.obj) → Flag (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 j)))))) (q22 : Plot q21) => have q142 := (fun (q23 : Probe)
                                                                     (q24 : NSA.Obj.El (Arr q23.obj q19.obj)) (q25 : (j : NSA.Obj.El q23.obj) → NSA.Obj.El (grid (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 j))))) (q13 (ieval q16
                                                                     (ieval q20 (ieval q24 j)))))) (q26 : Plot q25) => have q27 := (Plot.app (@legal_ieval_const q23.obj q19.obj q24 q23) (plot_id q23) :); have q28 := (Plot.app
                                                                     (@legal_ieval_const q19.obj q15.obj q20 q23) q27 :); have q29 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q23) q28 :); have q30 := (Plot.app
                                                                     (@legal_ieval_const q11.obj q6.obj q12 q23) q29 :); have q31 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q23) q30 :); have q32 := (Plot.app (@legal_span G κ C q23)
                                                                     (Plot.app (Plot.asLegal q5 q23) q31) :); have q33 := (Plot.app q32 (Plot.app (Plot.asLegal q9 q23) q30) :); have q34 := (Plot.app q33 (Plot.app
                                                                     (Plot.asLegal q14 q23) q29) :); have q35 := (Plot.app q34 (Plot.app (Plot.asLegal q18 q23) q28) :); have q36 := (Plot.app q35 (Plot.app (Plot.asLegal q22 q23) q27) :);
                                                                     have q41 := (fun (q37 : NSA.Obj.El q23.obj) => have q38 := (@Grain.instSmallIndex G (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q37))))) :);
                                                                     have q39 := (@Grain.instSmallIndex G (q13 (ieval q16 (ieval q20 (ieval q24 q37)))) :); (@testable_prod _ _ (@Scale.Small.testable _ _ q38)
                                                                     (@Scale.Small.testable _ _ q39) :) :); have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q23 :); have q48 := (fun
                                                                     (q46 : NSA.Obj.El q23.obj) => @HFinset.pred._proof_1 q44 ((q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q46))))).points) :); have q49 := (Plot.app
                                                                     (@Grain.legal_points G q23) (Plot.app (Plot.asLegal q9 q23) q30) :); have q50 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q43 q45 q23) q49 :);
                                                                     have q52 := (@Transfer.Prog.plot_push _ _ q51 _ _ (fun i => HFinset.pred (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))).points) (@legal_auto _ _ _ q43 q45 q23)
                                                                     (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q50) :); have q54 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index (q8 (ieval q12 (ieval q16 (ieval q20
                                                                     (ieval q24 i)))))) q42 (Transfer.Prog.plot_readType _ q53 q52) :); have q57 := (fun (q55 : NSA.Obj.El q23.obj) => @HFinset.pred._proof_1 q44 ((q13 (ieval q16 (ieval q20
                                                                     (ieval q24 q55)))).points) :); have q58 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 (@Transfer.Prog.plot_push q23 _ _ _ _ _ (@legal_auto _ _ _ q43 q45 q23)
                                                                     (@Plot.app q23 _ _ q10 q10 _ _ _ (@Grain.legal_points G q23) _ (Plot.app (Plot.asLegal q14 q23) q29))) :); have q59 := (@Transfer.Prog.plot_push _ _ q51 _ _ (fun i =>
                                                                     HFinset.pred (q13 (ieval q16 (ieval q20 (ieval q24 i)))).points) (@legal_auto _ _ _ q43 q45 q23) q58 :); have q60 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _
                                                                     (fun i => Grain.index (q13 (ieval q16 (ieval q20 (ieval q24 i))))) q54 (Transfer.Prog.plot_readType _ q53 q59) :); have q61 := (Transfer.Prog.plot_readType _ (fun ρ =>
                                                                     ρ.1.2 × ρ.2) q60 :); have q62 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (fixed Prop) q23 :);
                                                                     have q139 : (∀ (q63 : Probe) (q64 : NSA.Obj.El (Arr q63.obj q23.obj)) (q65 : (j : NSA.Obj.El q63.obj) → NSA.Obj.El (grid (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24
                                                                       (ieval q64 j)))))) (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q64 j))))))), Plot q65 → Plot fun i => truthData (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ)
                                                                       (fun ρ => ρ.fst.snd < ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q44 (Transfer.Prog.push Unit (fun ρ => ℝ) q44 Transfer.Prog.empty (total (q25
                                                                       (ieval q64 i)))) (total (q65 i))) ∨ total (q25 (ieval q64 i)) = total (q65 i) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd < ρ.snd)
                                                                       (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q44 (Transfer.Prog.push Unit (fun ρ => ℝ) q44 Transfer.Prog.empty (x (q25 (ieval q64 i)))) (x (q65 i))))) := (fun
                                                                     (q63 : Probe) (q64 : NSA.Obj.El (Arr q63.obj q23.obj)) (q65 : (j : NSA.Obj.El q63.obj) → NSA.Obj.El (grid (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24
                                                                     (ieval q64 j)))))) (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q64 j))))))) (q66 : Plot q65) => have q67 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                     (Option Unit))) Transfer.Prog.empty q63 :); have q70 := (fun (q68 : NSA.Obj.El q63.obj) => @instAddHy._proof_1 ℝ Real.instAdd (x (q25 (ieval q64 q68))) (y (q25
                                                                     (ieval q64 q68))) :); have q73 := (fun (q71 : NSA.Obj.El q63.obj) => @ival._proof_1 q44 (HFinset.pred (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24
                                                                     (ieval q64 q71)))))).points) (ifst (q25 (ieval q64 q71))) :); have q76 := (fun (q74 : NSA.Obj.El q63.obj) => @HFinset.pred._proof_1 q44 ((q8 (ieval q12 (ieval q16
                                                                     (ieval q20 (ieval q24 (ieval q64 q74)))))).points) :); have q77 := (Plot.app (@legal_ieval_const q63.obj q23.obj q64 q63) (plot_id q63) :); have q78 := (Plot.app
                                                                     (@legal_ieval_const q23.obj q19.obj q24 q63) q77 :); have q79 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q63) q78 :); have q80 := (Plot.app
                                                                     (@legal_ieval_const q15.obj q11.obj q16 q63) q79 :); have q81 := (Plot.app (@legal_ieval_const q11.obj q6.obj q12 q63) q80 :); have q82 := (Plot.app
                                                                     (@Grain.legal_points G q63) (Plot.app (Plot.asLegal q9 q63) q81) :); have q83 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q43 q45 q63) q82 :);
                                                                     have q84 := (@Transfer.Prog.plot_push _ _ q51 _ _ (fun i => HFinset.pred (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q64 i)))))).points)
                                                                     (@legal_auto _ _ _ q43 q45 q63) (@Transfer.Prog.plot_read _ _ _ _ _ _ q76 q83) :); have q87 := (fun (q85 : NSA.Obj.El q63.obj) => @ifst._proof_1 (Grain.index (q8
                                                                     (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q64 q85))))))) (Grain.index (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q64 q85)))))) (q25 (ieval q64 q85)) :);
                                                                     have q90 := (fun (q88 : NSA.Obj.El q63.obj) => @HFinset.pred._proof_1 q44 ((q13 (ieval q16 (ieval q20 (ieval q24 (ieval q64 q88))))).points) :); have q91 := (Plot.app
                                                                     (@Grain.legal_points G q63) (Plot.app (Plot.asLegal q14 q63) q80) :); have q92 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q43 q45 q63) q91 :);
                                                                     have q93 := (@Transfer.Prog.plot_push _ _ q51 _ _ (fun i => HFinset.pred (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q64 i))))).points) (@legal_auto _ _ _ q43 q45 q63)
                                                                     (@Transfer.Prog.plot_read _ _ _ _ _ _ q90 q92) :); have q94 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index (q8 (ieval q12 (ieval q16 (ieval q20
                                                                     (ieval q24 (ieval q64 i))))))) q67 (@Transfer.Prog.plot_readType q63 _ q53 _ q84) :); have q95 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index
                                                                     (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q64 i)))))) q94 (Transfer.Prog.plot_readType _ q53 q93) :); have q96 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q95
                                                                     (Plot.app (Plot.asLegal q26 q63) q77) :); let q97 := (fun i => ISub (HFinset.pred (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q64 i)))))).points) :);
                                                                     have q98 := (@Transfer.Prog.plot_push _ _ q53 q97 _ (fun i => ifst (q25 (ieval q64 i))) q84 (@Transfer.Prog.plot_read _ _ _ _ _ _ q87 q96) :);
                                                                     have q99 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => x (q25 (ieval q64 i))) q67 (@Transfer.Prog.plot_read _ _ _ _ _ _ q73 q98) :); have q102 := (fun
                                                                     (q100 : NSA.Obj.El q63.obj) => @ival._proof_1 q44 (HFinset.pred (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q64 q100))))).points) (isnd (q25 (ieval q64 q100))) :);
                                                                     have q105 := (fun (q103 : NSA.Obj.El q63.obj) => @isnd._proof_1 (Grain.index (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q64 q103))))))) (Grain.index (q13
                                                                     (ieval q16 (ieval q20 (ieval q24 (ieval q64 q103)))))) (q25 (ieval q64 q103)) :); let q106 := (fun i => ISub (HFinset.pred (q13 (ieval q16 (ieval q20 (ieval q24
                                                                     (ieval q64 i))))).points) :); have q107 := (@Transfer.Prog.plot_push _ _ q53 q106 _ (fun i => isnd (q25 (ieval q64 i))) q93
                                                                     (@Transfer.Prog.plot_read _ _ _ _ _ _ q105 q96) :); have q108 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => y (q25 (ieval q64 i))) q99
                                                                     (@Transfer.Prog.plot_read _ _ _ _ _ _ q102 q107) :); have q109 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => total (q25 (ieval q64 i))) q67
                                                                     (@Transfer.Prog.plot_read _ _ _ _ _ _ q70 q108) :); have q112 := (fun (q110 : NSA.Obj.El q63.obj) => @instAddHy._proof_1 ℝ Real.instAdd (x (q65 q110)) (y (q65 q110)) :);
                                                                     have q115 := (fun (q113 : NSA.Obj.El q63.obj) => @ival._proof_1 q44 (HFinset.pred (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q64 q113)))))).points) (ifst
                                                                     (q65 q113)) :); have q118 := (fun (q116 : NSA.Obj.El q63.obj) => @ifst._proof_1 (Grain.index (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q64 q116)))))))
                                                                     (Grain.index (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q64 q116)))))) (q65 q116) :); have q119 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q118
                                                                     (@Transfer.Prog.plot_push q63 _ _ _ _ q65 q95 q66) :); have q120 := (@Transfer.Prog.plot_push _ _ q53 q97 _ (fun i => ifst (q65 i)) q84 q119 :);
                                                                     have q121 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => x (q65 i)) q67 (@Transfer.Prog.plot_read _ _ _ _ _ _ q115 q120) :); have q124 := (fun
                                                                     (q122 : NSA.Obj.El q63.obj) => @ival._proof_1 q44 (HFinset.pred (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q64 q122))))).points) (isnd (q65 q122)) :); have q127 := (fun
                                                                     (q125 : NSA.Obj.El q63.obj) => @isnd._proof_1 (Grain.index (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q64 q125))))))) (Grain.index (q13 (ieval q16 (ieval q20
                                                                     (ieval q24 (ieval q64 q125)))))) (q65 q125) :); have q128 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q127 (@Transfer.Prog.plot_push q63 _ _ _ _ q65 q95 q66) :);
                                                                     have q129 := (@Transfer.Prog.plot_push _ _ q53 q106 _ (fun i => isnd (q65 i)) q93 q128 :); have q130 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => y
                                                                     (q65 i)) q121 (@Transfer.Prog.plot_read _ _ _ _ _ _ q124 q129) :); have q131 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => total (q65 i)) q109
                                                                     (@Transfer.Prog.plot_read _ _ _ _ _ _ q112 q130) :); have q132 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q131 :); have q133 := (@legal_auto _ _ _
                                                                     (NSA.instAllLegalEl (GermKit.U.standard Type)) q44 q63 :); have q134 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_internal_eq q63) q133) (fun i => total (q25
                                                                     (ieval q64 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q70 q108) :); have q135 := (@Plot.app _ _ _ _ _ _ _ _ q134 (fun i => total (q65 i))
                                                                     (@Transfer.Prog.plot_read _ _ _ _ _ _ q112 q130) :); have q136 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => x (q65 i)) q99
                                                                     (@Transfer.Prog.plot_read _ _ _ _ _ _ q115 q120) :); have q137 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q136 :); have q138 := (Plot.app (Plot.app
                                                                     (legal_or q63) q132) (Plot.app (Plot.app (legal_and q63) q135) q137) :); (Plot.app (legal_truthData q63) q138 :) :); have q140 := (@plot_fun q23 (fun i => NSA.Obj.El (grid
                                                                     (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))) (q13 (ieval q16 (ieval q20 (ieval q24 i)))))) (fun i x => Hy Prop) q10 q10 (fun i => instLawElInternalSpaceDyn (grid
                                                                     (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))) (q13 (ieval q16 (ieval q20 (ieval q24 i)))))) (fun i x => instLawElInternalSpaceDyn (fixed Prop)) (fun i q =>
                                                                     truthData (total (q25 i) < total q ∨ total (q25 i) = total q ∧ x (q25 i) < x q)) q139 :); (@Plot.app _ _ _ _ _ _ _ _ q36 (fun i => before (q25 i))
                                                                     (@plot_opack _ _ _ q41 _ q61 q62 q140) :) :); (@plot_fun q19 (fun i => NSA.Obj.El (grid (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q13 (ieval q16 (ieval q20 i)))))
                                                                     (fun i x => Obj.Sub (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 i)))))) q10 C.zoneSpace (fun i => instLawElInternalSpaceDyn (grid (q8 (ieval q12 (ieval q16
                                                                     (ieval q20 i)))) (q13 (ieval q16 (ieval q20 i))))) (fun i x => Sub.instLawZoneSpace) (fun i p => span (q17 (ieval q20 i)) (q21 i) (before p)) q142 :) :); (@plot_fun q15
                                                                     (fun i => Flag (q4 (ieval q7 (ieval q12 (ieval q16 i))))) (fun i x => NSA.Obj.El (grid (q8 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i))) → Obj.Sub (q4 (ieval q7
                                                                     (ieval q12 (ieval q16 i))))) (space C) (Space.hom q10 C.zoneSpace) (fun i => instLawSpace) (fun i x => instLawForallHom) (fun i Y p => span (q17 i) Y
                                                                     (before p)) q144 :) :); (@plot_fun q11 (fun i => Flag (q4 (ieval q7 (ieval q12 i)))) (fun i x => Flag (q4 (ieval q7 (ieval q12 i))) → NSA.Obj.El (grid (q8 (ieval q12 i))
                                                                     (q13 i)) → Obj.Sub (q4 (ieval q7 (ieval q12 i)))) (space C) q147 (fun i => instLawSpace) (fun i x => instLawForallHom) (fun i X Y p => span X Y (before p)) q146 :) :);
                                                                     (@plot_fun q6 (fun i => Grain G) (fun i x => Flag (q4 (ieval q7 i)) → Flag (q4 (ieval q7 i)) → NSA.Obj.El (grid (q8 i) x) → Obj.Sub (q4 (ieval q7 i))) q10 q150 (fun i =>
                                                                     Grain.instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i {r} X Y p => span X Y (before p)) q149 :) :); (@plot_fun q2 (fun i => Grain G) (fun i x =>
                                                                     {r : Grain G} → Flag (q4 i) → Flag (q4 i) → NSA.Obj.El (grid x r) → Obj.Sub (q4 i)) q10 q153 (fun i => Grain.instLawInternalSpaceDyn) (fun i x => instLawForallHom)
                                                                     (fun i {s r} X Y p => span X Y (before p)) q152 :) :); (@plot_fun q1 (fun i => HX.Obj C) (fun i x => {s r : Grain G} → Flag x → Flag x → NSA.Obj.El (grid s r) → Obj.Sub x)
                                                                                                                               (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C)))
                                                                                                                               (Space.hom q10 q153) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom)
                                                                                                                               (fun i {V} {s r} X Y p => span X Y (before p)) q155 :))
set_option maxRecDepth 100000 in
theorem legal_post : Legal (@post G κ C) := by unfold post; (set_option backward.isDefEq.respectTransparency false in
                                                                      let q10 := internalSpace Dyn
                                                                      have q41 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                      let q42 := fixed ℝ
                                                                      let q43 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q42
                                                                      let q49 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop
                                                                      let q51 := fun (ρ : Sigma q49) => Subtype ρ.2
                                                                      let q152 := Space.hom (space C) (Space.hom q10 C.zoneSpace)
                                                                      let q155 := Space.hom (space C) q152
                                                                      let q158 := Space.hom q10 q155
                                                                      exact fun (q1 : Probe) => have q160 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q157 := (fun
                                                                        (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → Grain G) (q9 : Plot q8) => have q154 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                        (Arr q11.obj q6.obj)) (q13 : NSA.Obj.El q11.obj → Grain G) (q14 : Plot q13) => have q151 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj))
                                                                        (q17 : (j : NSA.Obj.El q15.obj) → Flag (q4 (ieval q7 (ieval q12 (ieval q16 j))))) (q18 : Plot q17) => have q149 := (fun (q19 : Probe) (q20 : NSA.Obj.El
                                                                        (Arr q19.obj q15.obj)) (q21 : (j : NSA.Obj.El q19.obj) → Flag (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 j)))))) (q22 : Plot q21) => have q147 := (fun (q23 : Probe)
                                                                        (q24 : NSA.Obj.El (Arr q23.obj q19.obj)) (q25 : (j : NSA.Obj.El q23.obj) → NSA.Obj.El (grid (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 j))))) (q13 (ieval q16
                                                                        (ieval q20 (ieval q24 j)))))) (q26 : Plot q25) => have q27 := (Plot.app (@legal_ieval_const q23.obj q19.obj q24 q23) (plot_id q23) :); have q28 := (Plot.app
                                                                        (@legal_ieval_const q19.obj q15.obj q20 q23) q27 :); have q29 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q23) q28 :); have q30 := (Plot.app
                                                                        (@legal_ieval_const q11.obj q6.obj q12 q23) q29 :); have q31 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q23) q30 :); have q32 := (Plot.app
                                                                        (@legal_span G κ C q23) (Plot.app (Plot.asLegal q5 q23) q31) :); have q33 := (Plot.app q32 (Plot.app (Plot.asLegal q9 q23) q30) :); have q34 := (Plot.app q33 (Plot.app
                                                                        (Plot.asLegal q14 q23) q29) :); have q35 := (Plot.app q34 (Plot.app (Plot.asLegal q18 q23) q28) :); have q36 := (Plot.app q35 (Plot.app (Plot.asLegal q22 q23) q27) :);
                                                                        have q39 := (fun (q37 : NSA.Obj.El q23.obj) => @plus._proof_1 (grid (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q37))))) (q13 (ieval q16 (ieval q20
                                                                        (ieval q24 q37))))) (q25 q37) (before (q25 q37)) :); have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q23 :);
                                                                        have q46 := (fun (q44 : NSA.Obj.El q23.obj) => @HFinset.pred._proof_1 q42 ((q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q44))))).points) :); have q47 := (Plot.app
                                                                        (@Grain.legal_points G q23) (Plot.app (Plot.asLegal q9 q23) q30) :); have q48 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2)
                                                                        (@legal_auto _ _ _ q41 q43 q23) q47 :); have q50 := (@Transfer.Prog.plot_push _ _ q49 _ _ (fun i => HFinset.pred (q8 (ieval q12 (ieval q16 (ieval q20
                                                                        (ieval q24 i))))).points) (@legal_auto _ _ _ q41 q43 q23) (@Transfer.Prog.plot_read _ _ _ _ _ _ q46 q48) :); have q52 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                        Type) _ _ (fun i => Grain.index (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))) q40 (Transfer.Prog.plot_readType _ q51 q50) :); have q55 := (fun
                                                                        (q53 : NSA.Obj.El q23.obj) => @HFinset.pred._proof_1 q42 ((q13 (ieval q16 (ieval q20 (ieval q24 q53)))).points) :);
                                                                        have q56 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q55 (@Transfer.Prog.plot_push q23 _ _ _ _ _ (@legal_auto _ _ _ q41 q43 q23) (@Plot.app q23 _ _ q10 q10 _ _ _
                                                                        (@Grain.legal_points G q23) _ (Plot.app (Plot.asLegal q14 q23) q29))) :); have q57 := (@Transfer.Prog.plot_push _ _ q49 _ _ (fun i => HFinset.pred (q13 (ieval q16
                                                                        (ieval q20 (ieval q24 i)))).points) (@legal_auto _ _ _ q41 q43 q23) q56 :); have q58 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index (q13
                                                                        (ieval q16 (ieval q20 (ieval q24 i))))) q52 (Transfer.Prog.plot_readType _ q51 q57) :); have q59 := (Transfer.Prog.plot_readType _ (fun ρ => ρ.1.2 × ρ.2) q58 :);
                                                                        have q60 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => grid (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))) (q13 (ieval q16 (ieval q20
                                                                        (ieval q24 i))))) q40 q59 :); have q65 := (fun (q61 : NSA.Obj.El q23.obj) => have q62 := (@Grain.instSmallIndex G (q8 (ieval q12 (ieval q16 (ieval q20
                                                                        (ieval q24 q61))))) :); have q63 := (@Grain.instSmallIndex G (q13 (ieval q16 (ieval q20 (ieval q24 q61)))) :); (@testable_prod _ _ (@Scale.Small.testable _ _ q62)
                                                                        (@Scale.Small.testable _ _ q63) :) :); have q66 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (fixed Prop) q23 :);
                                                                        have q143 : (∀ (q67 : Probe) (q68 : NSA.Obj.El (Arr q67.obj q23.obj)) (q69 : (j : NSA.Obj.El q67.obj) → NSA.Obj.El (grid (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24
                                                                          (ieval q68 j)))))) (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q68 j))))))), Plot q69 → Plot fun i => truthData (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ)
                                                                          (fun ρ => ρ.fst.snd < ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q42 (Transfer.Prog.push Unit (fun ρ => ℝ) q42 Transfer.Prog.empty (total (q25
                                                                          (ieval q68 i)))) (total (q69 i))) ∨ total (q25 (ieval q68 i)) = total (q69 i) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd < ρ.snd)
                                                                          (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q42 (Transfer.Prog.push Unit (fun ρ => ℝ) q42 Transfer.Prog.empty (x (q25 (ieval q68 i)))) (x (q69 i))))) := (fun
                                                                        (q67 : Probe) (q68 : NSA.Obj.El (Arr q67.obj q23.obj)) (q69 : (j : NSA.Obj.El q67.obj) → NSA.Obj.El (grid (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24
                                                                        (ieval q68 j)))))) (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q68 j))))))) (q70 : Plot q69) => have q71 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                        (Option Unit))) Transfer.Prog.empty q67 :); have q74 := (fun (q72 : NSA.Obj.El q67.obj) => @instAddHy._proof_1 ℝ Real.instAdd (x (q25 (ieval q68 q72))) (y (q25
                                                                        (ieval q68 q72))) :); have q77 := (fun (q75 : NSA.Obj.El q67.obj) => @ival._proof_1 q42 (HFinset.pred (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24
                                                                        (ieval q68 q75)))))).points) (ifst (q25 (ieval q68 q75))) :); have q80 := (fun (q78 : NSA.Obj.El q67.obj) => @HFinset.pred._proof_1 q42 ((q8 (ieval q12 (ieval q16
                                                                        (ieval q20 (ieval q24 (ieval q68 q78)))))).points) :); have q81 := (Plot.app (@legal_ieval_const q67.obj q23.obj q68 q67) (plot_id q67) :); have q82 := (Plot.app
                                                                        (@legal_ieval_const q23.obj q19.obj q24 q67) q81 :); have q83 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q67) q82 :); have q84 := (Plot.app
                                                                        (@legal_ieval_const q15.obj q11.obj q16 q67) q83 :); have q85 := (Plot.app (@legal_ieval_const q11.obj q6.obj q12 q67) q84 :); have q86 := (Plot.app
                                                                        (@Grain.legal_points G q67) (Plot.app (Plot.asLegal q9 q67) q85) :); have q87 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2)
                                                                        (@legal_auto _ _ _ q41 q43 q67) q86 :); have q88 := (@Transfer.Prog.plot_push _ _ q49 _ _ (fun i => HFinset.pred (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24
                                                                        (ieval q68 i)))))).points) (@legal_auto _ _ _ q41 q43 q67) (@Transfer.Prog.plot_read _ _ _ _ _ _ q80 q87) :); have q91 := (fun (q89 : NSA.Obj.El q67.obj) =>
                                                                        @ifst._proof_1 (Grain.index (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q68 q89))))))) (Grain.index (q13 (ieval q16 (ieval q20 (ieval q24
                                                                        (ieval q68 q89)))))) (q25 (ieval q68 q89)) :); have q94 := (fun (q92 : NSA.Obj.El q67.obj) => @HFinset.pred._proof_1 q42 ((q13 (ieval q16 (ieval q20 (ieval q24
                                                                        (ieval q68 q92))))).points) :); have q95 := (Plot.app (@Grain.legal_points G q67) (Plot.app (Plot.asLegal q14 q67) q84) :); have q96 := (Transfer.Prog.plot_push _
                                                                        (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q41 q43 q67) q95 :); have q97 := (@Transfer.Prog.plot_push _ _ q49 _ _ (fun i => HFinset.pred (q13 (ieval q16 (ieval q20
                                                                        (ieval q24 (ieval q68 i))))).points) (@legal_auto _ _ _ q41 q43 q67) (@Transfer.Prog.plot_read _ _ _ _ _ _ q94 q96) :); have q98 := (@Transfer.Prog.plot_push _ _
                                                                        (fun ρ => Type) _ _ (fun i => Grain.index (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q68 i))))))) q71 (@Transfer.Prog.plot_readType q67 _ q51 _ q88) :);
                                                                        have q99 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q68 i)))))) q98
                                                                        (Transfer.Prog.plot_readType _ q51 q97) :); have q100 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q99 (Plot.app (Plot.asLegal q26 q67) q81) :);
                                                                        let q101 := (fun i => ISub (HFinset.pred (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q68 i)))))).points) :);
                                                                        have q102 := (@Transfer.Prog.plot_push _ _ q51 q101 _ (fun i => ifst (q25 (ieval q68 i))) q88 (@Transfer.Prog.plot_read _ _ _ _ _ _ q91 q100) :);
                                                                        have q103 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => x (q25 (ieval q68 i))) q71 (@Transfer.Prog.plot_read _ _ _ _ _ _ q77 q102) :); have q106 := (fun
                                                                        (q104 : NSA.Obj.El q67.obj) => @ival._proof_1 q42 (HFinset.pred (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q68 q104))))).points) (isnd (q25 (ieval q68 q104))) :);
                                                                        have q109 := (fun (q107 : NSA.Obj.El q67.obj) => @isnd._proof_1 (Grain.index (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 (ieval q68 q107))))))) (Grain.index (q13
                                                                        (ieval q16 (ieval q20 (ieval q24 (ieval q68 q107)))))) (q25 (ieval q68 q107)) :); let q110 := (fun i => ISub (HFinset.pred (q13 (ieval q16 (ieval q20 (ieval q24
                                                                        (ieval q68 i))))).points) :); have q111 := (@Transfer.Prog.plot_push _ _ q51 q110 _ (fun i => isnd (q25 (ieval q68 i))) q97
                                                                        (@Transfer.Prog.plot_read _ _ _ _ _ _ q109 q100) :); have q112 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => y (q25 (ieval q68 i))) q103
                                                                        (@Transfer.Prog.plot_read _ _ _ _ _ _ q106 q111) :); have q113 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => total (q25 (ieval q68 i))) q71
                                                                        (@Transfer.Prog.plot_read _ _ _ _ _ _ q74 q112) :); have q116 := (fun (q114 : NSA.Obj.El q67.obj) => @instAddHy._proof_1 ℝ Real.instAdd (x (q69 q114)) (y
                                                                        (q69 q114)) :); have q119 := (fun (q117 : NSA.Obj.El q67.obj) => @ival._proof_1 q42 (HFinset.pred (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24
                                                                        (ieval q68 q117)))))).points) (ifst (q69 q117)) :); have q122 := (fun (q120 : NSA.Obj.El q67.obj) => @ifst._proof_1 (Grain.index (q8 (ieval q12 (ieval q16 (ieval q20
                                                                        (ieval q24 (ieval q68 q120))))))) (Grain.index (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q68 q120)))))) (q69 q120) :);
                                                                        have q123 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q122 (@Transfer.Prog.plot_push q67 _ _ _ _ q69 q99 q70) :); have q124 := (@Transfer.Prog.plot_push _ _ q51 q101 _
                                                                        (fun i => ifst (q69 i)) q88 q123 :); have q125 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => x (q69 i)) q71
                                                                        (@Transfer.Prog.plot_read _ _ _ _ _ _ q119 q124) :); have q128 := (fun (q126 : NSA.Obj.El q67.obj) => @ival._proof_1 q42 (HFinset.pred (q13 (ieval q16 (ieval q20
                                                                        (ieval q24 (ieval q68 q126))))).points) (isnd (q69 q126)) :); have q131 := (fun (q129 : NSA.Obj.El q67.obj) => @isnd._proof_1 (Grain.index (q8 (ieval q12 (ieval q16
                                                                        (ieval q20 (ieval q24 (ieval q68 q129))))))) (Grain.index (q13 (ieval q16 (ieval q20 (ieval q24 (ieval q68 q129)))))) (q69 q129) :);
                                                                        have q132 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q131 (@Transfer.Prog.plot_push q67 _ _ _ _ q69 q99 q70) :); have q133 := (@Transfer.Prog.plot_push _ _ q51 q110 _
                                                                        (fun i => isnd (q69 i)) q97 q132 :); have q134 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => y (q69 i)) q125
                                                                        (@Transfer.Prog.plot_read _ _ _ _ _ _ q128 q133) :); have q135 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => total (q69 i)) q113
                                                                        (@Transfer.Prog.plot_read _ _ _ _ _ _ q116 q134) :); have q136 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q135 :); have q137 := (@legal_auto _ _ _
                                                                        (NSA.instAllLegalEl (GermKit.U.standard Type)) q42 q67 :); have q138 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_internal_eq q67) q137) (fun i => total (q25
                                                                        (ieval q68 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q74 q112) :); have q139 := (@Plot.app _ _ _ _ _ _ _ _ q138 (fun i => total (q69 i))
                                                                        (@Transfer.Prog.plot_read _ _ _ _ _ _ q116 q134) :); have q140 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => x (q69 i)) q103
                                                                        (@Transfer.Prog.plot_read _ _ _ _ _ _ q119 q124) :); have q141 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q140 :); have q142 := (Plot.app (Plot.app
                                                                        (legal_or q67) q136) (Plot.app (Plot.app (legal_and q67) q139) q141) :); (Plot.app (legal_truthData q67) q142 :) :); have q144 := (@plot_fun q23 (fun i => NSA.Obj.El
                                                                        (grid (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))) (q13 (ieval q16 (ieval q20 (ieval q24 i)))))) (fun i x => Hy Prop) q10 q10 (fun i =>
                                                                        instLawElInternalSpaceDyn (grid (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))) (q13 (ieval q16 (ieval q20 (ieval q24 i)))))) (fun i x =>
                                                                        instLawElInternalSpaceDyn (fixed Prop)) (fun i q => truthData (total (q25 i) < total q ∨ total (q25 i) = total q ∧ x (q25 i) < x q)) q143 :);
                                                                        have q145 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → Prop) _ _ (fun i => before (q25 i)) (Transfer.Prog.plot_push _ (fun ρ => ρ.2) q60 q26)
                                                                        (@plot_opack _ _ _ q65 _ q59 q66 q144) :); (@Plot.app _ _ _ _ _ _ _ _ q36 (fun i => plus (q25 i) (before (q25 i)))
                                                                        (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q145) :) :); (@plot_fun q19 (fun i => NSA.Obj.El (grid (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q13 (ieval q16
                                                                        (ieval q20 i))))) (fun i x => Obj.Sub (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 i)))))) q10 C.zoneSpace (fun i => instLawElInternalSpaceDyn (grid (q8 (ieval q12
                                                                        (ieval q16 (ieval q20 i)))) (q13 (ieval q16 (ieval q20 i))))) (fun i x => Sub.instLawZoneSpace) (fun i p => span (q17 (ieval q20 i)) (q21 i) (plus p
                                                                        (before p))) q147 :) :); (@plot_fun q15 (fun i => Flag (q4 (ieval q7 (ieval q12 (ieval q16 i))))) (fun i x => NSA.Obj.El (grid (q8 (ieval q12 (ieval q16 i))) (q13
                                                                        (ieval q16 i))) → Obj.Sub (q4 (ieval q7 (ieval q12 (ieval q16 i))))) (space C) (Space.hom q10 C.zoneSpace) (fun i => instLawSpace) (fun i x => instLawForallHom)
                                                                        (fun i Y p => span (q17 i) Y (plus p (before p))) q149 :) :); (@plot_fun q11 (fun i => Flag (q4 (ieval q7 (ieval q12 i)))) (fun i x => Flag (q4 (ieval q7
                                                                        (ieval q12 i))) → NSA.Obj.El (grid (q8 (ieval q12 i)) (q13 i)) → Obj.Sub (q4 (ieval q7 (ieval q12 i)))) (space C) q152 (fun i => instLawSpace) (fun i x =>
                                                                        instLawForallHom) (fun i X Y p => span X Y (plus p (before p))) q151 :) :); (@plot_fun q6 (fun i => Grain G) (fun i x => Flag (q4 (ieval q7 i)) → Flag (q4
                                                                        (ieval q7 i)) → NSA.Obj.El (grid (q8 i) x) → Obj.Sub (q4 (ieval q7 i))) q10 q155 (fun i => Grain.instLawInternalSpaceDyn) (fun i x => instLawForallHom)
                                                                        (fun i {r} X Y p => span X Y (plus p (before p))) q154 :) :); (@plot_fun q2 (fun i => Grain G) (fun i x => {r : Grain G} → Flag (q4 i) → Flag (q4 i) → NSA.Obj.El
                                                                        (grid x r) → Obj.Sub (q4 i)) q10 q158 (fun i => Grain.instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i {s r} X Y p => span X Y (plus p
                                                                        (before p))) q157 :) :); (@plot_fun q1 (fun i => HX.Obj C) (fun i x => {s r : Grain G} → Flag x → Flag x → NSA.Obj.El (grid s r) → Obj.Sub x)
                                                                                                    (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (Space.hom q10 q158) (fun i =>
                                                                                                    instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} {s r} X Y p => span X Y (plus p (before p))) q160 :))

theorem span_le {u : IPred (grid s r)} {a} :
    span X Y u ≤ a ↔ ∀ i, i ∈ u → lo X Y i ≤ a := by
  rw [span,Sub.join_le_iff (hU := by exact fun I => plot_fun (α := fun i => NSA.Obj.El (grid s r)) (β := fun i x => Obj.Sub V) fun J r_1 x a => @plot_ite _ (fun i => Obj.Sub V) _ _ (fun i => x i ∈ u) (fun i => Classical.propDecidable
                                       (x i ∈ u)) _ _ (Plot.app (α := fun i => Hy Prop) (β := fun i x => Prop) (f := fun x => Truth) (legal_truth J) (Plot.app (α := fun i => NSA.Obj.El (grid s r)) (β := fun i x => NSA.Obj.El (fixed Prop))
                                       (legal_ieval_const u J) a)) (Plot.app (α := fun i => NSA.Obj.El (grid s r)) (β := fun i x => Obj.Sub V) (Plot.app (α := fun i => Flag V) (β := fun i x => NSA.Obj.El (grid s r) → Obj.Sub V) (Plot.app
                                       (α := fun i => Flag V) (β := fun i x => Flag V → NSA.Obj.El (grid s r) → Obj.Sub V) (Plot.app (α := fun i => Grain G) (β := fun i x => Flag V → Flag V → NSA.Obj.El (grid s x) → Obj.Sub V) (Plot.app
                                       (α := fun i => Grain G) (β := fun i x => {r : Grain G} → Flag V → Flag V → NSA.Obj.El (grid x r) → Obj.Sub V) (Plot.app (α := fun i => HX.Obj C) (β := fun i x =>
                                       {s r : Grain G} → Flag x → Flag x → NSA.Obj.El (grid s r) → Obj.Sub x) (legal_lo J) (legal_auto V J)) (legal_auto s J)) (legal_auto r J)) (legal_auto X J)) (legal_auto Y J)) a) (legal_auto ⊥ J))]
  refine forall_congr' fun i => ?_
  split <;> simp_all

theorem span_full (hx : X.On s) (hy : Y.On r) :
    span X Y (fullP : IPred (grid s r)) = ⊤ := by
  simp only [span,mem_fullP,↓reduceIte,join_lo hx hy]

@[simp] theorem span_empty : span X Y (emptyP : IPred (grid s r)) = ⊥ := by
  rw [eq_bot_iff,span_le]; simp

theorem step (X Y : V.Flag) (p : grid s r) :
    pre X Y p ⊔ lo X Y p = post X Y p := by
  apply eq_of_forall_ge_iff
  intro a
  simp only [pre, post, sup_le_iff, span_le, mem_plus]
  exact ⟨fun ⟨h,k⟩ i => Or.rec (fun e => e ▸ k) (h i),
    fun h => ⟨fun i e => h i (.inr e), h p (.inl rfl)⟩⟩

theorem post_le_add : post X Y p ≤ (X+Y).cut (x p + y p) := by
  refine span_le.mpr fun i h => le_cut_add ?_
  rcases mem_plus.mp h with rfl | h
  · exact le_rfl
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := x p + y p
     let q3 := x i + y i
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Op.sub q5 q2 q3
     have q7 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5 q3 q2) }) 0 q6 9 rfl rfl
     have q8 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5 q3 q2) }) 1 q3 9 rfl rfl
     have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5 q3 q2) }) 2 q2 9 rfl rfl
     have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q5 q2 q3)
     have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 9 rfl rfl) q2 _ q9 q3 _ q8 (@Tropic.Op.subRow q5 q3 q2))
     have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q11
     have q21 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5 q3 q2) }) 3 (Tropic.Op.sub q5 q3 q2) 9 rfl rfl
     have q27 := fun (q1 : ¬q2 ≤ q3) => have q18 := (fun (q14 : ¬q2 < q3) => have q15 := (And.left (@Tropic.Op.orElim _ _ (@Iff.mp _ _ (@before_iff G s r i p) h) q14) :); have q16 := (@Iff.mp _ (Tropic.Good q5 false false q6)
       (Tropic.Op.eqSub q5 q2 q3) q15 :); have q17 := (@Iff.mpr _ (Tropic.Good q5 true true q6) (Tropic.Op.leSub q5 q2 q3) (Tropic.Step.of_zero _ _ true q16) :); (q1 q17 :) :); have q20 := (fun (q13 : ¬Tropic.Good q5 true false
       (Tropic.Op.sub q5 q3 q2)) => Iff.mp (Tropic.Op.ltNot q5 q2 q3) (Classical.byContradiction q18) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q3 q2) (@Tropic.Step.sign_cover q5 _ q13)) :); have q22 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q21
       (Classical.byContradiction q20) :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q12) (Tropic.Pack.spot (Nat.pow 9 3)) q22 :); have q25 := (fun (q24 : Tropic.Good q5 true true q6) => q1 (@Iff.mpr _ _
       (Tropic.Op.leSub q5 q2 q3) q24) :); (Tropic.Lin.finish q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5 q3 q2) }) true q6 true
                                              (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                              (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot
                                              (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 3))) q23 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q25 :)
     exact Classical.byContradiction q27)

theorem pre_le_high : pre X Y p ≤ high X Y p := by
  refine span_le.mpr fun i h => ?_
  have k : x p < x i ∨ y p < y i := by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                        let q4 := Tropic.Op.sub q3 (x i) (x p)
                                        let q5 := Tropic.Op.sub q3 (y i) (y p)
                                        let q6 := x i + y i
                                        let q7 := Tropic.Op.sub q3 q6 (x p + y p)
                                        let q8 : (Tropic.Basis q3) := { base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => x p) (Tropic.fork q3 2 (fun h => x i) fun h => q5)) (Tropic.fork q3 5
                                          (Tropic.fork q3 4 (fun h => y p) fun h => y i) (Tropic.fork q3 6 (fun h => x p + y p) (Tropic.fork q3 7 (fun h => q6) fun h => q7))) }
                                        have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 2 (x i) 19 rfl rfl) _ _ (Tropic.spot_intro q3 q8 5 (y i) 19 rfl rfl) _ _ (Tropic.spot_intro q3 q8 7 q6 19 rfl rfl) (@Eq.refl (NSA.Obj.El
                                          (fixed ℝ)) q6)
                                        have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 8 q7 19 rfl rfl) _ _ (Tropic.spot_intro q3 q8 6 (x p + y p) 19 rfl rfl) _ _ (Tropic.spot_intro q3 q8 7 q6 19 rfl rfl)
                                          (Tropic.Op.subRow q3 q6 (x p + y p))
                                        have q11 := Tropic.Lin.rzPlus _ _ _ q9 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                        have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 19 rfl rfl) _ _
                                          (@Tropic.spot_intro _ _ 6 _ 19 rfl rfl) rfl)) _ q11
                                        have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 0 q4 19 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 (x p) 19 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 (x i) 19 rfl rfl) (Tropic.Op.subRow q3
                                          (x i) (x p))
                                        have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 3 q5 19 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 (y p) 19 rfl rfl) _ _ (Tropic.spot_intro q3 q8 5 (y i) 19 rfl rfl) (Tropic.Op.subRow q3
                                          (y i) (y p))
                                        have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14) _ q12
                                        have q35 := fun (q1 : ¬(x p < x i ∨ y p < y i)) => have q18 := (fun (q16 : ¬Tropic.Op.le q3 (x i) (x p)) => have q17 := (@Or.inl _ (y p < y i) (Iff.mpr (Tropic.Op.ltNot q3 (x p) (x i)) q16) :);
                                          (q1 q17 :) :); have q19 := (@Iff.mp _ (Tropic.Good q3 true true q4) (Tropic.Op.leSub q3 (x i) (x p)) (Classical.byContradiction q18) :); have q20 := (Tropic.Lin.ofGood q3 q8 true q7 true q4
                                          (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q3 q8 0 q4 19 rfl rfl) q19 :); have q23 := (fun (q21 : ¬Tropic.Op.le q3 (y i) (y p)) => have q22 := (@Or.inr (x p < x i) _ (Iff.mpr
                                          (Tropic.Op.ltNot q3 (y p) (y i)) q21) :); (q1 q22 :) :); have q24 := (@Iff.mp _ (Tropic.Good q3 true true q5) (Tropic.Op.leSub q3 (y i) (y p)) (Classical.byContradiction q23) :);
                                          have q25 := (Tropic.Lin.ofGood q3 q8 true q7 true q5 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q3 q8 3 q5 19 rfl rfl) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 19 0))) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q15) _ q26 :);
                                          have q31 := (fun (q29 : ¬x p + y p < q6) => have q30 := (And.right (@Tropic.Op.orElim _ _ (@Iff.mp _ _ (@before_iff G s r i p) h) q29) :); (q1 (@Or.inl _ (y p < y i) q30) :) :); have q33 := (fun
                                          (q28 : Tropic.Good q3 true true q7) => Iff.mp (Tropic.Op.ltNot q3 (x p + y p) q6) (Classical.byContradiction q31) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q6 _) q28) :);
                                          (Tropic.Lin.finish q3 q8 true q7 true (Tropic.Pack.spot (Nat.pow 19 8)) (@Tropic.spot_intro _ _ 8 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
                                             (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot
                                             (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 19 3))))) q27 0 (@Tropic.checked q3 q8 _ 19 rfl rfl) q33 :)
                                        exact Classical.byContradiction q35)
  rcases k with k | k
  · exact inf_le_left.trans ((le_after k).trans le_sup_left)
  · exact inf_le_right.trans ((le_after k).trans le_sup_right)

theorem lt_le_pre (hx : X.On s) (hy : Y.On r) {a b} (h : x p + y p < a+b) :
    X.cut a ⊓ Y.cut b ≤ pre X Y p := by
  rcases le_or_gt a s.hi with e | e
  · rcases le_or_gt b r.hi with d | d
    · rw [← hx.ceil e,← hy.ceil d]
      obtain ⟨i,m,n⟩ := exists_xy (Grain.ceil_mem e) (Grain.ceil_mem d)
      rw [← m,← n]
      refine span_le.mp le_rfl i (before_iff.mpr (.inl ?_))
      rw [m,n]
      exact h.trans_le (add_le_add (Grain.le_ceil e) (Grain.le_ceil d))
    · simp [hy.high d]
  · simp [hx.high e]

theorem corner {a b u v : V.Sub} (l : u ≤ a) (k : v ≤ b) :
    (a ⊓ b) ⊓ (u ⊔ v) = (u ⊓ b) ⊔ (a ⊓ v) := by
  rw [inf_assoc, inf_comm b, sup_comm u v,
    sup_inf_assoc_of_le _ k, ← inf_sup_assoc_of_le _ (inf_le_left.trans l), sup_comm]

theorem meet (hx : X.On s) (hy : Y.On r) :
    post X Y p ⊓ high X Y p = pre X Y p := by
  rw [← step,sup_inf_assoc_of_le _ pre_le_high,sup_eq_left,lo,high,
    corner after_le_cut after_le_cut]
  obtain ⟨a,ha,e⟩ := X.after_is_cut (x p)
  obtain ⟨b,hb,d⟩ := Y.after_is_cut (y p)
  rw [e,d]
  exact sup_le (lt_le_pre hx hy (add_lt_add_of_lt_of_le ha le_rfl))
    (lt_le_pre hx hy (add_lt_add_of_le_of_lt le_rfl hb))

theorem telescope (hx : X.On s) (hy : Y.On r) (h : V.Sub → G.R) (l : Legal h) :
    Scale.sum (fun p : grid s r => h (post X Y p) - h (pre X Y p)) = h ⊤ - h ⊥ := by
  rw [← span_full hx hy,← span_empty (s := s) (r := r) (X := X) (Y := Y)]
  refine sum_chain (lp := by (set_option backward.isDefEq.respectTransparency false in
                              let q5 := grid s r
                              have q8 := @Scale.Small.testable _ _ (@Grain.instSmallIndex G s)
                              have q9 := @Scale.Small.testable _ _ (@Grain.instSmallIndex G r)
                              let q22 := fixed ℝ
                              let q23 := HFinset.pred s.points
                              let q26 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop
                              let q27 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q22
                              have q32 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                              let q39 := HFinset.pred r.points
                              exact fun (q1 : Probe) => have q78 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) => have q10 := (fun (q7 : NSA.Obj.El q2.obj) =>
                                @testable_prod _ _ q8 q9 :); have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q5 q2 :); have q12 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type))
                                (fixed Prop) q2 :); have q76 := (fun (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q2.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El q5) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                (fixed (Option Unit))) Transfer.Prog.empty q13 :); have q20 := (fun (q18 : NSA.Obj.El q13.obj) => @instAddHy._proof_1 ℝ Real.instAdd (x (q4 (ieval q14 q18))) (y (q4 (ieval q14 q18))) :); have q25 := (fun
                                (q21 : NSA.Obj.El q13.obj) => @ival._proof_1 q22 q23 (ifst (q4 (ieval q14 q21))) :); have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option (Sigma q26)))) (Transfer.Prog.push
                                ((_ : PUnit.{1}) × Type) q26 (IPred q22) q27 q23) q13 :); have q31 := (fun (q29 : NSA.Obj.El q13.obj) => @ifst._proof_1 (Grain.index s) (Grain.index r) (q4 (ieval q14 q29)) :);
                                have q33 := (@legal_auto _ _ _ q32 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                (GermKit.U.standard Type) Transfer.Prog.empty (Grain.index s)) (Grain.index r)) q13 :); have q34 := (Plot.app (@legal_ieval_const q13.obj q2.obj q14 q13) (plot_id q13) :);
                                have q35 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q33 (Plot.app (Plot.asLegal q6 q13) q34) :); have q36 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub q23) _ (fun i => ifst
                                (q4 (ieval q14 i))) q28 (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q35) :); have q37 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => x (q4 (ieval q14 i))) q17
                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 q36) :); have q41 := (fun (q38 : NSA.Obj.El q13.obj) => @ival._proof_1 q22 q39 (isnd (q4 (ieval q14 q38))) :); have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                (fixed (Option (Sigma q26)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q26 (IPred q22) q27 q39) q13 :); have q45 := (fun (q43 : NSA.Obj.El q13.obj) => @isnd._proof_1 (Grain.index s) (Grain.index r) (q4
                                (ieval q14 q43)) :); have q46 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub q39) _ (fun i => isnd (q4 (ieval q14 i))) q42 (@Transfer.Prog.plot_read _ _ _ _ _ _ q45 q35) :);
                                have q47 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => y (q4 (ieval q14 i))) q37 (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q46) :); have q48 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _
                                (fun i => total (q4 (ieval q14 i))) q17 (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q47) :); have q51 := (fun (q49 : NSA.Obj.El q13.obj) => @instAddHy._proof_1 ℝ Real.instAdd (x (q15 q49)) (y (q15 q49)) :);
                                have q53 := (fun (q52 : NSA.Obj.El q13.obj) => @ival._proof_1 q22 q23 (ifst (q15 q52)) :); have q56 := (fun (q54 : NSA.Obj.El q13.obj) => @ifst._proof_1 (Grain.index s) (Grain.index r) (q15 q54) :);
                                have q57 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 (@Transfer.Prog.plot_push q13 _ _ _ _ q15 q33 q16) :); have q58 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub q23) _ (fun i =>
                                ifst (q15 i)) q28 q57 :); have q59 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => x (q15 i)) q17 (@Transfer.Prog.plot_read _ _ _ _ _ _ q53 q58) :); have q61 := (fun (q60 : NSA.Obj.El q13.obj) =>
                                @ival._proof_1 q22 q39 (isnd (q15 q60)) :); have q64 := (fun (q62 : NSA.Obj.El q13.obj) => @isnd._proof_1 (Grain.index s) (Grain.index r) (q15 q62) :); have q65 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q64
                                (@Transfer.Prog.plot_push q13 _ _ _ _ q15 q33 q16) :); have q66 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub q39) _ (fun i => isnd (q15 i)) q42 q65 :);
                                have q67 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => y (q15 i)) q59 (@Transfer.Prog.plot_read _ _ _ _ _ _ q61 q66) :); have q68 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i =>
                                total (q15 i)) q48 (@Transfer.Prog.plot_read _ _ _ _ _ _ q51 q67) :); have q69 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q68 :); have q70 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                (GermKit.U.standard Type)) q22 q13 :); have q71 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_internal_eq q13) q70) (fun i => total (q4 (ieval q14 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q47) :);
                                have q72 := (@Plot.app _ _ _ _ _ _ _ _ q71 (fun i => total (q15 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q51 q67) :); have q73 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => x (q15 i)) q37
                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q53 q58) :); have q74 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q73 :); have q75 := (Plot.app (Plot.app (legal_or q13) q69) (Plot.app (Plot.app
                                (legal_and q13) q72) q74) :); (Plot.app (legal_truthData q13) q75 :) :); have q77 := (@plot_fun q2 (fun i => NSA.Obj.El q5) (fun i x => Hy Prop) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                instLawElInternalSpaceDyn q5) (fun i x => instLawElInternalSpaceDyn (fixed Prop)) (fun i q => truthData (total (q4 i) < total q ∨ total (q4 i) = total q ∧ x (q4 i) < x q)) q76 :);
                                (@plot_opack _ _ _ q10 _ q11 q12 q77 :) :); (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => NSA.Obj.El (Arr q5 (fixed Prop))) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q5)
                                                                               (fun i x => instLawElInternalSpaceDyn (Arr q5 (fixed Prop))) (fun i p => opack fun q => truthData
                                                                               (total p < total q ∨ total p = total q ∧ x p < x q)) q78 :))) (lf := by exact fun I => plot_fun fun J r_1 x a => Plot.app (l J) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_span J) (legal_auto V J)) (legal_auto s J)) (legal_auto r J)) (legal_auto X J)) (legal_auto Y J)) a)) before ?_ ?_ ?_ (fun u => h (span X Y u))
  · simp [before_iff]
  · intro i j k; simp only [before_iff]; intro a b; (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := x k + y k
                                                     let q3 := x i + y i
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Tropic.Op.sub q5 (x i) (x j)
                                                     let q7 := Tropic.Op.sub q5 (x j) (x k)
                                                     let q8 := Tropic.Op.sub q5 q3 q2
                                                     let q9 := Tropic.Op.sub q5 q2 q3
                                                     let q10 := x j + y j
                                                     let q11 := Tropic.Op.sub q5 q3 q10
                                                     let q12 := Tropic.Op.sub q5 q10 q2
                                                     let q13 := Tropic.Op.sub q5 q2 q10
                                                     let q14 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (x i) (x k)) (Tropic.fork q5 1 (fun h => x k) fun h =>
                                                                                        x i)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h => x j) (Tropic.fork q5 5 (fun h => q7) fun h => q8))) (Tropic.fork q5 10
                                                       (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h => q2) fun h => q3) (Tropic.fork q5 9 (fun h => q9) fun h => q11)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q10) fun h => q12)
                                                       (Tropic.fork q5 13 (fun h => Tropic.Op.sub q5 q10 q3) fun h => q13))) }
                                                     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 (x j) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 (x i) 13 rfl rfl)
                                                       (Tropic.Op.subRow q5 (x i) (x j))
                                                     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 5 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 (x k) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 (x j) 13 rfl rfl)
                                                       (Tropic.Op.subRow q5 (x j) (x k))
                                                     have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                     have q18 := Tropic.spot_intro q5 q14 0 (Tropic.Op.sub q5 (x i) (x k)) 13 rfl rfl
                                                     have q19 := Tropic.Lin.radd _ _ _ _ q18 _ _ (Tropic.spot_intro q5 q14 1 (x k) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 (x i) 13 rfl rfl) (Tropic.Op.subRow q5 (x i) (x k))
                                                     have q20 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q17)
                                                     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q8 _ (@Tropic.spot_intro q5 q14 6 q8 13 rfl rfl) q2 _
                                                       (@Tropic.spot_intro q5 q14 7 q2 13 rfl rfl) q3 _ (@Tropic.spot_intro q5 q14 8 q3 13 rfl rfl) (@Tropic.Op.subRow q5 q3 q2))) _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q9 _
                                                       (Tropic.spot_intro q5 q14 9 q9 13 rfl rfl) q3 _ (@Tropic.spot_intro q5 q14 8 q3 13 rfl rfl) q2 _ (@Tropic.spot_intro q5 q14 7 q2 13 rfl rfl) (@Tropic.Op.subRow q5 q2 q3)))
                                                     have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 6 q8 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 7 q2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 8 q3 13 rfl rfl)
                                                       (Tropic.Op.subRow q5 q3 q2)
                                                     have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 14 q13 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 11 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 7 q2 13 rfl rfl)
                                                       (Tropic.Op.subRow q5 q2 q10)
                                                     have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q11 _ (@Tropic.spot_intro q5 q14 10 q11 13 rfl rfl) q10 _
                                                       (@Tropic.spot_intro q5 q14 11 q10 13 rfl rfl) q3 _ (Tropic.spot_intro q5 q14 8 q3 13 rfl rfl) (@Tropic.Op.subRow q5 q3 q10))) _ q26
                                                     have q28 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q27)
                                                     have q30 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 q11 _ (Tropic.spot_intro q5 q14 10 q11 13 rfl rfl) q10 _
                                                       (Tropic.spot_intro q5 q14 11 q10 13 rfl rfl) q3 _ (Tropic.spot_intro q5 q14 8 q3 13 rfl rfl) (@Tropic.Op.subRow q5 q3 q10)) _ (@Tropic.Lin.radd q5 q14 _ _
                                                       (@Tropic.spot_intro q5 q14 13 _ 13 rfl rfl) q3 _ (Tropic.spot_intro q5 q14 8 q3 13 rfl rfl) q10 _ (Tropic.spot_intro q5 q14 11 q10 13 rfl rfl) (@Tropic.Op.subRow q5 q10 q3)))
                                                     have q38 := fun (q29 : ¬Tropic.Good q5 true false q11) => have q33 := (fun (q31 : q10 < q3) => Iff.mp (Tropic.Op.ltNot q5 q10 q3) q31 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q3 q10)
                                                       (@Tropic.Step.sign_cover q5 q11 q29)) :); have q34 := (@Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q10 q3)) (Tropic.Op.eqSub q5 q10 q3) (And.left
                                                       (Tropic.Op.orElim _ _ a q33)) :); have q35 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q5 q14 13 _ 13 rfl rfl) (Tropic.Step.of_zero _ _ true q34) :);
                                                       have q36 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13))) q35 :);
                                                       (Tropic.Lin.finish q5 q14 true q11 false (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.spot_intro q5 q14 10 q11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 13 13)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 13 13)))) q36 0 (@Tropic.checked q5 q14 _ 13 rfl rfl) q29 :)
                                                     have q39 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q14 10 q11 13 rfl rfl) (Classical.byContradiction q38)
                                                     have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q11 _ (Tropic.spot_intro q5 q14 10 q11 13 rfl rfl) q10 _
                                                       (Tropic.spot_intro q5 q14 11 q10 13 rfl rfl) q3 _ (Tropic.spot_intro q5 q14 8 q3 13 rfl rfl) (@Tropic.Op.subRow q5 q3 q10))) _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q12 _
                                                       (@Tropic.spot_intro q5 q14 12 q12 13 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 7 q2 13 rfl rfl) q10 _ (Tropic.spot_intro q5 q14 11 q10 13 rfl rfl) (@Tropic.Op.subRow q5 q10 q2)))
                                                     have q43 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q42)
                                                     have q46 := fun (q44 : Tropic.Promo q5 false q8 q11) => Tropic.Step.promo_sign _ _ _ _ q44 (Classical.byContradiction q38)
                                                     have q47 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 10 q11 13 rfl rfl) q46
                                                     have q59 := fun (q24 : ¬Tropic.Good q5 true false q8) => have q51 := (fun (q41 : ¬Tropic.Promo q5 false q8 q12) => have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                       (Tropic.spot_intro q5 q14 12 q12 13 rfl rfl) q41 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 10)) q47 (Tropic.Pack.spot (Nat.pow 13 12)) q48 :);
                                                       (Tropic.Lin.finish q5 q14 true q8 false (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q5 q14 6 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Pack.swap
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 12)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))))))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 12)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q49) 0 (@Tropic.checked q5 q14 _ 13 rfl rfl) q24 :) :);
                                                       have q52 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q51) :); have q53 := (@Iff.mpr _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q10 q2)
                                                       (Tropic.Step.sign_cover _ _ q52) :); have q54 := (fun (q40 : q2 < q10) => Iff.mp (Tropic.Op.ltNot q5 q2 q10) q40 q53 :); have q55 := (@Iff.mp _ (Tropic.Good q5 false false q13)
                                                       (Tropic.Op.eqSub q5 q2 q10) (And.left (Tropic.Op.orElim _ _ b q54)) :); have q56 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q14 14 q13 13 rfl rfl)
                                                       (Tropic.Step.of_zero _ _ true q55) :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 10)) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 14))) q56 :);
                                                       (Tropic.Lin.finish q5 q14 true q8 false (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q5 q14 6 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 14)) (Tropic.Pack.spot (Nat.pow 13 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 13 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 14))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q57) 0 (@Tropic.checked q5 q14 _ 13 rfl rfl) q24 :)
                                                     have q93 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 q12 _ (Tropic.spot_intro q5 q14 12 q12 13 rfl rfl) q2 _
                                                       (Tropic.spot_intro q5 q14 7 q2 13 rfl rfl) q10 _ (Tropic.spot_intro q5 q14 11 q10 13 rfl rfl) (@Tropic.Op.subRow q5 q10 q2)) _ q26)
                                                     have q101 := fun (q92 : ¬Tropic.Good q5 true false q12) => have q96 := (fun (q94 : q2 < q10) => Iff.mp (Tropic.Op.ltNot q5 q2 q10) q94 (@Iff.mpr _ _ (Tropic.Op.leSub q5 q10 q2)
                                                       (@Tropic.Step.sign_cover q5 q12 q92)) :); have q97 := (@Iff.mp _ (Tropic.Good q5 false false q13) (Tropic.Op.eqSub q5 q2 q10) (And.left (Tropic.Op.orElim _ _ b q96)) :);
                                                       have q98 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q14 14 q13 13 rfl rfl) (Tropic.Step.of_zero _ _ true q97) :); have q99 := (Tropic.Lin.plus _ _ _ _ _ q93
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 14))) q98 :); (Tropic.Lin.finish q5 q14 true q12 false (Tropic.Pack.spot (Nat.pow 13 12)) (Tropic.spot_intro q5 q14 12 q12 13 rfl rfl)
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 12))
                                                                                                                        (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11)))) (Tropic.Pack.plus
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 14)) (Tropic.Pack.spot (Nat.pow 13 11))) (Tropic.Pack.swap
                                                                                                                        (Tropic.Pack.spot (Nat.pow 13 7))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 14)))) q99 0
                                                                                                                        (@Tropic.checked q5 q14 _ 13 rfl rfl) q92 :)
                                                     have q103 := fun (q91 : Tropic.Promo q5 false q11 q12) => Tropic.Step.promo_sign _ _ _ _ q91 (Classical.byContradiction q101)
                                                     have q104 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 12 q12 13 rfl rfl) q103
                                                     have q114 := fun (q1 : ¬(q2 < q3 ∨ q2 = q3 ∧ x k < x i)) => have q62 := (fun (q60 : ¬Tropic.Op.le q5 q3 q2) => q1 (@Or.inl _ _ (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 q2 q3) q60)) :);
                                                       have q63 := (@Iff.mp _ (Tropic.Good q5 true true q8) (Tropic.Op.leSub q5 q3 q2) (Classical.byContradiction q62) :); have q64 := (Tropic.Step.sign_zero _ _
                                                       (Classical.byContradiction q59) q63 :); have q65 := (Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q5 q14 6 q8 13 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ _
                                                       (Tropic.Lin.ofZero _ _ false q9 _ q23) (Tropic.Pack.spot (Nat.pow 13 6)) q65 :); have q68 := (fun (q22 : ¬Tropic.Good q5 false false q9) => Tropic.Lin.finish q5 q14 false q9 true
                                                       (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.spot_intro q5 q14 9 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))))) (Tropic.Pack.spot (Nat.pow 13 6))) q66 0
                                                       (@Tropic.checked q5 q14 _ 13 rfl rfl) q22 :); have q69 := (@Iff.mpr _ (Tropic.Good q5 false false q9) (Tropic.Op.eqSub q5 q2 q3) (Classical.byContradiction q68) :); have q71 := (fun
                                                       (q21 : ¬Tropic.Op.le q5 (x i) (x k)) => have q70 := (And.intro q69 (Iff.mpr (Tropic.Op.ltNot q5 (x k) (x i)) q21) :); (q1 (@Or.inr (q2 < q3) _ q70) :) :); have q72 := (@Iff.mp _
                                                       (Tropic.Good q5 true true (Tropic.Op.sub q5 (x i) (x k))) (Tropic.Op.leSub q5 (x i) (x k)) (Classical.byContradiction q71) :); have q78 := (fun (q76 : ¬Tropic.Good q5 true true q12) =>
                                                       Tropic.Lin.finish q5 q14 true q12 true (Tropic.Pack.spot (Nat.pow 13 12)) (Tropic.spot_intro q5 q14 12 q12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Pack.swap
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 12)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))))))) (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 10)))) (@Tropic.Lin.plus q5 q14 _ q12 _ (@Tropic.Lin.ofZero q5 q14 _ q12 _
                                                       (Tropic.Lin.rzPlus _ _ _ q25 _ q42)) _ (@Tropic.Lin.plus q5 q14 _ q12 _ (@Tropic.Lin.ofGood q5 q14 _ q12 _ q8 _ (Tropic.spot_intro q5 q14 6 q8 13 rfl rfl) q63) _
                                                       (@Tropic.Lin.ofGood q5 q14 _ q12 _ q11 _ (Tropic.spot_intro q5 q14 10 q11 13 rfl rfl) (Classical.byContradiction q38)))) 0 (@Tropic.checked q5 q14 _ 13 rfl rfl) q76 :);
                                                       have q79 := (@Iff.mpr _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q10 q2) (Classical.byContradiction q78) :); have q80 := (fun (q75 : q2 < q10) => Iff.mp
                                                       (Tropic.Op.ltNot q5 q2 q10) q75 q79 :); have q82 := (fun (q74 : ¬Tropic.Good q5 true false q7) => Iff.mp (Tropic.Op.ltNot q5 (x k) (x j)) (And.right (Tropic.Op.orElim _ _ b q80))
                                                       (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ _) (@Tropic.Step.sign_cover q5 q7 q74)) :); have q84 := (fun (q73 : Tropic.Promo q5 false q6 q7) => Tropic.Step.promo_sign _ _ _ _ q73
                                                       (Classical.byContradiction q82) :); have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 5 q7 13 rfl rfl) q84 :); have q86 := (Tropic.Lin.plus _ _ _ _
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q18 q72) (Tropic.Pack.spot (Nat.pow 13 5)) q85 :); have q90 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
                                                       (Tropic.spot_intro q5 q14 6 q8 13 rfl rfl) q63 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q90 (Tropic.Pack.spot
                                                       (Nat.pow 13 12)) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ q11 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q42)) _ q105 :); have q108 := (fun
                                                       (q89 : ¬Tropic.Good q5 true true q11) => Tropic.Lin.finish q5 q14 true q11 true (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.spot_intro q5 q14 10 q11 13 rfl rfl) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 13 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 12)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 13 11))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 12)))) q106 0 (@Tropic.checked q5 q14 _ 13 rfl rfl) q89 :);
                                                       have q109 := (@Iff.mpr _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 q3 q10) (Classical.byContradiction q108) :); have q110 := (fun (q88 : q10 < q3) => Iff.mp
                                                       (Tropic.Op.ltNot q5 q10 q3) q88 q109 :); have q112 := (fun (q87 : Tropic.Good q5 true true q6) => Iff.mp (Tropic.Op.ltNot q5 (x j) (x i)) (And.right (Tropic.Op.orElim _ _ a q110))
                                                       (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ _) q87) :); (Tropic.Lin.finish q5 q14 true q6 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))
                                                                                                           (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q86) 0 (@Tropic.checked q5 q14 _ 13 rfl rfl) q112 :)
                                                     exact Classical.byContradiction q114)
  · intro i j; simp only [before_iff]; intro a b; exact ext (by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                 let q4 := Tropic.Op.sub q3 (x i) (x j)
                                                                 let q5 := x i + y i
                                                                 let q6 := x j + y j
                                                                 let q7 := Tropic.Op.sub q3 q5 q6
                                                                 let q8 := Tropic.Op.sub q3 q6 q5
                                                                 let q9 : (Tropic.Basis q3) := { base := 9, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => x j) (Tropic.fork q3 2 (fun h => x i) fun h =>
                                                                                                   Tropic.Op.sub q3 (x j) (x i))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => q7) fun h => q6) (Tropic.fork q3 6 (fun h => q5) fun h => q8)) }
                                                                 have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q9 0 q4 9 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 (x j) 9 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 (x i) 9 rfl rfl)
                                                                   (Tropic.Op.subRow q3 (x i) (x j))
                                                                 have q11 := Tropic.spot_intro q3 q9 3 (Tropic.Op.sub q3 (x j) (x i)) 9 rfl rfl
                                                                 have q12 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro q3 q9 2 (x i) 9 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 (x j) 9 rfl rfl) (Tropic.Op.subRow q3 (x j) (x i))
                                                                 have q13 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q12)
                                                                 have q16 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q3 q9 _ (@Tropic.Lin.radd q3 q9 q7 _ (Tropic.spot_intro q3 q9 4 q7 9 rfl rfl) q6 _
                                                                   (@Tropic.spot_intro q3 q9 5 q6 9 rfl rfl) q5 _ (@Tropic.spot_intro q3 q9 6 q5 9 rfl rfl) (@Tropic.Op.subRow q3 q5 q6)) _ (@Tropic.Lin.radd q3 q9 q8 _
                                                                   (@Tropic.spot_intro q3 q9 7 q8 9 rfl rfl) q5 _ (@Tropic.spot_intro q3 q9 6 q5 9 rfl rfl) q6 _ (@Tropic.spot_intro q3 q9 5 q6 9 rfl rfl) (@Tropic.Op.subRow q3 q6 q5)))
                                                                 have q19 := fun (q17 : ¬Tropic.Op.le q3 q6 q5) => Iff.mp (@Iff.refl _) b (@Or.inl _ _ (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 q5 q6) q17))
                                                                 have q20 := @Iff.mp _ (Tropic.Good q3 true true q8) (Tropic.Op.leSub q3 q6 q5) (Classical.byContradiction q19)
                                                                 have q21 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q9 7 q8 9 rfl rfl) q20
                                                                 have q22 := Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) q21
                                                                 have q24 := fun (q15 : ¬Tropic.Good q3 true false q7) => Tropic.Lin.finish q3 q9 true q7 false (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.spot_intro q3 q9 4 q7 9 rfl rfl)
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 9 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7)))) q22 0 (@Tropic.checked q3 q9 _ 9 rfl rfl) q15
                                                                 have q27 := fun (q25 : ¬Tropic.Op.le q3 q5 q6) => Iff.mp (@Iff.refl _) a (@Or.inl _ _ (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 q6 q5) q25))
                                                                 have q28 := @Iff.mp _ (Tropic.Good q3 true true q7) (Tropic.Op.leSub q3 q5 q6) (Classical.byContradiction q27)
                                                                 have q29 := Tropic.Step.sign_zero _ _ (Classical.byContradiction q24) q28
                                                                 have q30 := @Iff.mpr _ (Tropic.Good q3 false false q7) (Tropic.Op.eqSub q3 q5 q6) q29
                                                                 have q32 := fun (q14 : ¬Tropic.Op.le q3 (x j) (x i)) => have q31 := (And.intro q30 (Iff.mpr (Tropic.Op.ltNot q3 (x i) (x j)) q14) :); (Iff.mp (@Iff.refl _) b (@Or.inr
                                                                   (q5 < q6) _ q31) :)
                                                                 have q33 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (x j) (x i))) (Tropic.Op.leSub q3 (x j) (x i)) (Classical.byContradiction q32)
                                                                 have q34 := Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q11 q33)
                                                                 have q38 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q3 q9 _ (@Tropic.Lin.radd q3 q9 q7 _ (Tropic.spot_intro q3 q9 4 q7 9 rfl rfl) q6 _
                                                                   (@Tropic.spot_intro q3 q9 5 q6 9 rfl rfl) q5 _ (@Tropic.spot_intro q3 q9 6 q5 9 rfl rfl) (@Tropic.Op.subRow q3 q5 q6)) _ (@Tropic.Lin.radd q3 q9 q8 _
                                                                   (Tropic.spot_intro q3 q9 7 q8 9 rfl rfl) q5 _ (@Tropic.spot_intro q3 q9 6 q5 9 rfl rfl) q6 _ (@Tropic.spot_intro q3 q9 5 q6 9 rfl rfl) (@Tropic.Op.subRow q3 q6 q5)))
                                                                 have q39 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q3 q9 4 q7 9 rfl rfl) q28
                                                                 have q40 := Tropic.Lin.plus _ _ _ _ _ q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) q39
                                                                 have q42 := fun (q37 : ¬Tropic.Good q3 true false q8) => Tropic.Lin.finish q3 q9 true q8 false (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.spot_intro q3 q9 7 q8 9 rfl rfl)
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 9 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) q40 0 (@Tropic.checked q3 q9 _ 9 rfl rfl) q37
                                                                 have q43 := Tropic.Step.sign_zero _ _ (Classical.byContradiction q42) q20
                                                                 have q44 := @Iff.mpr _ (Tropic.Good q3 false false q8) (Tropic.Op.eqSub q3 q6 q5) q43
                                                                 have q46 := fun (q36 : ¬Tropic.Op.le q3 (x i) (x j)) => have q45 := (And.intro q44 (Iff.mpr (Tropic.Op.ltNot q3 (x j) (x i)) q36) :); (Iff.mp (@Iff.refl _) a (@Or.inr
                                                                   (q6 < q5) _ q45) :)
                                                                 have q47 := @Iff.mp _ (Tropic.Good q3 true true q4) (Tropic.Op.leSub q3 (x i) (x j)) (Classical.byContradiction q46)
                                                                 have q51 := fun (q1 : ¬x i = x j) => have q49 := (fun (q35 : Tropic.Good q3 true false q4) => have q48 := (@Iff.mpr _ (Tropic.Good q3 false false q4) (Tropic.Op.eqSub q3 (x i)
                                                                   (x j)) (Tropic.Step.sign_zero _ _ q35 q47) :); (q1 q48 :) :); (Tropic.Lin.finish q3 q9 true q4 false (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl)
                                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                                                                                                                    (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus
                                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap
                                                                                                                                    (Tropic.Pack.spot (Nat.pow 9 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) q34 0
                                                                                                                                    (@Tropic.checked q3 q9 _ 9 rfl rfl) q49 :)
                                                                 exact Classical.byContradiction q51)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                            let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                            let q4 := Tropic.Op.sub q3 (x i) (x j)
                                                                                                            let q5 := x i + y i
                                                                                                            let q6 := x j + y j
                                                                                                            let q7 := Tropic.Op.sub q3 q5 q6
                                                                                                            let q8 := Tropic.Op.sub q3 q6 q5
                                                                                                            let q9 := Tropic.Op.sub q3 (y i) (y j)
                                                                                                            let q10 : (Tropic.Basis q3) := { base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => x j)
                                                                                                                                               (Tropic.fork q3 2 (fun h => x i) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (x j) (x i))
                                                                                                                                               fun h => q7))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => q6) (Tropic.fork q3 6 (fun h => q5)
                                                                                                              fun h => q8)) (Tropic.fork q3 8 (fun h => q9) (Tropic.fork q3 9 (fun h => y j) fun h => y i))) }
                                                                                                            have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q10 0 q4 19 rfl rfl) _ _ (Tropic.spot_intro q3 q10 1 (x j) 19 rfl rfl) _ _
                                                                                                              (Tropic.spot_intro q3 q10 2 (x i) 19 rfl rfl) (Tropic.Op.subRow q3 (x i) (x j))
                                                                                                            have q12 := Tropic.spot_intro q3 q10 3 (Tropic.Op.sub q3 (x j) (x i)) 19 rfl rfl
                                                                                                            have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q3 q10 2 (x i) 19 rfl rfl) _ _ (Tropic.spot_intro q3 q10 1
                                                                                                              (x j) 19 rfl rfl) (Tropic.Op.subRow q3 (x j) (x i))
                                                                                                            have q14 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q13)
                                                                                                            have q17 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q3 q10 _ (@Tropic.Lin.radd q3 q10 q7 _
                                                                                                              (Tropic.spot_intro q3 q10 4 q7 19 rfl rfl) q6 _ (@Tropic.spot_intro q3 q10 5 q6 19 rfl rfl) q5 _
                                                                                                              (@Tropic.spot_intro q3 q10 6 q5 19 rfl rfl) (@Tropic.Op.subRow q3 q5 q6)) _ (@Tropic.Lin.radd q3 q10 q8 _
                                                                                                              (@Tropic.spot_intro q3 q10 7 q8 19 rfl rfl) q5 _ (@Tropic.spot_intro q3 q10 6 q5 19 rfl rfl) q6 _
                                                                                                              (@Tropic.spot_intro q3 q10 5 q6 19 rfl rfl) (@Tropic.Op.subRow q3 q6 q5)))
                                                                                                            have q20 := fun (q18 : ¬Tropic.Op.le q3 q6 q5) => Iff.mp (@Iff.refl _) b (@Or.inl _ _ (@Iff.mpr _ _
                                                                                                              (@Tropic.Op.ltNot q3 q5 q6) q18))
                                                                                                            have q21 := @Iff.mp _ (Tropic.Good q3 true true q8) (Tropic.Op.leSub q3 q6 q5) (Classical.byContradiction q20)
                                                                                                            have q22 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q10 7 q8 19 rfl rfl) q21
                                                                                                            have q23 := Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q22
                                                                                                            have q25 := fun (q16 : ¬Tropic.Good q3 true false q7) => Tropic.Lin.finish q3 q10 true q7 false (Tropic.Pack.spot (Nat.pow 19 4))
                                                                                                              (Tropic.spot_intro q3 q10 4 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) q23 0
                                                                                                              (@Tropic.checked q3 q10 _ 19 rfl rfl) q16
                                                                                                            have q28 := fun (q26 : ¬Tropic.Op.le q3 q5 q6) => Iff.mp (@Iff.refl _) a (@Or.inl _ _ (@Iff.mpr _ _
                                                                                                              (@Tropic.Op.ltNot q3 q6 q5) q26))
                                                                                                            have q29 := @Iff.mp _ (Tropic.Good q3 true true q7) (Tropic.Op.leSub q3 q5 q6) (Classical.byContradiction q28)
                                                                                                            have q30 := Tropic.Step.sign_zero _ _ (Classical.byContradiction q25) q29
                                                                                                            have q31 := @Iff.mpr _ (Tropic.Good q3 false false q7) (Tropic.Op.eqSub q3 q5 q6) q30
                                                                                                            have q33 := fun (q15 : ¬Tropic.Op.le q3 (x j) (x i)) => have q32 := (And.intro q31 (Iff.mpr (Tropic.Op.ltNot q3 (x i)
                                                                                                              (x j)) q15) :); (Iff.mp (@Iff.refl _) b (@Or.inr (q5 < q6) _ q32) :)
                                                                                                            have q34 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (x j) (x i))) (Tropic.Op.leSub q3 (x j) (x i))
                                                                                                              (Classical.byContradiction q33)
                                                                                                            have q35 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))
                                                                                                              (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q12 q34)
                                                                                                            let q38 := Tropic.Step.two q3
                                                                                                            have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q10 1 (x j) 19 rfl rfl) _ _ (Tropic.spot_intro q3 q10 9
                                                                                                              (y j) 19 rfl rfl) _ _ (Tropic.spot_intro q3 q10 5 q6 19 rfl rfl) rfl
                                                                                                            have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q10 _ (@Tropic.Lin.radd q3 q10 q9 _
                                                                                                              (Tropic.spot_intro q3 q10 8 q9 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q10 9 _ 19 rfl rfl) _ _
                                                                                                              (@Tropic.spot_intro q3 q10 10 _ 19 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ q39
                                                                                                            have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q10 _ (@Tropic.Lin.radd q3 q10 _ _ (Tropic.spot_intro q3 q10 2
                                                                                                              (x i) 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q10 10 _ 19 rfl rfl) q5 _ (@Tropic.spot_intro q3 q10 6 q5 19 rfl rfl) rfl)) _
                                                                                                              (@Tropic.Lin.rzPlus q3 q10 _ (@Tropic.Lin.radd q3 q10 q7 _ (Tropic.spot_intro q3 q10 4 q7 19 rfl rfl) q6 _
                                                                                                              (Tropic.spot_intro q3 q10 5 q6 19 rfl rfl) q5 _ (@Tropic.spot_intro q3 q10 6 q5 19 rfl rfl) (@Tropic.Op.subRow q3 q5 q6)) _
                                                                                                              (@Tropic.Lin.rzNeg q3 q10 _ q11))
                                                                                                            have q42 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q41)
                                                                                                            have q54 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q3 q10 _ (@Tropic.Lin.radd q3 q10 q7 _
                                                                                                              (Tropic.spot_intro q3 q10 4 q7 19 rfl rfl) q6 _ (Tropic.spot_intro q3 q10 5 q6 19 rfl rfl) q5 _
                                                                                                              (@Tropic.spot_intro q3 q10 6 q5 19 rfl rfl) (@Tropic.Op.subRow q3 q5 q6)) _ (@Tropic.Lin.radd q3 q10 q8 _
                                                                                                              (Tropic.spot_intro q3 q10 7 q8 19 rfl rfl) q5 _ (@Tropic.spot_intro q3 q10 6 q5 19 rfl rfl) q6 _
                                                                                                              (Tropic.spot_intro q3 q10 5 q6 19 rfl rfl) (@Tropic.Op.subRow q3 q6 q5)))
                                                                                                            have q55 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q3 q10 4 q7 19 rfl rfl) q29
                                                                                                            have q56 := Tropic.Lin.plus _ _ _ _ _ q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q55
                                                                                                            have q58 := fun (q53 : ¬Tropic.Good q3 true false q8) => Tropic.Lin.finish q3 q10 true q8 false (Tropic.Pack.spot (Nat.pow 19 7))
                                                                                                              (Tropic.spot_intro q3 q10 7 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) q56 0
                                                                                                              (@Tropic.checked q3 q10 _ 19 rfl rfl) q53
                                                                                                            have q59 := Tropic.Step.sign_zero _ _ (Classical.byContradiction q58) q21
                                                                                                            have q60 := @Iff.mpr _ (Tropic.Good q3 false false q8) (Tropic.Op.eqSub q3 q6 q5) q59
                                                                                                            have q62 := fun (q52 : ¬Tropic.Op.le q3 (x i) (x j)) => have q61 := (And.intro q60 (Iff.mpr (Tropic.Op.ltNot q3 (x j)
                                                                                                              (x i)) q52) :); (Iff.mp (@Iff.refl _) a (@Or.inr (q6 < q5) _ q61) :)
                                                                                                            have q63 := @Iff.mp _ (Tropic.Good q3 true true q4) (Tropic.Op.leSub q3 (x i) (x j)) (Classical.byContradiction q62)
                                                                                                            have q67 := fun (q1 : ¬y i = y j) => have q45 := (fun (q44 : Tropic.Good q3 false false q9) => q1 (@Iff.mpr _ _
                                                                                                              (@Tropic.Op.eqSub q3 _ _) q44) :); have q46 := (fun (q43 : Tropic.Cmp q3 q38 q9 q7) =>
                                                                                                              Tropic.Step.cmp_link _ _ _ _ q43 q45 q30 :); have q47 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                              (Tropic.spot_intro q3 q10 4 q7 19 rfl rfl) q46 :); have q51 := (fun (q37 : ¬Tropic.Cmp q3 q38 q9 q4) =>
                                                                                                              have q48 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q10 0 q4 19 rfl rfl) q37 :);
                                                                                                              have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q47 (Tropic.Pack.spot
                                                                                                              (Nat.pow 19 0)) q48 :); (Tropic.Lin.finish q3 q10 false q9 true (Tropic.Pack.spot (Nat.pow 19 8))
                                                                                                              (Tropic.spot_intro q3 q10 8 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot
                                                                                                              (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                              (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot
                                                                                                              (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))))))
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                                                              (Tropic.Lin.plus _ _ _ _ _ q42 _ q49) 0 (@Tropic.checked q3 q10 _ 19 rfl rfl) q45 :) :); have q65 := (fun
                                                                                                              (q36 : Tropic.Good q3 true false q4) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q45
                                                                                                              (Tropic.Step.sign_zero _ _ q36 q63) :);
                                                                                                              (Tropic.Lin.finish q3 q10 true q4 false (Tropic.Pack.spot (Nat.pow 19 0)) (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl)
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot
                                                                                                                 (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                 (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 19 3)))) q35 0 (@Tropic.checked q3 q10 _ 19 rfl rfl) q65 :)
                                                                                                            exact Classical.byContradiction q67))

variable (hx : X.On s) (hy : Y.On r)

def frame : V.Frame where
  index := grid s r
  pre := pre X Y
  post := post X Y
  low := lo X Y
  high := high X Y
  legal_pre := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pre I) (legal_auto V I)) (legal_auto s I)) (legal_auto r I)) (legal_auto X I)) (legal_auto Y I)
  legal_post := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_post I) (legal_auto V I)) (legal_auto s I)) (legal_auto r I)) (legal_auto X I)) (legal_auto Y I)
  legal_low := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_lo I) (legal_auto V I)) (legal_auto s I)) (legal_auto r I)) (legal_auto X I)) (legal_auto Y I)
  legal_high := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) (legal_auto V I)) (legal_auto s I)) (legal_auto r I)) (legal_auto X I)) (legal_auto Y I)
  join := step X Y
  meet _ := meet hx hy
  telescope h l := telescope hx hy h l

def left : (frame hx hy).Code X where
  val := x
  mod := x_mod
  legal_val := by exact fun I => plot_fun fun J r_1 x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred s.points)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (Grain.index s)) (Grain.index r)) J) a)))
  low _ := inf_le_left
  high k := (le_after k).trans le_sup_left

def right : (frame hx hy).Code Y where
  val := y
  mod := y_mod
  legal_val := by exact fun I => plot_fun fun J r_1 x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred r.points)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (Grain.index s)) (Grain.index r)) J) a)))
  low _ := inf_le_right
  high k := (le_after k).trans le_sup_right

theorem ordered : ((left hx hy).add (right hx hy)).Ordered :=
  fun _ => post_le_add

end Rect

theorem On.frame (hx : X.On s) (hy : Y.On r) :
    ∃ (F : V.Frame) (x : F.Code X) (y : F.Code Y),
    (x.add y).Ordered ∧
    (∀ i, x.val i ∈ s) ∧ (∀ i, y.val i ∈ r) ∧
    hcard F.index = s.card * r.card :=
  ⟨_,_,_,Rect.ordered hx hy,Rect.x_mem,Rect.y_mem, by
    change hcard (Rect.grid s r) = _
    (suffices q0 : ∀ (capture capture_1 : Finset ℝ), Nat.card (↥capture × ↥capture_1) = Nat.card ↥capture * Nat.card ↥capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q20 := @instMulHy._proof_1 ℕ instMulNat (Grain.card s) (Grain.card r)
        have q34 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :);
          have q32 := (fun (q2 : ShelfModel.Sample → Finset ℝ) (q3 : NSA.Rep q1 s.points q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (fixed ℝ)) _ s.points _ q2 q6 q3 :);
          have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 (fixed ℝ) s.points) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) _ (HFinset.pred s.points) _ (fun i i_1 =>
          i_1 ∈ q2 i) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Grain.index s) _ (fun i => ↥(q2 i))
          (@Transfer.Prog.models_empty q1) q10 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Grain.index s)) _ q11 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Grain.card s) _ (fun i =>
          Nat.card ↥(q2 i)) (@Transfer.Prog.models_empty q1) q21 :); have q30 := (fun (q4 : ShelfModel.Sample → Finset ℝ) (q5 : NSA.Rep q1 r.points q4) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset
          (fixed ℝ)) _ r.points _ q4 q6 q5 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 (fixed ℝ) r.points) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) _
          (HFinset.pred r.points) _ (fun i i_1 => i_1 ∈ q4 i) q6 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (Grain.index r) _ (fun i => ↥(q4 i)) q11 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Rect.grid s r) _
          (fun i => ↥(q2 i) × ↥(q4 i)) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Rect.grid s r)) _ q18 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (Grain.index r) _ (fun i => ↥(q4 i)) (@Transfer.Prog.models_empty q1) q15 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Grain.index r)) _ q23 :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Grain.card r) _ (fun i => Nat.card ↥(q4 i)) q22 q24 :); have q26 := (Transfer.tr_eq _ _ (hcard (Rect.grid s r)) _ _ _ q19
          (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q25) :); have q28 := (fun (q27 : ShelfModel.Sample) => q0 (q2 q27) (q4 q27) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q26 q28) :) :); (Transfer.dischargeFixed _ _ (HFinset
          (fixed ℝ)) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q30 :) :);
          (Transfer.dischargeFixed _ _ (HFinset (fixed ℝ)) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q32 :)
        exact Transfer.doneClose _ _ q34); intro capture capture); exact Nat.card_prod ..⟩

theorem frame (X Y : V.Flag) :
    ∃ (F : V.Frame) (x : F.Code X) (y : F.Code Y), (x.add y).Ordered := by
  obtain ⟨_,hx⟩ := X.grain
  obtain ⟨_,hy⟩ := Y.grain
  exact ⟨_,_,_,Rect.ordered hx hy⟩

@[simp] theorem plus_zero (X : V.Flag) : X + 0 = X := by
  obtain ⟨F,x,_,_⟩ := X.frame X
  simp [(x.add F.zero).eq_iff x]

theorem ordered_frame (X : V.Flag) : ∃ (F : V.Frame) (x : F.Code X), x.Ordered := by
  rw [← X.plus_zero]
  obtain ⟨F,x,y,o⟩ := X.frame 0
  exact ⟨F,x.add y,o⟩

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
