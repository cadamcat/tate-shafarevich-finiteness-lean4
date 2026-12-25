-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
set_option synthInstance.maxSize 4096

@[ext] structure Grain (G : Scale) where
  points : HFinset ℝˢ
  light : G.Light points
  nonempty : ∃ x, x ∈ points
  mod : ∀ {x}, x ∈ points → G.Mod x

namespace Grain
variable {G : Scale}

attribute [instance] light
instance : Law (Grain G) (internalSpace Dyn.{0}) := Law.pull points
instance : AllLegal (Grain G) := ⟨fun s => legal_all s.points⟩

theorem legal_points : Legal (@points G) := by (suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Grain G), Plot x → Plot fun i => (x i).points from fun I => plot_fun fun J r x a => h J x a; refine fun I x hx =>
                                                  (?_ : Plot fun i => (x i).points)); exact hx
set_option maxRecDepth 100000 in
theorem legal_mk : Legal (@Grain.mk G) := by
  (suffices q0 : ∀ (I : Probe) (x : Obj.El I.obj → Obj.El (HFinset (fixed ℝ))), Plot (α := fun (i : Obj.El I.obj) => Obj.El (HFinset (fixed ℝ))) (S := internalSpace Dyn) x → ∀ (l : ∀ (i : Obj.El I.obj), Scale.Light G (x i)), Plot (α := fun
     (i : Obj.El I.obj) => Scale.Light G (x i)) (S := trivialSpace Unit) l → ∀ (e : ∀ (i : Obj.El I.obj), ∃ (x_1 : Obj.El (fixed ℝ)), x_1 ∈ x i), Plot (α := fun (i : Obj.El I.obj) => ∃ (x_1 : Obj.El (fixed ℝ)), x_1 ∈ x i)
     (S := trivialSpace Unit) e → ∀ (m : ∀ (i : Obj.El I.obj) {x_1 : Obj.El (fixed ℝ)}, x_1 ∈ x i → Scale.Mod G x_1), Plot (α := fun (i : Obj.El I.obj) => ∀ {x_1 : Obj.El (fixed ℝ)}, x_1 ∈ x i → Scale.Mod G x_1)
     (S := trivialSpace Unit) m → Plot (α := fun (i : Obj.El I.obj) => Grain G) (S := internalSpace Dyn) fun (i : Obj.El I.obj) => { points := x i, light := l i, nonempty := e i, mod := @m i } from (by
      set_option backward.isDefEq.respectTransparency false in
      let q5 := fixed ℝ
      let q6 := HFinset q5
      let q12 := trivialSpace Unit
      let q35 := Space.hom q12 (Space.hom q12 (internalSpace Dyn))
      exact fun (q1 : Probe) => have q37 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El q6) (q7 : Plot q4) => have q34 := (fun (q8 : Probe) (q9 : Obj.El (Arr q8.obj q2.obj))
        (q10 : ∀ (j : Obj.El q8.obj), Scale.Light G (q4 (ieval q9 j))) (q11 : Plot q10) => have q32 := (fun (q13 : Probe) (q14 : Obj.El (Arr q13.obj q8.obj)) (q15 : ∀ (j : Obj.El q13.obj), ∃ x, x ∈ q4 (ieval q9 (ieval q14 j)))
        (q16 : Plot q15) => have q21 := (@Plot.reindex _ _ _ _ _ (@Plot.reindex _ _ _ _ _ q7 q8 q9) q13 q14 :); have q25 := (fun (q24 : Obj.El q13.obj) => q10 (ieval q14 q24) :); have q30 := (fun (q17 : Probe) (q18 : Obj.El
        (Arr q17.obj q13.obj)) (q19 : ∀ (j : Obj.El q17.obj) {x : Obj.El q5}, x ∈ q4 (ieval q9 (ieval q14 (ieval q18 j))) → Scale.Mod G x) (q20 : Plot q19) => have q23 := (fun (q22 : Obj.El q17.obj) => q10 (ieval q14 (ieval q18 q22)) :);
        have q26 := (@Plot.reindex _ _ _ _ q25 (@Plot.reindex _ _ _ _ q10 q11 q13 q14) q17 q18 :); have q28 := (fun (q27 : Obj.El q17.obj) => q15 (ieval q18 q27) :); (q0 _ _ (@Plot.reindex _ _ _ _ _ q21 q17 q18) q23 q26 q28
        (@Plot.reindex q13 _ q12 _ q15 q16 q17 q18) q19 q20 :) :); (@plot_fun q13 (fun i => ∀ {x : Obj.El q5}, x ∈ q4 (ieval q9 (ieval q14 i)) → Scale.Mod G x) (fun i x => Grain G) q12 (internalSpace Dyn) (fun i => instLawTrivialSpaceUnit
        (∀ {x : Obj.El q5}, x ∈ q4 (ieval q9 (ieval q14 i)) → Scale.Mod G x)) (fun i x => instLawInternalSpaceDyn) (fun j => mk (q4 (ieval q9 (ieval q14 j))) (q10 (ieval q14 j)) (q15 j)) q30 :) :); (@plot_fun q8 (fun i => ∃ x, x ∈ q4
        (ieval q9 i)) (fun i x => (∀ {x : Obj.El q5}, x ∈ q4 (ieval q9 i) → Scale.Mod G x) → Grain G) q12 (Space.hom q12 (internalSpace Dyn)) (fun i => instLawTrivialSpaceUnit (∃ x, x ∈ q4 (ieval q9 i))) (fun i x => instLawForallHom)
        (fun j => mk (q4 (ieval q9 j)) (q10 j)) q32 :) :); (@plot_fun q2 (fun i => Scale.Light G (q4 i)) (fun i x => (∃ x, x ∈ q4 i) → (∀ {x : Obj.El q5}, x ∈ q4 i → Scale.Mod G x) → Grain G) q12 q35 (fun i => instLawTrivialSpaceUnit
        (Scale.Light G (q4 i))) (fun i x => instLawForallHom) (fun j => mk (q4 j)) q34 :) :); (@plot_fun q1 (fun i => Obj.El q6) (fun i x => Scale.Light G x → (∃ x_1, x_1 ∈ x) → (∀ {x_1 : Obj.El q5}, x_1 ∈ x → Scale.Mod G x_1) → Grain G)
                                                                                                 (internalSpace Dyn) (Space.hom q12 q35) (fun i => instLawElInternalSpaceDyn q6) (fun i x => instLawForallHom) (fun x =>
                                                                                                 mk) q37 :)); intro I x hx l hl e he m hm); exact hx

variable {s t : Grain G} {x y : ℝˢ}

instance : Membership ℝˢ (Grain G) := ⟨fun s x => x ∈ s.points⟩

/-- Index weights. -/
def index (s : Grain G) := ISub (HFinset.pred s.points)

def weight (s : Grain G) (i : s.index) := ival i

instance : G.Small s.index := G.light_small _

@[simp] theorem weight_mem (i : s.index) : s.weight i ∈ s :=
  HFinset.mem_pred.mp (ival_mem i)

theorem weight_mod (i : s.index) : G.Mod (s.weight i) :=
  s.mod (weight_mem i)

theorem exists_weight_eq (h : x ∈ s) : ∃ i, s.weight i = x :=
  ⟨isub x (HFinset.mem_pred.mpr h), ival_isub ..⟩

def card (s : Grain G) := hcard s.index

theorem card_mod (s : Grain G) : G.Mod s.card := G.small_mod _

def low (s : Finset ℝ) : ℝ := if h : s.Nonempty then s.min' h else 0
def high (s : Finset ℝ) : ℝ := if h : s.Nonempty then s.max' h else 0

def lo (s : Grain G) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ℝ) (fun ρ => low (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) Transfer.Prog.empty (delta% s.1)) (fixed ℝ) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Finset ℝ) (q3 : Rep q1 s.points q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset
                                    (fixed ℝ)) _ s.points _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => low ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                                    (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ (HFinset (fixed ℝ)) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                         (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q6 :)
                                  exact Transfer.doneClose _ _ q8))
def hi (s : Grain G) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ℝ) (fun ρ => high (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) Transfer.Prog.empty (delta% s.1)) (fixed ℝ) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Finset ℝ) (q3 : Rep q1 s.points q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset
                                    (fixed ℝ)) _ s.points _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => high ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                                    (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ (HFinset (fixed ℝ)) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                         (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q6 :)
                                  exact Transfer.doneClose _ _ q8))

@[simp] theorem lo_mem (s : Grain G) : s.lo ∈ s := by
  have h := s.nonempty
  (suffices q0 : ∀ (capture : Finset ℝ), (∃ x, x ∈ capture) → low capture ∈ capture from (by
      set_option backward.isDefEq.respectTransparency false in
      have q23 := fun (q16 : ShelfModel.Stage) => have q21 := (fun (q17 : ShelfModel.Sample → Finset ℝ) (q18 : Rep q16 s.points q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) _ s.points _ q17
        (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => low ρ.2) _ (fixed ℝ) _ q19 (@Transfer.tr_std q16 Type ℝ) :); (Transfer.doneBase q16 _ q20 :) :);
        (Transfer.dischargeFixed _ _ (HFinset (fixed ℝ)) _ _ (@Transfer.Prog.rep_readType q16 _ _ _ _ (@Transfer.Prog.models_push q16 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16) (@Transfer.tr_std q16 Type ℝ))) q21 :)
      have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Finset ℝ) (q3 : Rep q1 s.points q2) => have q12 := (fun (q4 : Obj.El (fixed ℝ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℝ)
        (q7 : Rep q5.stage q4 q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage Type ℝ) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (fixed ℝ)) _ s.points _ (fun i => q2 (q5.run i)) q8 (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℝ) _ q4 _ q6 q9 q7 :);
        (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q10 :) :); have q13 := (@Transfer.tr_ex q1 (fixed ℝ) (fun i => ℝ) (fun x => x ∈ s.points) (fun i x => x ∈ q2 i) (@Transfer.tr_std q1 Type ℝ) q12 :); have q32 := (fun
        (q14 : Reidx q1) (q15 : ∀ (i : ShelfModel.Sample), ∃ x, x ∈ q2 (q14.run i)) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) _ s.points _ (fun i => q2 (q14.run i))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (fixed ℝ) _ (fun i => ℝ) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage Type ℝ) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (fixed ℝ)) _ s.points _ (fun i => q2 (q14.run i)) q26
        (Rep.reidx q3 q14) :); have q28 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (fixed ℝ))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) s.points) (lo s) (fun i => ⟨⟨PUnit.unit, ℝ⟩, q2 (q14.run i)⟩) (fun i => low (q2 (q14.run i))) q27 q25 :);
        have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q28 :); have q31 := (Transfer.finish _ _ q29 (fun (q30 : ShelfModel.Sample) => q0 _ (q15 q30)) :); (Transfer.doneBase q14.stage _ q31 :) :);
        (Transfer.dischargeProof _ _ _ h _ q13 q32 :) :); (Transfer.dischargeFixed _ _ (HFinset (fixed ℝ)) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                             (@Transfer.tr_std q1 Type ℝ))) q33 :)
      exact Transfer.doneClose _ _ q35); clear h; intro capture h)
  rw [low, dif_pos (by exact h)]
  exact Finset.min'_mem ..

@[simp] theorem hi_mem (s : Grain G) : s.hi ∈ s := by
  have h := s.nonempty
  (suffices q0 : ∀ (capture : Finset ℝ), (∃ x, x ∈ capture) → high capture ∈ capture from (by
      set_option backward.isDefEq.respectTransparency false in
      have q23 := fun (q16 : ShelfModel.Stage) => have q21 := (fun (q17 : ShelfModel.Sample → Finset ℝ) (q18 : Rep q16 s.points q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) _ s.points _ q17
        (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => high ρ.2) _ (fixed ℝ) _ q19 (@Transfer.tr_std q16 Type ℝ) :); (Transfer.doneBase q16 _ q20 :) :);
        (Transfer.dischargeFixed _ _ (HFinset (fixed ℝ)) _ _ (@Transfer.Prog.rep_readType q16 _ _ _ _ (@Transfer.Prog.models_push q16 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16) (@Transfer.tr_std q16 Type ℝ))) q21 :)
      have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Finset ℝ) (q3 : Rep q1 s.points q2) => have q12 := (fun (q4 : Obj.El (fixed ℝ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℝ)
        (q7 : Rep q5.stage q4 q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage Type ℝ) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (fixed ℝ)) _ s.points _ (fun i => q2 (q5.run i)) q8 (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℝ) _ q4 _ q6 q9 q7 :);
        (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q10 :) :); have q13 := (@Transfer.tr_ex q1 (fixed ℝ) (fun i => ℝ) (fun x => x ∈ s.points) (fun i x => x ∈ q2 i) (@Transfer.tr_std q1 Type ℝ) q12 :); have q32 := (fun
        (q14 : Reidx q1) (q15 : ∀ (i : ShelfModel.Sample), ∃ x, x ∈ q2 (q14.run i)) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) _ s.points _ (fun i => q2 (q14.run i))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (fixed ℝ) _ (fun i => ℝ) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage Type ℝ) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (fixed ℝ)) _ s.points _ (fun i => q2 (q14.run i)) q26
        (Rep.reidx q3 q14) :); have q28 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (fixed ℝ))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) s.points) (hi s) (fun i => ⟨⟨PUnit.unit, ℝ⟩, q2 (q14.run i)⟩) (fun i => high (q2 (q14.run i))) q27 q25 :);
        have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q28 :); have q31 := (Transfer.finish _ _ q29 (fun (q30 : ShelfModel.Sample) => q0 _ (q15 q30)) :); (Transfer.doneBase q14.stage _ q31 :) :);
        (Transfer.dischargeProof _ _ _ h _ q13 q32 :) :); (Transfer.dischargeFixed _ _ (HFinset (fixed ℝ)) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                             (@Transfer.tr_std q1 Type ℝ))) q33 :)
      exact Transfer.doneClose _ _ q35); clear h; intro capture h)
  rw [high, dif_pos (by exact h)]
  exact Finset.max'_mem ..

theorem lo_mod (s : Grain G) : G.Mod s.lo := s.mod s.lo_mem
theorem hi_mod (s : Grain G) : G.Mod s.hi := s.mod s.hi_mem

theorem lo_le (h : x ∈ s) : s.lo ≤ x := by
  (suffices q0 : ∀ (capture : Finset ℝ) {x : ℝ}, x ∈ capture → low capture ≤ x from (by
      set_option backward.isDefEq.respectTransparency false in
      have q19 := fun (q12 : ShelfModel.Stage) => have q17 := (fun (q13 : ShelfModel.Sample → Finset ℝ) (q14 : Rep q12 s.points q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) _ s.points _ q13
        (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => low ρ.2) _ (fixed ℝ) _ q15 (@Transfer.tr_std q12 Type ℝ) :); (Transfer.doneBase q12 _ q16 :) :);
        (Transfer.dischargeFixed _ _ (HFinset (fixed ℝ)) _ _ (@Transfer.Prog.rep_readType q12 _ _ _ _ (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12) (@Transfer.tr_std q12 Type ℝ))) q17 :)
      have q32 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :); have q30 := (fun
        (q2 : ShelfModel.Sample → Finset ℝ) (q3 : Rep q1 s.points q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (fixed ℝ)) _ s.points _ q2 q6 q3 :); have q28 := (fun (q4 : ShelfModel.Sample → ℝ)
        (q5 : Rep q1 x q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℝ) _ x _ q4 q7 q5 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q8 :); have q27 := (fun (q10 : Reidx q1)
        (q11 : ∀ (i : ShelfModel.Sample), q4 (q10.run i) ∈ q2 (q10.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) _ s.points _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage)
        (Rep.reidx q3 q10) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (lo s) _ (fun i => low (q2 (q10.run i)))
        (@Transfer.Prog.models_empty q10.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q4 (q10.run i)) q22 (Rep.reidx q5 q10) :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q23 :); have q26 := (Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q0 _ (q11 q25)) :); (Transfer.doneBase q10.stage _ q26 :) :); (Transfer.dischargeProof _ _ _ h _ q9 q27 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q28 :) :); (Transfer.dischargeFixed _ _ (HFinset (fixed ℝ)) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                                      (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q30 :)
      exact Transfer.doneClose _ _ q32); clear x lo_le h; intro capture x h)
  rw [low, dif_pos ⟨_,h⟩]
  exact Finset.min'_le _ _ h

theorem le_hi (h : x ∈ s) : x ≤ s.hi := by
  (suffices q0 : ∀ (capture : Finset ℝ) {x : ℝ}, x ∈ capture → x ≤ high capture from (by
      set_option backward.isDefEq.respectTransparency false in
      have q20 := fun (q13 : ShelfModel.Stage) => have q18 := (fun (q14 : ShelfModel.Sample → Finset ℝ) (q15 : Rep q13 s.points q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) _ s.points _ q14
        (@Transfer.Prog.models_empty q13) q15 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => high ρ.2) _ (fixed ℝ) _ q16 (@Transfer.tr_std q13 Type ℝ) :); (Transfer.doneBase q13 _ q17 :) :);
        (Transfer.dischargeFixed _ _ (HFinset (fixed ℝ)) _ _ (@Transfer.Prog.rep_readType q13 _ _ _ _ (@Transfer.Prog.models_push q13 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13) (@Transfer.tr_std q13 Type ℝ))) q18 :)
      have q32 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :); have q30 := (fun
        (q2 : ShelfModel.Sample → Finset ℝ) (q3 : Rep q1 s.points q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (fixed ℝ)) _ s.points _ q2 q6 q3 :); have q28 := (fun (q4 : ShelfModel.Sample → ℝ)
        (q5 : Rep q1 x q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℝ) _ x _ q4 q7 q5 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q8 :); have q27 := (fun (q10 : Reidx q1)
        (q11 : ∀ (i : ShelfModel.Sample), q4 (q10.run i) ∈ q2 (q10.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q4 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q5 q10) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) _ s.points _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q20) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hi s) _ (fun i => high (q2 (q10.run i))) q12 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q23 :); have q26 := (Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q0 _ (q11 q25)) :); (Transfer.doneBase q10.stage _ q26 :) :); (Transfer.dischargeProof _ _ _ h _ q9 q27 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q28 :) :); (Transfer.dischargeFixed _ _ (HFinset (fixed ℝ)) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                                      (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q30 :)
      exact Transfer.doneClose _ _ q32); clear x le_hi h; intro capture x h)
  rw [high, dif_pos ⟨_,h⟩]
  exact Finset.le_max' _ _ h

theorem lo_le_hi (s : Grain G) : s.lo ≤ s.hi := lo_le s.hi_mem

instance : Nonempty s.index := (exists_weight_eq s.lo_mem).nonempty

instance : HasSubset (Grain G) := ⟨fun s t => ∀ ⦃x⦄, x ∈ s → x ∈ t⟩

def single (x : ℝˢ) (m : G.Mod x) : Grain G :=
  ⟨{x}, inferInstance, ⟨x, HFinset.mem_singleton.mpr rfl⟩,
    fun h => (HFinset.mem_singleton.mp h).symm ▸ m⟩

theorem legal_single : Legal (@single G) := by unfold single; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 =>
                                                 (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => {ρ.2}) (Transfer.Prog.plot_push
                                                    ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_1) (Plot.app
                                                    (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :))) :) (plot_proof fun i => single._proof_1 (x (ieval r i))) :) (plot_proof fun i => single._proof_2 (x
                                                    (ieval r i))) :) (plot_proof fun i => @single._proof_3 G (x (ieval r i)) (x_1 i)) :)

@[simp] theorem mem_single (m : G.Mod x) : y ∈ single x m ↔ y = x :=
  HFinset.mem_singleton

@[simp] theorem single_lo (m : G.Mod x) : (single x m).lo = x :=
  (mem_single m).mp (lo_mem _)
@[simp] theorem single_hi (m : G.Mod x) : (single x m).hi = x :=
  (mem_single m).mp (hi_mem _)

instance : Union (Grain G) := ⟨fun s t =>
  ⟨s.points ∪ t.points, inferInstance,
    ⟨_, HFinset.mem_union.mpr (.inl s.lo_mem)⟩,
    fun h => (HFinset.mem_union.mp h).elim s.mod t.mod⟩⟩

@[simp] theorem mem_union : x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t :=
  HFinset.mem_union

set_option maxRecDepth 100000 in
theorem legal_union : Legal (fun s t : Grain G => s ∪ t) := by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q6 := internalSpace Dyn
                                                                         have q14 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                         exact fun (q1 : Probe) => have q39 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Grain G) (q5 : Plot q4) => have q37 := (fun
                                                                           (q7 : Probe) (q8 : Obj.El (Arr q7.obj q2.obj)) (q9 : Obj.El q7.obj → Grain G) (q10 : Plot q9) => have q13 := (fun (q11 : Obj.El q7.obj) =>
                                                                           @HFinset.instUnionEl._proof_1 (fixed ℝ) ((q4 (ieval q8 q11)).points) ((q9 q11).points) :); have q15 := (@legal_auto _ _ _ q14 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                           Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) q7 :); have q16 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :);
                                                                           have q17 := (Plot.app (@legal_points G q7) (Plot.app (Plot.asLegal q5 q7) q16) :); have q18 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) q15 q17 :);
                                                                           have q19 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q18 (Plot.app (@legal_points G q7) q10) :); have q20 := (Plot.app (@legal_mk G q7)
                                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q13 q19) :); have q23 := (fun (q21 : Obj.El q7.obj) => have q22 := (@Scale.instLightUnionElHFinset _ _ _ _ (@light G (q4
                                                                           (ieval q8 q21))) (@light G (q9 q21)) :); (@inferInstance _ q22 :) :); have q24 := (@Plot.app _ _ _ _ _ _ _ _ q20 q23 (@plot_proof q7 _ q23) :); have q28 := (fun
                                                                           (q25 : Obj.El q7.obj) => have q26 := (@HFinset.mem_union (fixed ℝ) ((q4 (ieval q8 q25)).points) ((q9 q25).points) (lo (q4 (ieval q8 q25))) :); (Exists.intro _
                                                                           (Iff.mpr q26 (@Or.inl _ _ (@lo_mem G _))) :) :); have q29 := (@Plot.app _ _ _ _ _ _ _ _ q24 q28 (@plot_proof q7 _ q28) :); have q35 := (fun (q30 : Obj.El q7.obj) =>
                                                                           have q34 := (fun {q31 : Obj.El (fixed ℝ)} (q32 : q31 ∈ (q4 (ieval q8 q30)).points ∪ (q9 q30).points) => Or.elim (@Iff.mp _ _ (@HFinset.mem_union _ _ _ q31) q32)
                                                                           (@mod G (q4 (ieval q8 q30)) q31) (@mod G (q9 q30) q31) :); (@q34 :) :); (@Plot.app _ _ _ _ _ _ _ _ q29 q35 (@plot_proof q7 _ q35) :) :); (@plot_fun q2 (fun i =>
                                                                           Grain G) (fun i x => Grain G) q6 q6 (fun i => instLawInternalSpaceDyn) (fun i x => instLawInternalSpaceDyn) (fun i t => q4 i ∪ t) q37 :) :);
                                                                           (@plot_fun q1 (fun i => Grain G) (fun i x => Grain G → Grain G) q6 (Space.hom q6 q6) (fun i => instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i s t =>
                                                                              s ∪ t) q39 :))

theorem subset_union_left : s ⊆ s ∪ t := fun _ h => mem_union.mpr (.inl h)
theorem subset_union_right : t ⊆ s ∪ t := fun _ h => mem_union.mpr (.inr h)

section
variable {I : Obj.{0}}

set_option maxHeartbeats 4000000 in
def imagePoints [h : HFinite I] (f : I → ℝˢ) : HFinset ℝˢ :=
                  (@Transfer.Prog.read ({ ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ) // Finite (delta% (delta% ρ.1).2) }) (fun ρ => Finset ℝ) (fun
                    (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ) // Finite (delta% (delta% ρ.1).2) }) => @Finset.image (delta% (delta% (delta% ρ.1).1).2) ℝ _ (delta% (delta% ρ.1).2) (@Finset.univ
                    (delta% (delta% (delta% ρ.1).1).2) (@Fintype.ofFinite (delta% (delta% (delta% ρ.1).1).2) (((fun hpb0 => (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q1 := @Subtype.property ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => Finite ρ.1.2) hpb0
                       exact HFinset.univ._proof_1 (⟨⟨PUnit.unit, hpb0.val.fst.snd⟩, q1⟩)))) : ∀ (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ) // Finite (delta% (delta% ρ.1).2) }), @Finite ((delta% (delta% (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite (delta% ρ.2)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (delta% (delta% (delta% ρ.1).1).2)) ρ.2).1).2))) ρ)))) (Transfer.Prog.assumeProof ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) (fun ρ => Finite (delta% (delta% ρ.1).2)) (HFinite I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ℝ) (Arr I (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (opack f)) h) (HFinset (fixed ℝ)) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q21 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) =>
                         have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _
                         (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q7 (@Transfer.tr_std q5.stage Type ℝ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q19 := (fun
                         (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run i)) → ℝ) (q12 : Rep q10.stage (opack f) q11) => have q14 := (fun (q13 : ShelfModel.Sample) => q6 (q10.run q13) :);
                         have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :);
                         have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) (Arr I (fixed ℝ)) _ (opack f) _ q11 q15 q12 :); have q17 := (@Transfer.Prog.models_assumeProof q10.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ))
                         (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (Arr I (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (opack f)) h
                         (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q10.run i))⟩, q11 i⟩) q14 q16 :); have q18 := (Transfer.Prog.fits _ (fun ρ => Finset ℝ) (fun (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ) // Finite ρ.1.2 }) =>
                         @Finset.image ρ.1.1.2 ℝ _ ρ.1.2 (@Finset.univ ρ.1.1.2 (@Fintype.ofFinite ρ.1.1.2 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, ρ.1.1.2⟩, ρ.2⟩)))) _ (HFinset (fixed ℝ)) _ q17 (@Transfer.Prog.rep_readType _ _ _ _ _
                         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std _ Type ℝ))) :); (Transfer.doneBase q10.stage _ q18 :) :); (Transfer.discharge _ _ (Arr I
                         (fixed ℝ)) _ _ q9 q19 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
                       exact Transfer.doneClose _ _ q24)))

theorem mem_imagePoints [HFinite I] [Testable I] {f : I → ℝˢ} (l : Legal f) :
    x ∈ imagePoints f ↔ ∃ i, f i = x := by
  obtain ⟨f,rfl⟩ := l.internal
  (suffices q0 : ∀ {x9 : Type}, ∀ (x10 : x9 → ℝ), ∀ [x11 : Finite x9], ∀ {x12 : ℝ}, @Iff (@Membership.mem ℝ (Finset ℝ) _ (@Finset.image x9 ℝ _ (fun x => x10 x) (@Finset.univ x9 (@Fintype.ofFinite x9 (imagePoints._proof_1
     ⟨⟨⟨PUnit.unit, x9⟩, fun (x : x9) => x10 x⟩, x11⟩)))) x12) (∃ i, x10 i = x12) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q4 := GermKit.U.standard Type
      let q6 := fixed ℝ
      let q12 := Arr I q6
      let q36 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (opack (ieval f))
      have q43 := fun (q20 : ShelfModel.Stage) => have q41 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q20 I q21) => have q23 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q20 _ _ _ _
        (@Transfer.Prog.models_push q20 (PUnit.{1}) _ q4 _ I _ q21 (@Transfer.Prog.models_empty q20) q22)) :); have q40 := (fun (q24 : Reidx q20) (q25 : ∀ (i : ShelfModel.Sample), Finite (q21 (q24.run i))) =>
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q21 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q22 q24) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _
        (fun i => ℝ) q26 (@Transfer.tr_std q24.stage Type ℝ) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q39 := (fun (q29 : Reidx q24.stage) (q30 : (i : ShelfModel.Sample) → q21 (q24.run
        (q29.run i)) → ℝ) (q31 : Rep q29.stage (opack (ieval f)) q30) => have q33 := (fun (q32 : ShelfModel.Sample) => q25 (q29.run q32) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q21 (q24.run
        (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q22 q24) q29) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) q12 _ (opack (ieval f)) _ q30 q34 q31 :);
        have q37 := (@Transfer.Prog.models_assumeProof q29.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => Finite ρ.1.2) _ q36 qi1 (fun i => ⟨⟨PUnit.unit, q21 (q24.run (q29.run i))⟩, q30 i⟩) q33 q35 :);
        have q38 := (Transfer.Prog.fits _ (fun ρ => Finset ℝ) (fun (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ) // Finite ρ.1.2 }) => @Finset.image ρ.1.1.2 ℝ _ ρ.1.2 (@Finset.univ ρ.1.1.2 (@Fintype.ofFinite ρ.1.1.2
        (HFinset.univ._proof_1 ⟨⟨PUnit.unit, ρ.1.1.2⟩, ρ.2⟩)))) _ (HFinset q6) _ q37 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q29.stage)
        (@Transfer.tr_std _ Type ℝ))) :); (Transfer.doneBase q29.stage _ q38 :) :); (Transfer.discharge _ _ q12 _ _ q28 q39 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q23 q40 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) Type) q41 :)
      have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => ℝ) q5 (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q80 := (fun (q9 : Reidx q1)
        (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → ℝ) (q11 : Rep q9.stage f q10) => have q13 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ I q2 q3 q9))) :); have q79 := (fun (q14 : Reidx q9.stage) (q15 : ∀ (i : ShelfModel.Sample), Finite (q2 (q9.run (q14.run i)))) => let q16 := (q14.stage :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => ℝ) (@Transfer.Prog.models_empty q16) (@Transfer.tr_std q16 Type ℝ) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2
        (q9.run (q14.run i))) (@Transfer.Prog.models_empty q16) (Rep.reidx (Rep.reidx q3 q9) q14) :); have q54 := (fun (q45 : Obj.El I) (q46 : Reidx q16) (q47 : (i : ShelfModel.Sample) → q2 (q9.run (q14.run (q46.run i))))
        (q48 : Rep q46.stage q45 q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q9.run (q14.run (q46.run i)))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q9) q14) q46) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => ℝ) q49 (@Transfer.tr_std q46.stage Type ℝ) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ f _
        (fun i => q10 (q14.run (q46.run i))) q50 (Rep.reidx (Rep.reidx q11 q14) q46) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q45 _ q47 q51 q48 :); (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q6 f q45) _ q52 :) :); have q55 := (opack_rep _ _ (ieval f) _ _ (fun i x => q10 (q14.run i) x) (Rep.reidx (Rep.reidx q3 q9) q14) (@Transfer.tr_std q16 Type ℝ) q54 :); have q56 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → ℝ) q12 _ (opack (ieval f)) _ (fun i x => q10 (q14.run i) x) q44 q55 :); have q57 := (@Transfer.Prog.models_assumeProof q16 ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => Finite ρ.1.2) _ q36 qi1 (fun i =>
        ⟨⟨PUnit.unit, q2 (q9.run (q14.run i))⟩, fun x => q10 (q14.run i) x⟩) q15 q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q57 :); have q59 := (@Transfer.Prog.models_push q16
        ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q6) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q6) (imagePoints (ieval f)) (fun i => ⟨PUnit.unit, ℝ⟩) (fun (i : ShelfModel.Sample) => @Finset.image
        (q2 (q9.run (q14.run i))) ℝ _ (fun x => q10 (q14.run i) x) (@Finset.univ (q2 (q9.run (q14.run i))) (Fintype.ofFinite (q2 (q9.run (q14.run i)))))) q19 q58 :); have q77 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q16 x q17) =>
        have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q6 _ x _ q17 q59 q18 :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q60 :); have q72 := (fun (q62 : Obj.El I) (q63 : Reidx q16)
        (q64 : (i : ShelfModel.Sample) → q2 (q9.run (q14.run (q63.run i)))) (q65 : Rep q63.stage q62 q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q9.run (q14.run (q63.run i))))
        (@Transfer.Prog.models_empty q63.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q14) q63) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => ℝ) q66 (@Transfer.tr_std q63.stage Type ℝ) :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ f _ (fun i => q10 (q14.run (q63.run i))) q67 (Rep.reidx (Rep.reidx q11 q14) q63) :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q62 _ q64 q68 q65 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q6 f q62) _ q69 :); (Transfer.tr_eq _ _ (ieval f q62) _ _ _ q70 (Rep.reidx q18 q63) :) :); have q73 := (Transfer.tr_ex _ _ (fun i =>
        ieval f i = x) (fun i i_1 => q10 (q14.run i) i_1 = q17 i) (Rep.reidx (Rep.reidx q3 q9) q14) q72 :); have q75 := (fun (q74 : ShelfModel.Sample) => @q0 _ (q10 (q14.run q74)) (q15 q74) (q17 q74) :); have q76 := (Transfer.finish _ _
        (Transfer.tr_iff _ _ _ _ q61 q73) q75 :); (Transfer.doneBase q16 _ q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℝ) q77 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q13 q79 :) :);
        (Transfer.discharge _ _ q12 _ _ q8 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q81 :)
      exact Transfer.doneClose _ _ q83); rename_i qc1 qc0; clear x I mem_imagePoints qc1 qc0 f l; intro I f _ x); simp

theorem card_imagePoints [HFinite I] (f : I → ℝˢ) :
    (HFinset.card (imagePoints f) : ℝˢ) ≤ hcard I := by
  (suffices q0 : ∀ {x4 : Type}, ∀ (capture : x4 → ℝ), ∀ [x6 : Finite x4], @LE.le ℝ _ (@Nat.cast ℝ _ (@Finset.card ℝ (@Finset.image x4 ℝ _ capture (@Finset.univ x4 (@Fintype.ofFinite x4 (imagePoints._proof_1
     ⟨⟨⟨PUnit.unit, x4⟩, capture⟩, x6⟩)))))) (Nat.cast (Nat.card x4)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q6 := fixed ℝ
      let q12 := Arr I q6
      have q16 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card (imagePoints f))
      let q34 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (opack f)
      have q41 := fun (q18 : ShelfModel.Stage) => have q39 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q18 I q19) => have q21 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q18 _ _ _ _
        (@Transfer.Prog.models_push q18 (PUnit.{1}) _ q4 _ I _ q19 (@Transfer.Prog.models_empty q18) q20)) :); have q38 := (fun (q22 : Reidx q18) (q23 : ∀ (i : ShelfModel.Sample), Finite (q19 (q22.run i))) =>
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q19 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q20 q22) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _
        (fun i => ℝ) q24 (@Transfer.tr_std q22.stage Type ℝ) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q37 := (fun (q27 : Reidx q22.stage) (q28 : (i : ShelfModel.Sample) → q19 (q22.run
        (q27.run i)) → ℝ) (q29 : Rep q27.stage (opack f) q28) => have q31 := (fun (q30 : ShelfModel.Sample) => q23 (q27.run q30) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q19 (q22.run (q27.run i)))
        (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q20 q22) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) q12 _ (opack f) _ q28 q32 q29 :); have q35 := (@Transfer.Prog.models_assumeProof q27.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => Finite ρ.1.2) _ q34 qi1 (fun i => ⟨⟨PUnit.unit, q19 (q22.run (q27.run i))⟩, q28 i⟩) q31 q33 :); have q36 := (Transfer.Prog.fits _ (fun ρ => Finset ℝ) (fun
        (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ) // Finite ρ.1.2 }) => @Finset.image ρ.1.1.2 ℝ _ ρ.1.2 (@Finset.univ ρ.1.1.2 (@Fintype.ofFinite ρ.1.1.2 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, ρ.1.1.2⟩, ρ.2⟩)))) _ (HFinset q6) _ q35
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std _ Type ℝ))) :); (Transfer.doneBase q27.stage _ q36 :) :);
        (Transfer.discharge _ _ q12 _ _ q26 q37 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q21 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) Type) q39 :)
      have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => ℝ) q5 (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q59 := (fun (q9 : Reidx q1)
        (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → ℝ) (q11 : Rep q9.stage (opack f) q10) => have q13 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ I q2 q3 q9))) :); have q58 := (fun (q14 : Reidx q9.stage) (q15 : ∀ (i : ShelfModel.Sample), Finite (q2 (q9.run (q14.run i)))) => have q17 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q6 _ (fun i => ℝ) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage Type ℝ) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q9.run (q14.run i)))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q9) q14) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) q12 _ (opack f) _ (fun i => q10 (q14.run i)) q42 (Rep.reidx q11 q14) :);
        have q44 := (@Transfer.Prog.models_assumeProof q14.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => Finite ρ.1.2) _ q34 qi1 (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q14.run i))⟩, q10 (q14.run i)⟩) q15 q43 :);
        have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q44 :); have q46 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q6)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q6) (imagePoints f) (fun i => ⟨PUnit.unit, ℝ⟩) (fun (i : ShelfModel.Sample) => @Finset.image (q2 (q9.run (q14.run i))) ℝ _ (q10 (q14.run i)) (@Finset.univ (q2
        (q9.run (q14.run i))) (Fintype.ofFinite (q2 (q9.run (q14.run i)))))) q17 q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 q6 (imagePoints f)) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ (HFinset.card (imagePoints f)) _ (fun (i : ShelfModel.Sample) => @Finset.card ℝ (@Finset.image (q2 (q9.run (q14.run i))) ℝ _ (q10 (q14.run i)) (@Finset.univ (q2 (q9.run (q14.run i))) (Fintype.ofFinite (q2 (q9.run
        (q14.run i))))))) (@Transfer.Prog.models_empty q14.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast (HFinset.card (imagePoints f))) _ (fun (i : ShelfModel.Sample) => @Nat.cast ℝ _ (@Finset.card ℝ
        (@Finset.image (q2 (q9.run (q14.run i))) ℝ _ (q10 (q14.run i)) (@Finset.univ (q2 (q9.run (q14.run i))) (Fintype.ofFinite (q2 (q9.run (q14.run i)))))))) (@Transfer.Prog.models_empty q14.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q48) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q42 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q9.run
        (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _
        (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (q2 (q9.run (q14.run i))))) q49 q52 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q53 :); have q56 := (fun (q55 : ShelfModel.Sample) => @q0 _ (q10
        (q14.run q55)) (q15 q55) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q54 q56) :) :); (Transfer.dischargeProof _ _ _ qi1 _ q13 q58 :) :); (Transfer.discharge _ _ q12 _ _ q8 q59 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :)
      exact Transfer.doneClose _ _ q62); rename_i qc0; clear I card_imagePoints qc0 f; intro I capture _)
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact_mod_cast Finset.card_image_le

variable [G.Small I] [Nonempty I]

def image (f : I → ℝˢ) (m : ∀ i, G.Mod (f i)) (l : Legal f) : Grain G :=
  have := G.small_hFinite I
  ⟨imagePoints f,
    ⟨by (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 _
         let q2 : (Hy ℝ) := hnatCast (HFinset.card (imagePoints f))
         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
         let q6 := Tropic.Step.one q5
         have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
         let q10 := Tropic.Op.sub q5 q2 (hnatCast (hcard I))
         let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (hcard I)) fun h => q10) }
         have q12 := Tropic.spot_intro q5 q11 2 (hnatCast (hcard I)) 7 rfl rfl
         have q13 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 (hnatCast (hcard I))) (@card_imagePoints _ this f)
         have q14 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) q13
         have q25 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
         have q27 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card (imagePoints f))) q17 :); (Tropic.Step.cmp_z q5
           (Scale.v G) q2 q6 q1 q18 :) :); have q21 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast (hcard I))) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
           (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _
           (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q15 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot
           (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
           (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) (@Scale.small_mod _ _ qi1) q22 (Tropic.Mag.rootMark q5
           (Scale.v G)) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q12 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
           have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) q25 :); (Tropic.Mag.finish _ _ q26 :)
         exact Classical.byContradiction q27)⟩,
    ⟨_,(mem_imagePoints l).mpr ⟨Classical.ofNonempty,rfl⟩⟩,
    fun h => let ⟨i,e⟩ := (mem_imagePoints l).mp h; e ▸ m i⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_image : Legal (@image G) := by unfold image; (set_option backward.isDefEq.respectTransparency false in
                                                                     let q10 := trivialSpace Unit
                                                                     let q18 := fixed ℝ
                                                                     let q20 := internalSpace Dyn
                                                                     let q48 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → ℝ
                                                                     have q59 := @Subtype.property (Sigma q48) (fun ρ => Finite ρ.fst.snd)
                                                                     have q60 := Scale.small_hFinite G
                                                                     have q85 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q86 : Tropic.Kit := { K := Obj.El q18, field := instFieldHy, order := instLinearOrderHy, strict := q85 }
                                                                     let q87 := Tropic.Step.one q86
                                                                     have q89 := fun (q84 : Tropic.Good q86 false false q87) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q84)
                                                                     let q91 := Tropic.Step.two q86
                                                                     let q93 := fun (h : ℕ) => q87
                                                                     have q163 : (∀ {q139 : Obj} [q140 : Scale.Small G q139] (q141 : Obj.El q139 → Obj.El q18) (q142 : HFinite q139), Scale.Light G
                                                                       (imagePoints q141)) := fun {q139 : Obj} [q140 : Scale.Small G q139] (q141 : Obj.El q139 → Obj.El q18) (q142 : HFinite q139) =>
                                                                       let q144 : (Hy ℝ) := hnatCast (HFinset.card (imagePoints q141)); have q146 := (Tropic.spot_intro q86
                                                                       ({ base := 7, env := Tropic.fork q86 1 (Tropic.fork q86 0 q93 fun h => q144) (Tropic.fork q86 2 (fun h => hnatCast (hcard q139)) fun h => Tropic.Op.sub q86 q144
                                                                       (hnatCast (hcard q139))) }) 2 (hnatCast (hcard q139)) 7 rfl rfl :); have q147 := (Tropic.spot_intro q86
                                                                       ({ base := 7, env := Tropic.fork q86 1 (Tropic.fork q86 0 q93 fun h => q144) (Tropic.fork q86 2 (fun h => hnatCast (hcard q139)) fun h => Tropic.Op.sub q86 q144
                                                                       (hnatCast (hcard q139))) }) 3 (Tropic.Op.sub q86 q144 (hnatCast (hcard q139))) 7 rfl rfl :); have q148 := (@Iff.mp _ (Tropic.Good q86 true true (Tropic.Op.sub q86 q144
                                                                       (hnatCast (hcard q139)))) (Tropic.Op.leSub q86 q144 (hnatCast (hcard q139))) (@card_imagePoints _ q142 q141) :); have q158 := (Tropic.spot_intro q86
                                                                       ({ base := 7, env := Tropic.fork q86 1 (Tropic.fork q86 0 q93 fun h => q144) (Tropic.fork q86 2 (fun h => hnatCast (hcard q139)) fun h => Tropic.Op.sub q86 q144
                                                                       (hnatCast (hcard q139))) }) 0 q87 7 rfl rfl :); have q162 := (fun (q143 : ¬Scale.Mod G q144) => have q154 := (fun (q151 : Tropic.Good q86 true true q144) =>
                                                                       have q152 := (Tropic.Step.sign_zero q86 q144 (trop_hnatCast (HFinset.card (imagePoints q141))) q151 :); (Tropic.Step.cmp_z q86 (Scale.v G) q144 q87 q143 q152 :) :);
                                                                       have q156 := (fun (q145 : ¬Tropic.Cmp q86 q91 q144 (hnatCast (hcard q139))) => have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                       (Tropic.Lin.ofSmall _ _ true _ true _ _ q146 q145) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q144 _ _ _ q147 q148) :);
                                                                       have q150 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q86 _ _ q144 _ (@Tropic.Lin.radd q86 _ _ _ (@Tropic.spot_intro q86 _ 3 _ 7 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q86 _ 2 _ 7 rfl rfl) q144 _ (@Tropic.spot_intro q86 _ 1 q144 7 rfl rfl) (@Tropic.Op.subRow q86 q144 _))) _ q149 :); (Tropic.Lin.finish q86
                                                                       ({ base := 7, env := Tropic.fork q86 1 (Tropic.fork q86 0 q93 fun h => q144) (Tropic.fork q86 2 (fun h => hnatCast (hcard q139)) fun h => Tropic.Op.sub q86 q144
                                                                       (hnatCast (hcard q139))) }) true q144 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q86 _ 1 q144 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q150 0 (@Tropic.checked q86 _ _ 7 rfl rfl) q154 :) :);
                                                                       have q157 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q156) (Tropic.Step.cmp_z q86 (Scale.v G) q144 q87 q143) :);
                                                                       have q159 := (Tropic.Mag.weak _ _ _ _ _ _ q146 _ _ q158 (@Scale.small_mod _ _ q140) q157 (Tropic.Mag.rootMark q86 (Scale.v G)) :);
                                                                       have q160 := (Tropic.Mag.plus _ _ _ _ q159 _ (@Tropic.Mag.weak q86 _ _ q91 q144 _ (@Tropic.spot_intro q86 _ 1 q144 7 rfl rfl) _ _ q146 (Classical.byContradiction q156)
                                                                       (Tropic.Step.cmp_z q86 (Scale.v G) q144 q87 q143) (@Tropic.Mag.twoMark q86 _)) :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (@Tropic.spot_intro q86 _ 0 q87 7 rfl rfl) _ _ (@Tropic.spot_intro q86 _ 1 q144 7 rfl rfl) q143 q89 _ q160 (@Tropic.checked q86 _ _ 7 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ q161 :) :); (Scale.Light.mk (Classical.byContradiction q162) :)
                                                                     have q172 := fun {q164 : Obj} [q165 : Scale.Small G q164] [q166 : Nonempty (Obj.El q164)] (q167 : Obj.El q164 → Obj.El q18) (q168 : Legal q167) (q169 : HFinite q164) =>
                                                                       have q170 := (@mem_imagePoints (q167 Classical.ofNonempty) _ q169 (@Scale.Small.testable _ _ q165) _ q168 :); have q171 := (@Exists.intro (Obj.El q164) (fun i =>
                                                                       q167 i = q167 Classical.ofNonempty) Classical.ofNonempty (@rfl (Obj.El q18) (q167 Classical.ofNonempty)) :); (Exists.intro _ (Iff.mpr q170 q171) :)
                                                                     have q187 := fun {q173 : Obj} [q174 : Scale.Small G q173] (q175 : Obj.El q173 → Obj.El q18) (q176 : ∀ (i : Obj.El q173), Scale.Mod G (q175 i)) (q177 : Legal q175)
                                                                       (q178 : HFinite q173) {q179 : Obj.El q18} (q180 : q179 ∈ imagePoints q175) => have q181 := (@mem_imagePoints q179 _ q178 (@Scale.Small.testable _ _ q174) _ q177 :);
                                                                       have q185 := (fun (q182 : Obj.El q173) (q183 : q175 q182 = q179) => @Eq.rec _ _ (fun x h => Scale.Mod G x) (q176 q182) _ q183 :);
                                                                       (image.match_1 _ (fun x => Scale.Mod G q179) (Iff.mp q181 q180) q185 :)
                                                                     let q192 := Space.hom q10 (Space.hom q10 q20)
                                                                     let q195 := Space.hom (Space.hom q20 q20) q192
                                                                     let q198 := Space.hom q10 q195
                                                                     exact fun (q1 : Probe) => have q200 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) => have q197 := (fun
                                                                       (q6 : Probe) (q7 : Obj.El (Arr q6.obj q2.obj)) (q8 : ∀ (j : Obj.El q6.obj), Scale.Small G (q4 (ieval q7 j))) (q9 : Plot q8) => have q194 := (fun (q11 : Probe)
                                                                       (q12 : Obj.El (Arr q11.obj q6.obj)) (q13 : ∀ (j : Obj.El q11.obj), Nonempty (Obj.El (q4 (ieval q7 (ieval q12 j))))) (q14 : Plot q13) => have q191 := (fun (q15 : Probe)
                                                                       (q16 : Obj.El (Arr q15.obj q11.obj)) (q17 : (j : Obj.El q15.obj) → Obj.El (q4 (ieval q7 (ieval q12 (ieval q16 j)))) → Obj.El q18) (q19 : Plot q17) => have q189 := (fun
                                                                       (q21 : Probe) (q22 : Obj.El (Arr q21.obj q15.obj)) (q23 : ∀ (j : Obj.El q21.obj) (i : Obj.El (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q22 j)))))), Scale.Mod G (q17
                                                                       (ieval q22 j) i)) (q24 : Plot q23) => have q138 := (fun (q25 : Probe) (q26 : Obj.El (Arr q25.obj q21.obj)) (q27 : ∀ (j : Obj.El q25.obj), Legal (q17 (ieval q22
                                                                       (ieval q26 j)))) (q28 : Plot q27) => have q61 : (∀ (q29 : Obj.El q25.obj), @Transfer.Prog.Fits ({ ρ : Sigma q48 // Finite ρ.fst.snd }) (fun ρ => Finset ℝ) (fun
                                                                                                              (ρ : { ρ : Sigma q48 // Finite ρ.fst.snd }) => @Finset.image ρ.val.fst.snd ℝ _ ρ.val.snd (@Finset.univ ρ.val.fst.snd
                                                                                                              (@Fintype.ofFinite ρ.val.fst.snd (HFinset.univ._proof_1 ⟨⟨PUnit.unit, ρ.val.fst.snd⟩, q59 ρ⟩)))) (Transfer.Prog.assumeProof
                                                                                                              (Sigma q48) (fun ρ => Finite ρ.fst.snd) (HFinite (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q22 (ieval q26 q29)))))))
                                                                                                              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q48 (Arr (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q22 (ieval q26 q29)))))) q18)
                                                                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (q4 (ieval q7 (ieval q12 (ieval q16
                                                                                                              (ieval q22 (ieval q26 q29))))))) (opack (q17 (ieval q22 (ieval q26 q29))))) (q60 (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q22
                                                                                                              (ieval q26 q29)))))))) (HFinset q18)) := (fun (q29 : Obj.El q25.obj) => let q33 := (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q22
                                                                       (ieval q26 q29))))) :); have q34 := (q8 (ieval q12 (ieval q16 (ieval q22 (ieval q26 q29)))) :); let q44 := (Arr q33 q18 :); let q45 := (opack (q17 (ieval q22
                                                                       (ieval q26 q29))) :); have q58 := (fun (q30 : ShelfModel.Stage) => have q56 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q30 q33 q31) =>
                                                                       have q35 := (Transfer.tr_fact (IsHFinite q33) _ (@Transfer.Prog.tr_readProp q30 _ _ _ _ (@Transfer.Prog.models_push q30 (PUnit.{1}) _ _ _ q33 _ q31
                                                                       (@Transfer.Prog.models_empty q30) q32)) :); have q54 := (fun (q36 : Reidx q30) (q37 : ∀ (i : ShelfModel.Sample), Finite (q31 (q36.run i))) =>
                                                                       have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q33 _ (fun i => q31 (q36.run i)) (@Transfer.Prog.models_empty q36.stage)
                                                                       (Rep.reidx q32 q36) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q18 _ (fun i => ℝ) q38
                                                                       (@Transfer.tr_std q36.stage Type ℝ) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q53 := (fun (q41 : Reidx q36.stage)
                                                                       (q42 : (i : ShelfModel.Sample) → (fun i => q31 (q36.run i)) (q41.run i) → ℝ) (q43 : Rep q41.stage q45 q42) => have q47 := (fun (q46 : ShelfModel.Sample) => q37
                                                                       (q41.run q46) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q33 _ (fun i => (fun i => q31 (q36.run i)) (q41.run i))
                                                                       (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q32 q36) q41) :); have q50 := (Transfer.Prog.models_push _ q48 q44 _ q45 _ q42 q49 q43 :);
                                                                       have q51 := (@Transfer.Prog.models_assumeProof q41.stage (Sigma q48) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q48 q44
                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q33) q45) (@Scale.small_hFinite _ _ q34) (fun i => ⟨⟨PUnit.unit, (fun i =>
                                                                       (fun i => q31 (q36.run i)) (q41.run i)) i⟩, q42 i⟩) q47 q50 :); have q52 := (Transfer.Prog.fits _ (fun ρ => Finset ℝ) (fun (ρ : { ρ : Sigma q48 // Finite ρ.1.2 }) =>
                                                                       @Finset.image ρ.1.1.2 ℝ _ ρ.1.2 (@Finset.univ ρ.1.1.2 (@Fintype.ofFinite ρ.1.1.2 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, ρ.1.1.2⟩, ρ.2⟩)))) _ (HFinset q18) _ q51
                                                                       (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q18 _ _ (@Transfer.Prog.models_empty q41.stage) (@Transfer.tr_std _ Type ℝ))) :);
                                                                       (Transfer.doneBase q41.stage _ q52 :) :); (Transfer.discharge _ _ q44 _ _ q40 q53 :) :); (Transfer.dischargeProof _ _ _ (@Scale.small_hFinite _ _ q34) _ q35 q54 :) :);
                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 1) Type) q56 :) :); (Transfer.doneClose _ _ q58 :) :); have q64 := (fun (q62 : Obj.El q25.obj) =>
                                                                       have q63 := (q8 (ieval q12 (ieval q16 (ieval q22 (ieval q26 q62)))) :); (@Scale.small_hFinite _ _ q63 :) :); have q65 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                       (Option Unit))) Transfer.Prog.empty q25 :); have q66 := (Plot.app (@legal_ieval_const q25.obj q21.obj q26 q25) (plot_id q25) :); have q67 := (Plot.app
                                                                       (@legal_ieval_const q21.obj q15.obj q22 q25) q66 :); have q68 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q25) q67 :); have q69 := (Plot.app
                                                                       (@legal_ieval_const q11.obj q6.obj q12 q25) q68 :); have q70 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q25) q69 :); have q71 := (Transfer.Prog.plot_push _
                                                                       (fun ρ => Type) q65 (Plot.app (Plot.asLegal q5 q25) q70) :); have q74 := (fun (q72 : Obj.El q25.obj) => have q73 := (q8 (ieval q12 (ieval q16 (ieval q22
                                                                       (ieval q26 q72)))) :); (@Scale.Small.testable _ _ q73 :) :); have q75 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q18 q25 :);
                                                                       have q76 := (@plot_opack _ _ _ q74 _ (Plot.app (Plot.asLegal q5 q25) q70) q75 (Plot.app (Plot.asLegal q19 q25) q67) :); have q77 := (@Transfer.Prog.plot_assumeProof _ _
                                                                       (fun ρ => Finite ρ.1.2) _ _ q64 (Transfer.Prog.plot_push _ q48 q71 q76) :); have q78 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_mk G q25) (fun (i : Obj.El q25.obj) =>
                                                                       @imagePoints (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q22 (ieval q26 i)))))) (q60 (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q22 (ieval q26 i))))))) (q17 (ieval q22
                                                                       (ieval q26 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q61 q77) :);
                                                                       have q113 : (∀ (q79 : Obj.El q25.obj), @Scale.Light q18 G (@imagePoints (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q22 (ieval q26 q79)))))) (q60 (q4 (ieval q7 (ieval q12
                                                                         (ieval q16 (ieval q22 (ieval q26 q79))))))) (q17 (ieval q22 (ieval q26 q79))))) := (fun (q79 : Obj.El q25.obj) => have q81 := (q8 (ieval q12 (ieval q16 (ieval q22
                                                                       (ieval q26 q79)))) :); have q82 := (@Scale.small_hFinite _ _ q81 :); let q83 := (@hnatCast ℝ _ (@HFinset.card q18 (@imagePoints (q4 (ieval q7 (ieval q12 (ieval q16
                                                                       (ieval q22 (ieval q26 q79)))))) q82 (q17 (ieval q22 (ieval q26 q79))))) :); let q92 : (Hy ℝ) := hnatCast (hcard (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q22
                                                                       (ieval q26 q79))))))); have q94 := (Tropic.spot_intro q86 ({ base := 7, env := Tropic.fork q86 1 (Tropic.fork q86 0 q93 fun h => q83) (Tropic.fork q86 2 (fun h => q92)
                                                                       fun h => Tropic.Op.sub q86 q83 q92) }) 2 q92 7 rfl rfl :); have q95 := (Tropic.spot_intro q86
                                                                       ({ base := 7, env := Tropic.fork q86 1 (Tropic.fork q86 0 q93 fun h => q83) (Tropic.fork q86 2 (fun h => q92) fun h => Tropic.Op.sub q86 q83 q92) }) 3
                                                                       (Tropic.Op.sub q86 q83 q92) 7 rfl rfl :); have q96 := (@Iff.mp _ (Tropic.Good q86 true true (Tropic.Op.sub q86 q83 q92)) (Tropic.Op.leSub q86 q83 q92)
                                                                       (@card_imagePoints _ q82 _) :); have q106 := (Tropic.spot_intro q86 ({ base := 7, env := Tropic.fork q86 1 (Tropic.fork q86 0 q93 fun h => q83) (Tropic.fork q86 2
                                                                       (fun h => q92) fun h => Tropic.Op.sub q86 q83 q92) }) 0 q87 7 rfl rfl :); have q109 := (Tropic.spot_intro q86
                                                                       ({ base := 7, env := Tropic.fork q86 1 (Tropic.fork q86 0 q93 fun h => q83) (Tropic.fork q86 2 (fun h => q92) fun h => Tropic.Op.sub q86 q83 q92) }) 1 q83 7 rfl rfl :);
                                                                       have q110 := (Tropic.checked q86 ({ base := 7, env := Tropic.fork q86 1 (Tropic.fork q86 0 q93 fun h => q83) (Tropic.fork q86 2 (fun h => q92) fun h =>
                                                                       Tropic.Op.sub q86 q83 q92) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl :); have q112 := (fun (q80 : ¬Scale.Mod G q83) => have q102 := (fun
                                                                       (q99 : Tropic.Good q86 true true q83) => have q100 := (Tropic.Step.sign_zero q86 q83 (@trop_hnatCast _) q99 :); (Tropic.Step.cmp_z q86
                                                                       (Scale.v G) q83 q87 q80 q100 :) :); have q104 := (fun (q90 : ¬Tropic.Cmp q86 q91 q83 q92) => have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q94 q90) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q83 _ _ _ q95 q96) :);
                                                                       have q98 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q86 _ _ q83 _ (@Tropic.Lin.radd q86 _ _ _ (@Tropic.spot_intro q86 _ 3 _ 7 rfl rfl) q92 _
                                                                       (@Tropic.spot_intro q86 _ 2 q92 7 rfl rfl) q83 _ (@Tropic.spot_intro q86 _ 1 q83 7 rfl rfl) (@Tropic.Op.subRow q86 q83 q92))) _ q97 :); (Tropic.Lin.finish q86
                                                                       ({ base := 7, env := Tropic.fork q86 1 (Tropic.fork q86 0 q93 fun h => q83) (Tropic.fork q86 2 (fun h => q92) fun h => Tropic.Op.sub q86 q83 q92) }) true q83 true
                                                                       (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q86 _ 1 q83 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                                                                       (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q98 0 (@Tropic.checked q86 _ _ 7 rfl rfl) q102 :) :); have q105 := (Tropic.Step.cmp_link _ _ _ _
                                                                       (Classical.byContradiction q104) (Tropic.Step.cmp_z q86 (Scale.v G) q83 q87 q80) :); have q107 := (Tropic.Mag.weak _ _ _ _ _ _ q94 _ _ q106
                                                                       (@Scale.small_mod _ _ q81) q105 (Tropic.Mag.rootMark q86 (Scale.v G)) :); have q108 := (Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.weak q86 _ _ q91 q83 _
                                                                       (@Tropic.spot_intro q86 _ 1 q83 7 rfl rfl) q92 _ q94 (Classical.byContradiction q104) (Tropic.Step.cmp_z q86 (Scale.v G) q83 q87 q80) (@Tropic.Mag.twoMark q86 _)) :);
                                                                       have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ q106 _ _ q109 q80 q89 _ q108 q110 :); (Tropic.Mag.finish _ _ q111 :) :); (Scale.Light.mk
                                                                       (Classical.byContradiction q112) :) :); have q114 := (@Plot.app _ _ _ _ _ _ _ _ q78 q113 (@plot_proof q25 _ q113) :); have q120 := (fun (q115 : Obj.El q25.obj) =>
                                                                       have q116 := (q8 (ieval q12 (ieval q16 (ieval q22 (ieval q26 q115)))) :); have q117 := (q13 (ieval q16 (ieval q22 (ieval q26 q115))) :); have q118 := (@mem_imagePoints
                                                                       (q17 (ieval q22 (ieval q26 q115)) Classical.ofNonempty) _ (@Scale.small_hFinite _ _ q116) (@Scale.Small.testable G _ q116) _ (q27 q115) :); (Exists.intro _ (Iff.mpr q118
                                                                       (@Exists.intro _ _ _ (@rfl _ _))) :) :); have q121 := (@Plot.app _ _ _ _ _ _ _ _ q114 q120 (@plot_proof q25 _ q120) :);
                                                                       have q136 : (∀ (q122 : Obj.El q25.obj), ∀ {q123 : Obj.El q18}, (@Membership.mem (Obj.El q18) (Obj.El (HFinset q18)) _ (@imagePoints (q4 (ieval q7 (ieval q12 (ieval q16
                                                                         (ieval q22 (ieval q26 q122)))))) (q60 (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q22 (ieval q26 q122))))))) (q17 (ieval q22
                                                                         (ieval q26 q122)))) q123) → Scale.Mod G q123) := (fun (q122 : Obj.El q25.obj) => let q125 := (ieval q22 (ieval q26 q122) :); let q126 := (q4 (ieval q7 (ieval q12
                                                                       (ieval q16 q125))) :); have q127 := (@Scale.small_hFinite _ _ (q8 (ieval q12 (ieval q16 q125))) :); have q128 := (@Scale.Small.testable _ _ (q8 (ieval q12
                                                                       (ieval q16 q125))) :); have q135 := (fun {q123 : Obj.El q18} (q124 : @Membership.mem (Obj.El q18) (Obj.El (HFinset q18)) _ (@imagePoints q126 q127 (q17 q125)) q123) =>
                                                                       have q129 := (Iff.mp (@mem_imagePoints q123 _ q127 q128 _ (q27 q122)) q124 :); have q133 := (fun (q130 : Obj.El q126) (q131 : q17 q125 q130 = q123) => @Eq.rec _ _
                                                                       (fun x h => Scale.Mod G x) (q23 (ieval q26 q122) q130) _ q131 :); (image.match_1 _ (fun x => Scale.Mod G q123) q129 q133 :) :); (@q135 :) :);
                                                                       (@Plot.app _ _ _ _ _ _ _ _ q121 q136 (@plot_proof q25 _ q136) :) :); (@plot_fun q21 (fun i => Legal (q17 (ieval q22 i))) (fun i x => Grain G) q10 q20 (fun i =>
                                                                       instLawTrivialSpaceUnit (Legal (q17 (ieval q22 i)))) (fun i x => instLawInternalSpaceDyn) (fun i l => have this := q60 (q4 (ieval q7 (ieval q12 (ieval q16
                                                                       (ieval q22 i))))); { points := imagePoints (q17 (ieval q22 i)), light := q163 (q17 (ieval q22 i)) this, nonempty := q172 (q17 (ieval q22 i)) l this, mod := @q187 (q4
                                                                                              (ieval q7 (ieval q12 (ieval q16 (ieval q22 i))))) (q8 (ieval q12 (ieval q16 (ieval q22 i)))) (q17 (ieval q22 i)) (q23 i) l this }) q138 :) :);
                                                                       (@plot_fun q15 (fun i => ∀ (i_1 : Obj.El (q4 (ieval q7 (ieval q12 (ieval q16 i))))), Scale.Mod G (q17 i i_1)) (fun i x => Legal (q17 i) → Grain G) q10
                                                                       (Space.hom q10 q20) (fun i => instLawTrivialSpaceUnit (∀ (i_1 : Obj.El (q4 (ieval q7 (ieval q12 (ieval q16 i))))), Scale.Mod G (q17 i i_1))) (fun i x =>
                                                                       instLawForallHom) (fun i m l => have this := q60 (q4 (ieval q7 (ieval q12 (ieval q16 i))));
                                                                       { points := imagePoints (q17 i), light := q163 (q17 i) this, nonempty := q172 (q17 i) l this, mod := @q187 (q4 (ieval q7 (ieval q12 (ieval q16 i)))) (q8 (ieval q12
                                                                           (ieval q16 i))) (q17 i) m l this }) q189 :) :); (@plot_fun q11 (fun i => Obj.El (q4 (ieval q7 (ieval q12 i))) → Obj.El q18) (fun i x => (∀ (i : Obj.El (q4 (ieval q7
                                                                       (ieval q12 i)))), Scale.Mod G (x i)) → Legal x → Grain G) (Space.hom q20 q20) q192 (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i f m l =>
                                                                       have this := q60 (q4 (ieval q7 (ieval q12 i))); { points := imagePoints f, light := q163 f this, nonempty := q172 f l this, mod := @q187 (q4 (ieval q7 (ieval q12 i)))
                                                                                                                           (q8 (ieval q12 i)) f m l this }) q191 :) :); (@plot_fun q6 (fun i => Nonempty (Obj.El (q4 (ieval q7 i)))) (fun i x =>
                                                                       (f : Obj.El (q4 (ieval q7 i)) → Obj.El q18) → (∀ (i : Obj.El (q4 (ieval q7 i))), Scale.Mod G (f i)) → Legal f → Grain G) q10 q195 (fun i => instLawTrivialSpaceUnit
                                                                       (Nonempty (Obj.El (q4 (ieval q7 i))))) (fun i x => instLawForallHom) (fun i [Nonempty (Obj.El (q4 (ieval q7 i)))] f m l => have this := q60 (q4 (ieval q7 i));
                                                                       { points := imagePoints f, light := q163 f this, nonempty := q172 f l this, mod := @q187 (q4 (ieval q7 i)) (q8 i) f m l this }) q194 :) :); (@plot_fun q2 (fun i =>
                                                                       Scale.Small G (q4 i)) (fun i x => [Nonempty (Obj.El (q4 i))] → (f : Obj.El (q4 i) → Obj.El q18) → (∀ (i : Obj.El (q4 i)), Scale.Mod G
                                                                       (f i)) → Legal f → Grain G) q10 q198 (fun i => instLawTrivialSpaceUnit (Scale.Small G (q4 i))) (fun i x => instLawForallHom) (fun i [inst : Scale.Small G
                                                                       (q4 i)] [Nonempty (Obj.El (q4 i))] f m l => have this := q60 (q4 i);
                                                                       { points := imagePoints f, light := q163 f this, nonempty := q172 f l this, mod := @q187 (q4 i) inst f m l this }) q197 :) :);
                                                                       (@plot_fun q1 (fun i => Obj) (fun i x => [Scale.Small G x] → [Nonempty (Obj.El x)] → (f : Obj.El x → Obj.El q18) → (∀ (i : Obj.El x), Scale.Mod G
                                                                          (f i)) → Legal f → Grain G) (internalSpace Dyn) (Space.hom q10 q198) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom)
                                                                          (fun i {I} [inst : Scale.Small G I] [Nonempty (Obj.El I)] f m l => have this := q60 I;
                                                                          { points := imagePoints f, light := q163 f this, nonempty := q172 f l this, mod := @q187 I inst f m l this }) q200 :))

@[simp] theorem mem_image {f : I → ℝˢ} {m l} :
    x ∈ image (G := G) f m l ↔ ∃ i, f i = x :=
  have := G.small_hFinite I
  mem_imagePoints l

end

def map (s : Grain G) (f : ℝˢ → ℝˢ) (m : ∀ x ∈ s, G.Mod (f x))
    (l : Legal f) : Grain G :=
  image (l := by exact fun I => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred s.points)) J) a))) (fun i => f (s.weight i)) (fun i => m _ (weight_mem i))

set_option maxRecDepth 100000 in
theorem legal_map : Legal (@map G) := by unfold map; (set_option backward.isDefEq.respectTransparency false in
                                                               let q6 := internalSpace Dyn
                                                               let q10 := fixed ℝ
                                                               have q20 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                               let q21 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q10
                                                               let q30 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop
                                                               have q89 := @instSmallIndex G
                                                               have q90 := @instNonemptyElIndex G
                                                               have q95 := fun (q91 : Grain G) (q92 : Obj.El q10 → Obj.El q10) (q93 : ∀ x ∈ q91, Scale.Mod G (q92 x)) (q94 : Obj.El (index q91)) => q93 _ (@weight_mem G q91 q94)
                                                               have q112 := fun (q96 : Grain G) (q97 : Obj.El q10 → Obj.El q10) (q98 : Legal q97) (q99 : Probe) => have q110 := (fun (q100 : Probe) (q101 : Obj.El (Arr q100.obj q99.obj))
                                                                 (q102 : Obj.El q100.obj → Obj.El (index q96)) (q103 : Plot q102) => have q106 := (fun (q104 : Obj.El q100.obj) => @ival._proof_1 q10 (HFinset.pred q96.points) (q102 q104) :);
                                                                 have q107 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q30)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q30 (IPred q10) q21
                                                                 (HFinset.pred q96.points)) q100 :); have q108 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub (HFinset.pred q96.points)) _ _ q107 q103 :);
                                                                 (@Plot.app _ _ _ _ _ _ _ _ (q98 q100) (fun i => weight q96 (q102 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q106 q108) :) :);
                                                                 (@plot_fun q99 (fun i => Obj.El (index q96)) (fun i x => Obj.El q10) q6 q6 (fun i => instLawElInternalSpaceDyn (index q96)) (fun i x => instLawElInternalSpaceDyn q10)
                                                                    (fun i i_1 => q97 (weight q96 i_1)) q110 :)
                                                               let q117 := Space.hom (trivialSpace Unit) (Space.hom (trivialSpace Unit) q6)
                                                               exact fun (q1 : Probe) => have q119 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Grain G) (q5 : Plot q4) => have q116 := (fun (q7 : Probe)
                                                                 (q8 : Obj.El (Arr q7.obj q2.obj)) (q9 : Obj.El q7.obj → Obj.El q10 → Obj.El q10) (q11 : Plot q9) => have q114 := (fun (q12 : Probe) (q13 : Obj.El (Arr q12.obj q7.obj))
                                                                 (q14 : ∀ (j : Obj.El q12.obj), ∀ x ∈ q4 (ieval q8 (ieval q13 j)), Scale.Mod G (q9 (ieval q13 j) x)) (q15 : Plot q14) => have q88 := (fun (q16 : Probe) (q17 : Obj.El
                                                                 (Arr q16.obj q12.obj)) (q18 : ∀ (j : Obj.El q16.obj), Legal (q9 (ieval q13 (ieval q17 j)))) (q19 : Plot q18) => have q24 := (fun (q22 : Obj.El q16.obj) =>
                                                                 @HFinset.pred._proof_1 q10 ((q4 (ieval q8 (ieval q13 (ieval q17 q22)))).points) :); have q25 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q16) (plot_id q16) :);
                                                                 have q26 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q16) q25 :); have q27 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q16) q26 :); have q28 := (Plot.app
                                                                 (@legal_points G q16) (Plot.app (Plot.asLegal q5 q16) q27) :); have q29 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q20 q21 q16) q28 :);
                                                                 have q31 := (@Transfer.Prog.plot_push _ _ q30 _ _ (fun i => HFinset.pred (q4 (ieval q8 (ieval q13 (ieval q17 i)))).points) (@legal_auto _ _ _ q20 q21 q16)
                                                                 (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q29) :); have q32 := (Transfer.Prog.plot_readType _ (fun ρ => Subtype ρ.2) q31 :); have q33 := (@Plot.app _ _ _ _ _ _ _ _
                                                                 (@legal_image G q16) (fun i => index (q4 (ieval q8 (ieval q13 (ieval q17 i))))) q32 :); have q36 := (fun (q34 : Obj.El q16.obj) => @instSmallIndex G (q4 (ieval q8 (ieval q13
                                                                 (ieval q17 q34)))) :); have q37 := (@Plot.app _ _ _ _ _ _ _ _ q33 q36 (@plot_proof q16 _ q36) :); have q40 := (fun (q38 : Obj.El q16.obj) => @instNonemptyElIndex G (q4
                                                                 (ieval q8 (ieval q13 (ieval q17 q38)))) :); have q41 := (@Plot.app _ _ _ _ _ _ _ _ q37 q40 (@plot_proof q16 _ q40) :); have q61 := (fun (q42 : Probe) (q43 : Obj.El
                                                                 (Arr q42.obj q16.obj)) (q44 : (j : Obj.El q42.obj) → Obj.El (index (q4 (ieval q8 (ieval q13 (ieval q17 (ieval q43 j))))))) (q45 : Plot q44) => have q46 := (Plot.app
                                                                 (@legal_ieval_const q42.obj q16.obj q43 q42) (plot_id q42) :); have q47 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q42) q46 :); have q48 := (Plot.app
                                                                 (@legal_ieval_const q12.obj q7.obj q13 q42) q47 :); have q51 := (fun (q49 : Obj.El q42.obj) => @ival._proof_1 q10 (HFinset.pred (q4 (ieval q8 (ieval q13 (ieval q17
                                                                 (ieval q43 q49))))).points) (q44 q49) :); have q54 := (fun (q52 : Obj.El q42.obj) => @HFinset.pred._proof_1 q10 ((q4 (ieval q8 (ieval q13 (ieval q17
                                                                 (ieval q43 q52))))).points) :); have q55 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q42) q48 :); have q56 := (Plot.app (@legal_points G q42) (Plot.app
                                                                 (Plot.asLegal q5 q42) q55) :); have q57 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q20 q21 q42) q56 :);
                                                                 have q58 := (@Transfer.Prog.plot_push _ _ q30 _ _ (fun i => HFinset.pred (q4 (ieval q8 (ieval q13 (ieval q17 (ieval q43 i))))).points) (@legal_auto _ _ _ q20 q21 q42)
                                                                 (@Transfer.Prog.plot_read _ _ _ _ _ _ q54 q57) :); have q59 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub (HFinset.pred (q4 (ieval q8 (ieval q13
                                                                 (ieval q17 (ieval q43 i))))).points)) _ _ q58 q45 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.asLegal q11 q42) q48) (fun i => weight (q4 (ieval q8 (ieval q13 (ieval q17
                                                                 (ieval q43 i))))) (q44 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q51 q59) :) :); have q62 := (@plot_fun q16 (fun i => Obj.El (index (q4 (ieval q8 (ieval q13 (ieval q17 i))))))
                                                                 (fun i x => Obj.El q10) q6 q6 (fun i => instLawElInternalSpaceDyn (index (q4 (ieval q8 (ieval q13 (ieval q17 i)))))) (fun i x => instLawElInternalSpaceDyn q10) (fun i i_1 =>
                                                                 q9 (ieval q13 (ieval q17 i)) (weight (q4 (ieval q8 (ieval q13 (ieval q17 i)))) i_1)) q61 :); have q67 := (fun (q63 : Obj.El q16.obj) => fun (q64 : Obj.El (index (q4 (ieval q8
                                                                 (ieval q13 (ieval q17 q63)))))) => have q65 := (@weight_mem G (q4 (ieval q8 (ieval q13 (ieval q17 q63)))) q64 :); (q14 _ _ q65 :) :); have q68 := (@Plot.app _ _ _ _ _ _ _ _
                                                                 (Plot.app q41 q62) q67 (@plot_proof q16 _ q67) :); have q86 : (∀ (q69 : Obj.El q16.obj) (q70 : Probe), Plot fun (i : Obj.El q70.obj) (i_1 : Obj.El (index (q4 (ieval q8
                                                                                                                      (ieval q13 (ieval q17 q69)))))) => q9 (ieval q13 (ieval q17 q69)) (weight (q4 (ieval q8 (ieval q13
                                                                                                                      (ieval q17 q69)))) i_1)) := (fun (q69 : Obj.El q16.obj) => let q74 := (q4 (ieval q8 (ieval q13 (ieval q17 q69))) :);
                                                                 let q75 := (index q74 :); let q78 := (HFinset.pred q74.points :); (fun (q70 : Probe) => have q83 := (fun (q71 : Probe) (q72 : Obj.El (Arr q71.obj q70.obj))
                                                                 (q73 : Obj.El q71.obj → Obj.El q75) (q76 : Plot q73) => have q79 := (fun (q77 : Obj.El q71.obj) => @ival._proof_1 q10 q78 (q73 q77) :); have q80 := (@legal_auto _ _ _
                                                                 (instAllLegalEl (fixed (Option (Sigma q30)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q30 (IPred q10) q21 q78) q71 :); have q81 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                 Subtype ρ.2) (fun i => ISub q78) _ _ q80 q76 :); (@Plot.app _ _ _ _ _ _ _ _ (q18 q69 q71) (fun i => weight q74 (q73 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q81) :) :);
                                                                 (@plot_fun q70 (fun i => Obj.El q75) (fun i x => Obj.El q10) q6 q6 (fun i => instLawElInternalSpaceDyn q75) (fun i x => instLawElInternalSpaceDyn q10) (fun i i_1 => q9
                                                                 (ieval q13 (ieval q17 q69)) (weight q74 i_1)) q83 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q68 q86 (@plot_proof q16 _ q86) :) :); (@plot_fun q12 (fun i => Legal (q9
                                                                 (ieval q13 i))) (fun i x => Grain G) (trivialSpace Unit) q6 (fun i => instLawTrivialSpaceUnit (Legal (q9 (ieval q13 i)))) (fun i x => instLawInternalSpaceDyn) (fun i l =>
                                                                 image (fun i_1 => q9 (ieval q13 i) (weight (q4 (ieval q8 (ieval q13 i))) i_1)) (q95 (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) (q14 i)) (q112 (q4 (ieval q8
                                                                 (ieval q13 i))) (q9 (ieval q13 i)) l)) q88 :) :); (@plot_fun q7 (fun i => ∀ x ∈ q4 (ieval q8 i), Scale.Mod G (q9 i x)) (fun i x => Legal (q9 i) → Grain G) (trivialSpace Unit)
                                                                 (Space.hom (trivialSpace Unit) q6) (fun i => instLawTrivialSpaceUnit (∀ x ∈ q4 (ieval q8 i), Scale.Mod G (q9 i x))) (fun i x => instLawForallHom) (fun i m l => image
                                                                 (fun i_1 => q9 i (weight (q4 (ieval q8 i)) i_1)) (q95 (q4 (ieval q8 i)) (q9 i) m) (q112 (q4 (ieval q8 i)) (q9 i) l)) q114 :) :); (@plot_fun q2 (fun i =>
                                                                 Obj.El q10 → Obj.El q10) (fun i x => (∀ x_1 ∈ q4 i, Scale.Mod G (x x_1)) → Legal x → Grain G) (Space.hom q6 q6) q117 (fun i => instLawForallHom) (fun i x => instLawForallHom)
                                                                 (fun i f m l => image (fun i_1 => f (weight (q4 i) i_1)) (q95 (q4 i) f m) (q112 (q4 i) f l)) q116 :) :);
                                                                 (@plot_fun q1 (fun i => Grain G) (fun i x => (f : Obj.El q10 → Obj.El q10) → (∀ x_1 ∈ x, Scale.Mod G (f x_1)) → Legal f → Grain G) q6 (Space.hom (Space.hom q6 q6) q117)
                                                                    (fun i => instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i s f m l => image (fun i => f (weight s i)) (q95 s f m) (q112 s f l)) q119 :))

@[simp] theorem mem_map {f : ℝˢ → ℝˢ} {m l} :
    y ∈ s.map f m l ↔ ∃ x ∈ s, f x = y := by
  rw [map,mem_image]
  refine ⟨fun ⟨i,e⟩ => ⟨_,weight_mem i,e⟩, ?_⟩
  rintro ⟨x,h,e⟩
  obtain ⟨i,rfl⟩ := exists_weight_eq h
  exact ⟨i,e⟩

local instance : Nonempty (s.index ×ᵢ t.index) :=
  ⟨ipair Classical.ofNonempty Classical.ofNonempty⟩
instance : Add (Grain G) := ⟨fun s t =>
  image (l := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred s.points)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (index s)) (index t)) J) a))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred t.points)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (index s)) (index t)) J) a)))))) (I := s.index ×ᵢ t.index)
    (fun p => s.weight (ifst p) + t.weight (isnd p))
    (fun _ => (weight_mod _).add (weight_mod _))⟩

set_option maxRecDepth 100000 in
theorem legal_add : Legal (fun s t : Grain G => s+t) := by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q6 := internalSpace Dyn
                                                                     have q12 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                     let q13 := fixed ℝ
                                                                     let q14 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q13
                                                                     let q21 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop
                                                                     let q23 := fun (ρ : Sigma q21) => Subtype ρ.2
                                                                     have q108 := instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                                                     exact fun (q1 : Probe) => have q128 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Grain G) (q5 : Plot q4) => have q126 := (fun (q7 : Probe)
                                                                       (q8 : Obj.El (Arr q7.obj q2.obj)) (q9 : Obj.El q7.obj → Grain G) (q10 : Plot q9) => have q11 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                       (Option Unit))) Transfer.Prog.empty q7 :); have q17 := (fun (q15 : Obj.El q7.obj) => @HFinset.pred._proof_1 q13 ((q4 (ieval q8 q15)).points) :); have q18 := (Plot.app
                                                                       (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q19 := (Plot.app (@legal_points G q7) (Plot.app (Plot.asLegal q5 q7) q18) :);
                                                                       have q20 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q12 q14 q7) q19 :); have q22 := (@Transfer.Prog.plot_push _ _ q21 _ _ (fun i =>
                                                                       HFinset.pred (q4 (ieval q8 i)).points) (@legal_auto _ _ _ q12 q14 q7) (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q20) :); have q24 := (@Transfer.Prog.plot_push _ _
                                                                       (fun ρ => Type) _ _ (fun i => index (q4 (ieval q8 i))) q11 (Transfer.Prog.plot_readType _ q23 q22) :); have q26 := (fun (q25 : Obj.El q7.obj) =>
                                                                       @HFinset.pred._proof_1 q13 ((q9 q25).points) :); have q27 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 (@Transfer.Prog.plot_push q7 _ _ _ _ _
                                                                       (@legal_auto _ _ _ q12 q14 q7) (@Plot.app q7 _ _ q6 q6 _ _ _ (@legal_points G q7) _ q10)) :); have q28 := (@Transfer.Prog.plot_push _ _ q21 _ _ (fun i => HFinset.pred
                                                                       (q9 i).points) (@legal_auto _ _ _ q12 q14 q7) q27 :); have q29 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => index (q9 i)) q24
                                                                       (Transfer.Prog.plot_readType _ q23 q28) :); have q30 := (Transfer.Prog.plot_readType _ (fun ρ => ρ.1.2 × ρ.2) q29 :); have q31 := (@Plot.app _ _ _ _ _ _ _ _
                                                                       (@legal_image G q7) (fun i => ProdObj (index (q4 (ieval q8 i))) (index (q9 i))) q30 :); have q34 := (fun (q32 : Obj.El q7.obj) => @Scale.instSmallProdObj _ _ _
                                                                       (@instSmallIndex G (q4 (ieval q8 q32))) (@instSmallIndex G (q9 q32)) :); have q35 := (@Plot.app _ _ _ _ _ _ _ _ q31 q34 (@plot_proof q7 _ q34) :); have q38 := (fun
                                                                       (q36 : Obj.El q7.obj) => @instNonemptyElProdObjIndex G (q4 (ieval q8 q36)) (q9 q36) :); have q39 := (@Plot.app _ _ _ _ _ _ _ _ q35 q38 (@plot_proof q7 _ q38) :);
                                                                       have q81 := (fun (q40 : Probe) (q41 : Obj.El (Arr q40.obj q7.obj)) (q42 : (j : Obj.El q40.obj) → Obj.El (ProdObj (index (q4 (ieval q8 (ieval q41 j)))) (index (q9
                                                                       (ieval q41 j))))) (q43 : Plot q42) => have q46 := (fun (q44 : Obj.El q40.obj) => @instAddHy._proof_1 ℝ Real.instAdd (weight (q4 (ieval q8 (ieval q41 q44))) (ifst
                                                                       (q42 q44))) (weight (q9 (ieval q41 q44)) (isnd (q42 q44))) :); have q47 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q40 :);
                                                                       have q50 := (fun (q48 : Obj.El q40.obj) => @ival._proof_1 q13 (HFinset.pred (q4 (ieval q8 (ieval q41 q48))).points) (ifst (q42 q48)) :); have q53 := (fun
                                                                       (q51 : Obj.El q40.obj) => @HFinset.pred._proof_1 q13 ((q4 (ieval q8 (ieval q41 q51))).points) :); have q54 := (Plot.app (@legal_ieval_const q40.obj q7.obj q41 q40)
                                                                       (plot_id q40) :); have q55 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q40) q54 :); have q56 := (Plot.app (@legal_points G q40) (Plot.app
                                                                       (Plot.asLegal q5 q40) q55) :); have q57 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q12 q14 q40) q56 :);
                                                                       have q58 := (@Transfer.Prog.plot_push _ _ q21 _ _ (fun i => HFinset.pred (q4 (ieval q8 (ieval q41 i))).points) (@legal_auto _ _ _ q12 q14 q40)
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q53 q57) :); have q61 := (fun (q59 : Obj.El q40.obj) => @ifst._proof_1 (index (q4 (ieval q8 (ieval q41 q59)))) (index (q9
                                                                       (ieval q41 q59))) (q42 q59) :); have q62 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => index (q4 (ieval q8 (ieval q41 i)))) q47
                                                                       (@Transfer.Prog.plot_readType q40 _ q23 _ q58) :); have q65 := (fun (q63 : Obj.El q40.obj) => @HFinset.pred._proof_1 q13 ((q9 (ieval q41 q63)).points) :);
                                                                       have q66 := (Plot.app (@legal_points G q40) (Plot.app (Plot.asLegal q10 q40) q54) :); have q67 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2)
                                                                       (@legal_auto _ _ _ q12 q14 q40) q66 :); have q68 := (@Transfer.Prog.plot_push _ _ q21 _ _ (fun i => HFinset.pred (q9 (ieval q41 i)).points)
                                                                       (@legal_auto _ _ _ q12 q14 q40) (@Transfer.Prog.plot_read _ _ _ _ _ _ q65 q67) :); have q69 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => index (q9
                                                                       (ieval q41 i))) q62 (Transfer.Prog.plot_readType _ q23 q68) :); have q70 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q69 q43 :);
                                                                       have q71 := (@Transfer.Prog.plot_push _ _ q23 (fun i => ISub (HFinset.pred (q4 (ieval q8 (ieval q41 i))).points)) _ (fun i => ifst (q42 i)) q58
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q61 q70) :); have q72 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => weight (q4 (ieval q8 (ieval q41 i))) (ifst
                                                                       (q42 i))) q47 (@Transfer.Prog.plot_read _ _ _ _ _ _ q50 q71) :); have q75 := (fun (q73 : Obj.El q40.obj) => @ival._proof_1 q13 (HFinset.pred (q9 (ieval q41 q73)).points)
                                                                       (isnd (q42 q73)) :); have q78 := (fun (q76 : Obj.El q40.obj) => @isnd._proof_1 (index (q4 (ieval q8 (ieval q41 q76)))) (index (q9 (ieval q41 q76))) (q42 q76) :);
                                                                       have q79 := (@Transfer.Prog.plot_push _ _ q23 (fun i => ISub (HFinset.pred (q9 (ieval q41 i)).points)) _ (fun i => isnd (q42 i)) q68
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q78 q70) :); have q80 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => weight (q9 (ieval q41 i)) (isnd (q42 i))) q72
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q75 q79) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q46 q80 :) :); have q82 := (@plot_fun q7 (fun i => Obj.El (ProdObj (index (q4
                                                                       (ieval q8 i))) (index (q9 i)))) (fun i x => Obj.El q13) q6 q6 (fun i => instLawElInternalSpaceDyn (ProdObj (index (q4 (ieval q8 i))) (index (q9 i)))) (fun i x =>
                                                                       instLawElInternalSpaceDyn q13) (fun i p => weight (q4 (ieval q8 i)) (ifst p) + weight (q9 i) (isnd p)) q81 :); have q87 := (fun (q83 : Obj.El q7.obj) => fun
                                                                       (q84 : Obj.El (ProdObj (index (q4 (ieval q8 q83))) (index (q9 q83)))) => Scale.Mod.add (@weight_mod G (q4 (ieval q8 q83)) (ifst q84)) (@weight_mod G (q9 q83)
                                                                       (isnd q84)) :); have q88 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q39 q82) q87 (@plot_proof q7 _ q87) :);
                                                                       have q124 : (∀ (q89 : Obj.El q7.obj) (q90 : Probe), Plot fun (i : Obj.El q90.obj) (p : Obj.El (ProdObj (index (q4 (ieval q8 q89))) (index (q9 q89)))) => weight (q4
                                                                         (ieval q8 q89)) (ifst p) + weight (q9 q89) (isnd p)) := (fun (q89 : Obj.El q7.obj) => let q94 := (q4 (ieval q8 q89) :); let q95 := (index q94 :);
                                                                       let q96 := (ProdObj q95 (index (q9 q89)) :); let q103 := (HFinset.pred q94.points :); (fun (q90 : Probe) => have q121 := (fun (q91 : Probe) (q92 : Obj.El
                                                                       (Arr q91.obj q90.obj)) (q93 : Obj.El q91.obj → Obj.El q96) (q97 : Plot q93) => have q100 := (fun (q98 : Obj.El q91.obj) => @instAddHy._proof_1 ℝ Real.instAdd (weight q94
                                                                       (ifst (q93 q98))) (weight (q9 q89) (isnd (q93 q98))) :); have q101 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q91 :);
                                                                       have q104 := (fun (q102 : Obj.El q91.obj) => @ival._proof_1 q13 q103 (ifst (q93 q102)) :); have q105 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q21))))
                                                                       (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q21 (IPred q13) q14 q103) q91 :); have q107 := (fun (q106 : Obj.El q91.obj) => @ifst._proof_1 q95 (index (q9 q89))
                                                                       (q93 q106) :); have q109 := (@legal_auto _ _ _ q108 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q95) (index (q9 q89))) q91 :); have q110 := (Transfer.Prog.plot_push _
                                                                       (fun ρ => ρ.1.2 × ρ.2) q109 q97 :); have q111 := (@Transfer.Prog.plot_push _ _ q23 (fun i => ISub q103) _ (fun i => ifst (q93 i)) q105
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q107 q110) :); have q112 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => weight q94 (ifst (q93 i))) q101
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q104 q111) :); have q115 := (fun (q113 : Obj.El q91.obj) => @ival._proof_1 q13 (HFinset.pred (q9 q89).points) (isnd (q93 q113)) :);
                                                                       have q116 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q21)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q21 (IPred q13) q14 (HFinset.pred
                                                                       (q9 q89).points)) q91 :); have q118 := (fun (q117 : Obj.El q91.obj) => @isnd._proof_1 q95 (index (q9 q89)) (q93 q117) :); have q119 := (@Transfer.Prog.plot_push _ _ q23
                                                                       (fun i => ISub (HFinset.pred (q9 q89).points)) _ (fun i => isnd (q93 i)) q116 (@Transfer.Prog.plot_read _ _ _ _ _ _ q118 q110) :);
                                                                       have q120 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => weight (q9 q89) (isnd (q93 i))) q112 (@Transfer.Prog.plot_read _ _ _ _ _ _ q115 q119) :);
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q100 q120 :) :); (@plot_fun q90 (fun i => Obj.El q96) (fun i x => Obj.El q13) q6 q6 (fun i => instLawElInternalSpaceDyn q96)
                                                                       (fun i x => instLawElInternalSpaceDyn q13) (fun i p => weight q94 (ifst p) + weight (q9 q89) (isnd p)) q121 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q88 q124
                                                                       (@plot_proof q7 _ q124) :) :); (@plot_fun q2 (fun i => Grain G) (fun i x => Grain G) q6 q6 (fun i => instLawInternalSpaceDyn) (fun i x => instLawInternalSpaceDyn)
                                                                       (fun i t => q4 i + t) q126 :) :); (@plot_fun q1 (fun i => Grain G) (fun i x => Grain G → Grain G) q6 (Space.hom q6 q6) (fun i => instLawInternalSpaceDyn) (fun i x =>
                                                                                                            instLawForallHom) (fun i s t => s + t) q128 :))

@[simp] theorem mem_add : x ∈ s+t ↔ ∃ a ∈ s, ∃ b ∈ t, a+b = x := by
  refine mem_image.trans ⟨fun ⟨p,e⟩ => ⟨_,weight_mem _,_,weight_mem _,e⟩, ?_⟩
  rintro ⟨a,h,b,k,rfl⟩
  obtain ⟨i,rfl⟩ := exists_weight_eq h
  obtain ⟨j,rfl⟩ := exists_weight_eq k
  exact ⟨ipair i j,by simp⟩

theorem add_mem (hx : x ∈ s) (hy : y ∈ t) : x+y ∈ s+t :=
  mem_add.mpr ⟨_,hx,_,hy,rfl⟩

/-- Least weight ≥ x if exists (else junk). -/
def ceil (s : Grain G) (x : ℝˢ) : ℝˢ :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × Finset ℝ) (fun ρ => ℝ) (fun ρ => low ({x ∈ (delta% ρ.2) | (delta% (delta% ρ.1).2) ≤ x})) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => Finset ℝ) (HFinset (fixed ℝ))
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (delta% s.1)) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Finset ℝ) (q3 : Rep q1 s.points q2) => have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 x q4) => have q6 := (Transfer.Prog.models_push _
         (fun ρ => ℝ) (fixed ℝ) _ x _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) _ s.points _ q2 q6 q3 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ)
         (fun ρ => low ({x ∈ ρ.2 | ρ.1.2 ≤ x})) _ (fixed ℝ) _ q7 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q9 :) :);
         (Transfer.dischargeFixed _ _ (HFinset (fixed ℝ)) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q11 :)
       exact Transfer.doneClose _ _ q13))

set_option maxHeartbeats 4000000 in
theorem ceil_spec (h : x ≤ s.hi) :
    s.ceil x ∈ s ∧ x ≤ s.ceil x ∧ ∀ y ∈ s, x ≤ y → s.ceil x ≤ y := by
  obtain ⟨a,ha,b⟩ : ∃ a ∈ s, x ≤ a := ⟨_,s.hi_mem,h⟩
  (suffices q0 : ∀ (capture : Finset ℝ), ∀ a ∈ capture, ∀ {x : ℝ}, x ≤ a → low ({x_1 ∈ capture | x ≤ x_1}) ∈ capture ∧ x ≤ low ({x_1 ∈ capture | x ≤ x_1}) ∧ ∀ y ∈ capture, x ≤ y → low ({x_1 ∈ capture | x ≤ x_1}) ≤ y from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q5 := HFinset q4
      have q33 := fun (q21 : ShelfModel.Stage) => have q31 := (fun (q22 : ShelfModel.Sample → Finset ℝ) (q23 : Rep q21 s.points q22) => have q29 := (fun (q24 : ShelfModel.Sample → ℝ) (q25 : Rep q21 x q24) =>
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q24 (@Transfer.Prog.models_empty q21) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ q22 q26 q23 :);
        have q28 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => low ({x ∈ ρ.2 | ρ.1.2 ≤ x})) _ q4 _ q27 (@Transfer.tr_std q21 Type ℝ) :); (Transfer.doneBase q21 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q21 Type ℝ) q29 :) :); (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q21 _ _ _ _ (@Transfer.Prog.models_push q21 (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q21)
                                                    (@Transfer.tr_std q21 Type ℝ))) q31 :)
      have q72 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :); have q70 := (fun
        (q2 : ShelfModel.Sample → Finset ℝ) (q3 : Rep q1 s.points q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q5 _ s.points _ q2 q8 q3 :); have q68 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 a q6) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q4 _ a _ q6 q9 q7 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q10 :); have q67 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), q6
        (q12.run i) ∈ q2 (q12.run i)) => have q65 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q12.stage x q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q14 (@Transfer.Prog.models_empty q12.stage) q15 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q6 (q12.run i)) q16 (Rep.reidx q7 q12) :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q64 := (fun (q19 : Reidx q12.stage)
        (q20 : ∀ (i : ShelfModel.Sample), q14 (q19.run i) ≤ q6 (q12.run (q19.run i))) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q14 (q19.run i)) (@Transfer.Prog.models_empty q19.stage)
        (Rep.reidx q15 q19) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ (fun i => q2 (q12.run (q19.run i))) q34 (Rep.reidx (Rep.reidx q3 q12) q19) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q33) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage Type ℝ) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q5 _ s.points _ (fun i => q2 (q12.run (q19.run i))) q37 (Rep.reidx (Rep.reidx q3 q12) q19) :); have q39 := (@Transfer.Prog.models_push q19.stage
        ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q4) s.points) (ceil s x) (fun i => ⟨⟨PUnit.unit, ℝ⟩, q2 (q12.run (q19.run i))⟩) (fun i => low ({x ∈ q2 (q12.run (q19.run i)) | q14 (q19.run i) ≤ x})) q38 q36 :);
        have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q39 :); have q56 := (fun (q41 : Obj.El q4) (q42 : Reidx q19.stage) (q43 : ShelfModel.Sample → ℝ) (q44 : Rep q42.stage q41 q43) =>
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage Type ℝ) :); have q46 := (Transfer.Prog.models_push _
        (fun ρ => Finset ρ.2) q5 _ s.points _ (fun i => q2 (q12.run (q19.run (q42.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q19) q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q4 _ q41 _ q43 q46 q44 :);
        have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q14 (q19.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx
        (Rep.reidx q15 q19) q42) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q41 _ q43 q49 q44 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ (ceil s x) _ (fun i => low ({x ∈ q2 (q12.run (q19.run (q42.run i))) | q14 (q19.run (q42.run i)) ≤ x})) (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q4 (Transfer.doneClose _ _ q33) _
        (@Transfer.Prog.models_push _ _ _ q5 _ s.points _ _ q49 (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q19) q42))) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q41 _ q43 q52 q44 :);
        have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q53 :); (Transfer.tr_arrow _ _ _ _ q48 (Transfer.tr_arrow _ _ _ _ q51 q54) :) :); have q57 := (Transfer.tr_all _ _ (fun y => y ∈ s → x ≤ y → ceil s x ≤ y)
        (fun i y => y ∈ q2 (q12.run (q19.run i)) → q14 (q19.run i) ≤ y → low ({x ∈ q2 (q12.run (q19.run i)) | q14 (q19.run i) ≤ x}) ≤ y) (@Transfer.tr_std q19.stage Type ℝ) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
        (ceil s x) _ (fun i => low ({x ∈ q2 (q12.run (q19.run i)) | q14 (q19.run i) ≤ x})) q34 q36 :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q58 :); have q60 := (Transfer.tr_and _ _ _ _ q40
        (Transfer.tr_and _ _ _ _ q59 q57) :); have q62 := (fun (q61 : ShelfModel.Sample) => q0 _ _ (q13 (q19.run q61)) (q20 q61) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q60 q62) :) :);
        (Transfer.dischargeProof _ _ _ b _ q18 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℝ) q65 :) :); (Transfer.dischargeProof _ _ _ ha _ q11 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q68 :) :); (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                   (@Transfer.tr_std q1 Type ℝ))) q70 :)
      exact Transfer.doneClose _ _ q72); clear x ceil_spec h a ha b; intro capture a ha x b)
  rw [low,dif_pos ⟨_,Finset.mem_filter.mpr ⟨ha,b⟩⟩]
  rw [← and_assoc]
  exact ⟨Finset.mem_filter.mp (Finset.min'_mem ..),
    fun _ hy c => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy,c⟩)⟩

theorem ceil_mem (h : x ≤ s.hi) : s.ceil x ∈ s := (ceil_spec h).1
theorem le_ceil (h : x ≤ s.hi) : x ≤ s.ceil x := (ceil_spec h).2.1
theorem ceil_le (hy : y ∈ s) (h : x ≤ y) : s.ceil x ≤ y :=
  (ceil_spec (h.trans (le_hi hy))).2.2 _ hy h
theorem ceil_of_mem (h : x ∈ s) : s.ceil x = x :=
  le_antisymm (ceil_le h le_rfl) (le_ceil (le_hi h))

end Grain
end OAI.NumberTheory.RankCircuits.NSA
