-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Course
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Visa

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {A B : z.localMat p} {r q : z.Pen p}
variable {a b : Mode}

/-- Local matrix action. -/
def carry (s p a b) (A : z.localMat p) :=
  z.sail s s p a b (z.poem s A)

set_option maxRecDepth 100000 in
theorem legal_carry : Legal z.carry := by unfold carry; (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1 qi2
                                                                  let q6 := internalSpace Dyn
                                                                  let q22 := z.toParams
                                                                  let q38 := fun (ρ : PUnit.{1}) => StationField
                                                                  let q41 := q22.toSettings
                                                                  let q46 := fun (ρ : (_ : (_ : (_ : Sigma q38) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                                  let q54 := (Chassis.H z.toChassis).zoneSpace
                                                                  let q57 := Space.hom q6 q54
                                                                  let q60 := Space.hom q6 q57
                                                                  let q63 := Space.hom q6 q60
                                                                  exact fun (q1 : Probe) => have q65 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : NSA.Plot q4) => have q62 := (fun
                                                                    (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : NSA.Plot q9) => have q59 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                    (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → Mode) (q14 : NSA.Plot q13) => have q56 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj))
                                                                    (q17 : NSA.Obj.El q15.obj → Mode) (q18 : NSA.Plot q17) => have q53 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q15.obj))
                                                                    (q21 : (j : NSA.Obj.El q19.obj) → NSA.Obj.El (localMat q22 (q9 (ieval q12 (ieval q16 (ieval q20 j)))))) (q23 : NSA.Plot q21) => have q24 := (Plot.app
                                                                    (@legal_ieval_const q19.obj q15.obj q20 q19) (plot_id q19) :); have q25 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q19) q24 :); have q26 := (Plot.app
                                                                    (@legal_ieval_const q11.obj q7.obj q12 q19) q25 :); have q27 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q19) q26 :); have q28 := (Plot.app
                                                                    (@legal_sail qi1 _ qi2 q19) (Plot.app (Plot.asLegal q5 q19) q27) :); have q29 := (Plot.app q28 (Plot.app (Plot.asLegal q5 q19) q27) :); have q30 := (Plot.app q29 (Plot.app
                                                                    (Plot.asLegal q10 q19) q26) :); have q31 := (Plot.app q30 (Plot.app (Plot.asLegal q14 q19) q25) :); have q32 := (Plot.app q31 (Plot.app (Plot.asLegal q18 q19) q24) :);
                                                                    have q35 := (fun (q33 : NSA.Obj.El q19.obj) => @poem._proof_3 qi1 q22 (q9 (ieval q12 (ieval q16 (ieval q20 q33)))) (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 q33)))))
                                                                    (q21 q33) :); have q37 := (fun (q36 : NSA.Obj.El q19.obj) => Note._proof_3 q22 :); have q39 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q38))))
                                                                    (Transfer.Prog.push PUnit.{1} q38 (fixed StationField) Transfer.Prog.empty q22.k) q19 :); have q40 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q39 (Plot.app
                                                                    (Plot.asLegal q10 q19) q26) :); have q42 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) q41.n q19 :); have q43 := (@legal_auto _ _ _ (instAllLegalEl
                                                                    (fixed ℝ)) q41.bar q19 :); have q44 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q40 q42) q43 :); have q45 := (@legal_auto _ _ _
                                                                    (@instAllLegalEl _) (maps q22) q19 :); have q47 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q41.L q19 :); have q48 := (Transfer.Prog.plot_push _
                                                                    (fun ρ => Type) (Transfer.Prog.plot_push _ q46 q44 q45) q47 :); have q49 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => Finite ρ.2) _ _ q37 q48 :);
                                                                    have q50 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q49 (Plot.app (Plot.asLegal q5 q19) q27) :); have q51 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                    FinEmb ρ.1.1.1.1.1.1.1.2.K ρ.1.1.1.1.1.1.2 → Gal(ρ.1.1.1.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.1.1.2.K) q50 q23 :); (@Plot.app _ _ _ _ _ _ _ _ q32 (fun i =>
                                                                    poem q22 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 i))))) (q21 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q51) :) :); (@plot_fun q15 (fun i => NSA.Obj.El
                                                                    (localMat q22 (q9 (ieval q12 (ieval q16 i))))) (fun i x => Hom (Stage.obj (hull z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q13
                                                                    (ieval q16 i)))) (Stage.obj (hull z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q17 i)))) q6 q54 (fun i => instLawElInternalSpaceDyn
                                                                    (localMat q22 (q9 (ieval q12 (ieval q16 i))))) (fun i x => Hom.instLawZoneSpace) (fun i A => sail z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q4 (ieval q8 (ieval q12
                                                                    (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)) (q17 i) (poem q22 (q4 (ieval q8 (ieval q12 (ieval q16 i)))) A)) q53 :) :); (@plot_fun q11 (fun i =>
                                                                    Mode) (fun i x => NSA.Obj.El (localMat q22 (q9 (ieval q12 i))) → Hom (Stage.obj (hull z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i))) (Stage.obj (hull z (q4
                                                                    (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) x))) q6 q57 (fun i => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => instLawForallHom) (fun i b A => sail z (q4 (ieval q8
                                                                    (ieval q12 i))) (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) b (poem q22 (q4 (ieval q8 (ieval q12 i))) A)) q56 :) :); (@plot_fun q7 (fun i => Mode) (fun i x =>
                                                                    (b : Mode) → NSA.Obj.El (localMat q22 (q9 i)) → Hom (Stage.obj (hull z (q4 (ieval q8 i)) (q9 i) x)) (Stage.obj (hull z (q4 (ieval q8 i)) (q9 i) b))) q6 q60 (fun i =>
                                                                    instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => instLawForallHom) (fun i a b A => sail z (q4 (ieval q8 i)) (q4 (ieval q8 i)) (q9 i) a b (poem q22 (q4
                                                                    (ieval q8 i)) A)) q59 :) :); (@plot_fun q2 (fun i => HPrime) (fun i x => (a b : Mode) → NSA.Obj.El (localMat q22 x) → Hom (Stage.obj (hull z (q4 i) x a)) (Stage.obj (hull z
                                                                    (q4 i) x b))) q6 q63 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p a b A => sail z (q4 i) (q4 i) p a b (poem q22 (q4 i) A)) q62 :) :);
                                                                    (@plot_fun q1 (fun i => Slot) (fun i x => (p : HPrime) → (a b : Mode) → NSA.Obj.El (localMat q22 p) → Hom (Stage.obj (hull z x p a)) (Stage.obj (hull z x p b))) q6
                                                                       (Space.hom q6 q63) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s p a b A => sail z s s p a b (poem q22 s A)) q65 :))
variable (hp : z.Has p) (hs : z.Live s)
variable (ha : z.Valid a) (hb : z.Valid b)

include hp hs ha hb

lemma cruise_note (n : z.Note s r A) (h : r.Sends (z.berth s a) (z.berth s b)) :
    z.Cruise (z.carry s p a b A) r := by
  have e := (z.note_poem s A).agree n
  refine (z.plot_sail hp hs hs ha hb ?_).congr ((e _).to (z.ghost_stern ..))
  intro c x m
  have := (((e _).to (z.ghost_le ..)) m).add (h m)
  rwa [Rod.sub_hit,sub_add_cancel] at this

lemma cruise_visa (h : z.Visa s a b A) (n : z.Note s r A) :
    z.Cruise (z.carry s p a b A) r := z.cruise_note hp hs ha hb n (h.sends n)

lemma cruise_poem (h : z.Visa s a b A) :
    z.Cruise (z.carry s p a b A) (z.poem s A) :=
  z.cruise_visa hp hs ha hb h (z.note_poem s A)

lemma cruise_one (h : z.Visa (p := p) s a b 1) :
    z.Cruise (z.carry s p a b 1) 1 :=
  z.cruise_visa hp hs ha hb h (z.note_one s)

omit hb in
lemma carry_one : z.carry s p a a 1 = Hom.id _ :=
  (z.cruise_one hp hs ha ha (z.visa_one le_rfl le_rfl)).eq (z.model_hull hp hs ha).idPlot rfl

lemma carry_add (h : z.Visa s a b A) (k : z.Visa s a b B) :
    z.carry s p a b (A+B) = z.carry s p a b A + z.carry s p a b B :=
  (z.cruise_visa hp hs ha hb (h.add k) ((z.note_poem s A).add (z.note_poem s B))).eq
    ((z.cruise_poem hp hs ha hb h).add (z.cruise_poem hp hs ha hb k)) rfl

lemma carry_mul {d} (hd : z.Valid d) (h : z.Visa s b d A) (k : z.Visa s a b B) :
    z.carry s p a d (A*B) = (z.carry s p b d A).comp (z.carry s p a b B) :=
  (z.cruise_visa hp hs ha hd (h.mul k) ((z.note_poem s A).mul (z.note_poem s B))).eq
    ((z.cruise_poem hp hs hb hd h).comp (z.cruise_poem hp hs ha hb k)) rfl

lemma clipHull_carry (l : t ≤ s) (h : z.Visa s a b A) :
    (z.clipHull s t p b).comp (z.carry s p a b A) =
      (z.carry t p a b A).comp (z.clipHull s t p a) :=
  ((z.plot_clipHull hp hs hb l).comp (z.cruise_poem hp hs ha hb h)).eq
    ((z.cruise_visa hp (hs.mono l) ha hb (h.mono l) ((z.note_poem s A).mono l)).comp
      (z.plot_clipHull hp hs ha l)) (by simp)

omit hp hs ha hb
variable {M : z.mat}

abbrev upright (s p a b) (M : z.mat) :=
  z.carry s p a b (z.vertical p M)

/-- Power action. -/
abbrev rowPower (s p a) (e : ℕˢ) := z.upright s p a a (z.powMat p e)

section
/-- Vertical action (double). -/
def upright₂ (s p) (M : z.mat) := z.sail₂ s s p (z.nib M)

set_option maxRecDepth 100000 in
theorem legal_upright₂ : Legal z.upright₂ := by unfold upright₂; (set_option backward.isDefEq.respectTransparency false in
                                                                           rename_i qi1 qi2
                                                                           let q6 := internalSpace Dyn
                                                                           let q14 := z.toParams
                                                                           let q15 := mat q14
                                                                           let q27 := fun (ρ : PUnit.{1}) => StationField
                                                                           let q30 := q14.toSettings
                                                                           let q35 := fun (ρ : (_ : (_ : (_ : Sigma q27) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                                           let q42 := (Chassis.H z.toChassis).zoneSpace
                                                                           let q45 := Space.hom q6 q42
                                                                           exact fun (q1 : Probe) => have q47 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : NSA.Plot q4) => have q44 := (fun
                                                                             (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : NSA.Plot q9) => have q41 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                             (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El q15) (q16 : NSA.Plot q13) => have q17 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11)
                                                                             (plot_id q11) :); have q18 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q17 :); have q19 := (Plot.app (@legal_sail₂ qi1 _ qi2 q11) (Plot.app
                                                                             (Plot.asLegal q5 q11) q18) :); have q20 := (Plot.app q19 (Plot.app (Plot.asLegal q5 q11) q18) :); have q21 := (Plot.app q20 (Plot.app
                                                                             (Plot.asLegal q10 q11) q17) :); have q24 := (fun (q22 : NSA.Obj.El q11.obj) => @nib._proof_3 qi1 q14 (q9 (ieval q12 q22)) (q13 q22) :); have q26 := (fun
                                                                             (q25 : NSA.Obj.El q11.obj) => nib._proof_2 q14 :); have q28 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q27)))) (Transfer.Prog.push PUnit.{1} q27
                                                                             (fixed StationField) Transfer.Prog.empty q14.k) q11 :); have q29 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q28 (Plot.app (Plot.asLegal q10 q11) q17) :);
                                                                             have q31 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) q30.n q11 :); have q32 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) q30.bar q11 :);
                                                                             have q33 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q29 q31) q32 :); have q34 := (@legal_auto _ _ _ (@instAllLegalEl _)
                                                                             (maps q14) q11 :); have q36 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q30.L q11 :); have q37 := (Transfer.Prog.plot_push _ (fun ρ => Type)
                                                                             (Transfer.Prog.plot_push _ q35 q33 q34) q36 :); have q38 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => Finite ρ.2) _ _ q26 q37 :);
                                                                             have q39 := (Transfer.Prog.plot_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.1.1.2.K) q38 q16 :); (@Plot.app _ _ _ _ _ _ _ _ q21 (fun i => nib q14 (q13 i))
                                                                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q39) :) :); (@plot_fun q7 (fun i => NSA.Obj.El q15) (fun i x => Hom (Stage.obj (hull₂ z (q4 (ieval q8 i)) (q9 i)))
                                                                             (Stage.obj (hull₂ z (q4 (ieval q8 i)) (q9 i)))) q6 q42 (fun i => instLawElInternalSpaceDyn q15) (fun i x => Hom.instLawZoneSpace) (fun i M => sail₂ z (q4
                                                                             (ieval q8 i)) (q4 (ieval q8 i)) (q9 i) (nib q14 M)) q41 :) :); (@plot_fun q2 (fun i => HPrime) (fun i x => NSA.Obj.El q15 → Hom (Stage.obj (hull₂ z (q4 i) x))
                                                                             (Stage.obj (hull₂ z (q4 i) x))) q6 q45 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p M => sail₂ z (q4 i) (q4 i) p
                                                                             (nib q14 M)) q44 :) :); (@plot_fun q1 (fun i => Slot) (fun i x => (p : HPrime) → NSA.Obj.El q15 → Hom (Stage.obj (hull₂ z x p)) (Stage.obj (hull₂ z x p))) q6
                                                                                                        (Space.hom q6 q45) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s p M => sail₂ z s s p
                                                                                                        (nib q14 M)) q47 :))

set_option maxHeartbeats 4000000 in
lemma nib_berth (h : z.OK M) (s a) : (z.nib (p := p) M).Sends (z.berth s a) (z.berth s a) := by
  rw [← Rod.pull_iff]
  (suffices q0 : ∀ (fld : StationField) (kit : Kit fld.K) (L : Type) (n : ℕ), 0 < n → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L) (he : Nonempty L)
     (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} {M : Matrix L L fld.K}, Integral M → ∀ (s : Stamp) (a : Gauge) (capture : Finite L), let a₀ := maps p; let this := hl; let this := hf; let this := Fintype.ofFinite L;
     let this := he; Atlas.landLe (Atlas.berth (maps p) s a) (Atlas.Rod.pull (Atlas.nib (maps p) M) (Atlas.berth (maps p) s a)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q4 := fixed StationField
      let q5 := z.toParams
      let q6 := q5.k
      let q16 := GermKit.U.standard Type
      let q17 := q5.L
      let q55 := atlases q5
      let q56 := maps q5
      let q68 := atlas q5 p
      let q108 := parcel q5 p q17
      let q109 : (soil q5 p) := berth q5 s a
      let q111 : (Pen q5 p) := nib q5 M
      have q173 := fun (q1 : ShelfModel.Stage) => have q171 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q6 q2) => have q169 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) = q2 (q7.run i)) =>
        have q167 := (fun (q9 : Reidx q7.stage) (q10 : (i : ShelfModel.Sample) → Kit (q2 (q7.run (q9.run i))).K) (q11 : Rep q9.stage q5.kit q10) => have q165 := (fun (q12 : Reidx q9.stage) (q13 : ∀ (i : ShelfModel.Sample), q10
        (q12.run i) = q10 (q12.run i)) => have q163 := (fun (q14 : ShelfModel.Sample → Type) (q15 : Rep q12.stage q17 q14) => have q161 := (fun (q18 : Reidx q12.stage) (q19 : ∀ (i : ShelfModel.Sample), q14 (q18.run i) = q14 (q18.run i)) =>
        have q33 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx q1 q4 _ _ q2 q3 q7) q9) q12) q18 :); have q159 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q18.stage q5.n q20) => have q157 := (fun
        (q22 : Reidx q18.stage) (q23 : ∀ (i : ShelfModel.Sample), q20 (q22.run i) = q20 (q22.run i)) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q22.stage)
        (@Transfer.tr_std q22.stage ℕ 0) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5.n _ (fun i => q20 (q22.run i)) q24 (@Rep.reidx _ _ _ _ q20 q21 q22) :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q25 :); have q155 := (fun (q27 : Reidx q22.stage) (q28 : ∀ (i : ShelfModel.Sample), 0 < q20 (q22.run (q27.run i))) => have q153 := (fun (q29 : ShelfModel.Sample → ℝ) (q30 : Rep q27.stage q5.bar q29) =>
        have q151 := (fun (q31 : Reidx q27.stage) (q32 : ∀ (i : ShelfModel.Sample), q29 (q31.run i) = q29 (q31.run i)) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx q33 q22) q27) q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ q6 _ (fun i => q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run i)))))))) (@Transfer.Prog.models_empty q31.stage) q34 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        IsTotallyComplex ρ.2.K) _ _ q35 :); have q39 := (Rep.reidx (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ q14 q15 q18) q22) q27) q31 :); have q149 := (fun (q37 : Reidx q31.stage)
        (q38 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run i))))))))).K) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q17 _ (fun i => q14
        (q18.run (q22.run (q27.run (q31.run (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q39 q37) :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q40 :); have q47 := (Rep.reidx
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q22) q27) q31) q37 :); have q147 := (fun (q42 : Reidx q37.stage) (q43 : ∀ (i : ShelfModel.Sample), Finite (q14 (q18.run (q22.run (q27.run (q31.run (q37.run
        (q42.run i)))))))) => have q145 := (fun (q44 : Reidx q42.stage) (q45 : ∀ (i : ShelfModel.Sample), Nonempty (q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run i))))))))) => have q46 := (Transfer.Prog.models_push _
        (fun ρ => StationField) q4 _ q5.k _ (fun i => q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run i))))))))))) (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q34 q37) q42) q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5.n _ (fun i => q20 (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run i))))))) q46
        (Rep.reidx (Rep.reidx q47 q42) q44) :); have q49 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q29 q30 q31) q37) q42) q44 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5.bar _
        (fun i => q29 (q31.run (q37.run (q42.run (q44.run i))))) q48 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q50 :); have q144 := (fun (q52 : Reidx q44.stage)
        (q53 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run i)))))))))))) p (q20 (q22.run (q27.run (q31.run (q37.run (q42.run
        (q44.run (q52.run i)))))))) (q29 (q31.run (q37.run (q42.run (q44.run (q52.run i))))))) (q54 : Rep q52.stage q56 q53) => have q61 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q34 q37) q42) q44) q52 :); have q142 := (fun (q57 : Reidx q52.stage) (q58 : ∀ (i : ShelfModel.Sample), q53 (q57.run i) = q53 (q57.run i)) => have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ q5.k _ (fun i => q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run i))))))))))))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q61 q57) :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5.n _ (fun i => q20 (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run i))))))))) q62 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q47 q42) q44) q52) q57) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5.bar _ (fun i => q29 (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run i))))))) q63 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q49 q52) q57) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q55 _ q56 _ (fun i => q53 (q57.run i)) q64 (@Rep.reidx _ q55 _ q56 q53 q54 q57) :);
        have q71 := (Rep.reidx (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ _ (Rep.reidx q39 q37) q42) q44) q52) q57 :); have q140 := (fun (q59 : ShelfModel.Sample → Nat.Primes) (q60 : Rep q57.stage p q59) =>
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q59 q65 q60 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 q5 p) _ q66 :); have q138 := (fun (q69 : Reidx q57.stage)
        (q70 : ∀ (i : ShelfModel.Sample), q53 (q57.run (q69.run i)) (q59 (q69.run i)) = q53 (q57.run (q69.run i)) (q59 (q69.run i))) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q17 _ (fun i => q14 (q18.run (q22.run
        (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run i))))))))))) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx q71 q69) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q17 _ (fun i => q14
        (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run i))))))))))) q72 (Rep.reidx q71 q69) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q6 _ (fun i => q2 (q7.run
        (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run i)))))))))))))) q73 (@Rep.reidx _ q4 _ _ _ (Rep.reidx q61 q57) q69) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q74 :); have q137 := (fun (q76 : Reidx q69.stage) (q77 : (i : ShelfModel.Sample) → Matrix (q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run
        (q76.run i)))))))))))) (q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run i)))))))))))) (q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run
        (q52.run (q57.run (q69.run (q76.run i))))))))))))))).K) (q78 : Rep q76.stage M q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q6 _ (fun i => q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run
        (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run i))))))))))))))) (@Transfer.Prog.models_empty q76.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q61 q57) q69) q76) :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q17 _ (fun i => q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run i)))))))))))) q79 (Rep.reidx
        (Rep.reidx q71 q69) q76) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q17 _ (fun i => q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run i)))))))))))) q80
        (Rep.reidx (Rep.reidx q71 q69) q76) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (NF.mat q6 q17 q17) _ M _ q77 q81 q78 :); have q83 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Integral ρ.2) _ _ q82 :); have q97 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q47 q42) q44) q52) q57) q69) q76 :); have q99 := (Rep.reidx (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q49 q52) q57) q69) q76 :); have q136 := (fun (q84 : Reidx q76.stage) (q85 : ∀ (i : ShelfModel.Sample), Integral (q77 (q84.run i))) => have q90 := (Transfer.tr_fact (IsHFinite q17) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q16 _ q17 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q16 _ _ _ (Rep.reidx (Rep.reidx q71 q69) q76) q84))) :); have q95 := (Rep.reidx (Rep.reidx
        (Rep.reidx q60 q69) q76) q84 :); have q101 := (Rep.reidx (@Rep.reidx _ q55 _ q56 _ (@Rep.reidx _ q55 _ q56 _ (@Rep.reidx _ q55 _ q56 q53 q54 q57) q69) q76) q84 :); have q134 := (fun (q86 : ShelfModel.Sample → Stamp)
        (q87 : Rep q84.stage s q86) => have q132 := (fun (q88 : ShelfModel.Sample → Gauge) (q89 : Rep q84.stage a q88) => have q130 := (fun (q91 : Reidx q84.stage) (q92 : ∀ (i : ShelfModel.Sample), Finite (q14 (q18.run (q22.run (q27.run
        (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))))))) => have q93 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (Rep.reidx q61 q57) q69) q76) q84) q91 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5.k _ (fun i => q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run
        (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))))))))) (@Transfer.Prog.models_empty q91.stage) q93 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q59 (q69.run (q76.run (q84.run
        (q91.run i))))) q94 (Rep.reidx q95 q91) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5.n _ (fun i => q20 (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run
        (q91.run i))))))))))))) q96 (Rep.reidx (Rep.reidx q97 q84) q91) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5.bar _ (fun i => q29 (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run
        (q84.run (q91.run i))))))))))) q98 (Rep.reidx (Rep.reidx q99 q84) q91) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q55 _ q56 _ (fun i => q53 (q57.run (q69.run (q76.run
        (q84.run (q91.run i)))))) q100 (Rep.reidx q101 q91) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q17 _ (fun i => q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run
        (q76.run (q84.run (q91.run i)))))))))))))) q102 (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ _ (Rep.reidx (Rep.reidx q71 q69) q76) q84) q91) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q5.L _ (fun i => q14
        (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i)))))))))))))) q102 (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ _ (Rep.reidx
        (Rep.reidx q71 q69) q76) q84) q91) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q86 (q91.run i)) q104 (Rep.reidx q87 q91) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Gauge)
        (fixed Gauge) _ a _ (fun i => q88 (q91.run i)) q105 (Rep.reidx q89 q91) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@berth._proof_1 qi1 q5 p s a) _ q106 :); have q110 := (@Transfer.Prog.models_push q91.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q108 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q16 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q55 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q6) p) q5.n) q5.bar) q56) q17) q109 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run
        (q84.run (q91.run i))))))))))))))))⟩, q59 (q69.run (q76.run (q84.run (q91.run i))))⟩, q20 (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))))⟩, q29 (q31.run
        (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))⟩, q53 (q57.run (q69.run (q76.run (q84.run (q91.run i)))))⟩, q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run
        (q57.run (q69.run (q76.run (q84.run (q91.run i)))))))))))))⟩) (fun i => Atlas.berth (q53 (q57.run (q69.run (q76.run (q84.run (q91.run i))))) (q59 (q69.run (q76.run (q84.run (q91.run i)))))) (q86 (q91.run i)) (q88
        (q91.run i))) q103 q107 :); have q112 := (@Transfer.Prog.models_assumeProof q91.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
        (fun ρ => Finite ρ.2) _ (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q16 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q55 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q6) p) q5.n) q5.bar) q56) q17) (nib._proof_2 q5) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run
        (q76.run (q84.run (q91.run i))))))))))))))))⟩, q59 (q69.run (q76.run (q84.run (q91.run i))))⟩, q20 (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))))⟩, q29
        (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))⟩, q53 (q57.run (q69.run (q76.run (q84.run (q91.run i)))))⟩, q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run
        (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i)))))))))))))⟩) q92 q104 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.1.1.2.K) (mat q5) _ M _ (fun i => q77 (q84.run (q91.run i))) q112
        (Rep.reidx (@Rep.reidx _ _ _ M q77 q78 q84) q91) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (@nib._proof_3 qi1 q5 p M) _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q17 _ (fun i => q14 (q18.run
        (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i)))))))))))))) q103 (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ _ (Rep.reidx (Rep.reidx q71 q69) q76) q84) q91) :);
        have q116 := (@Transfer.Prog.models_push q91.stage ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (rods q5 p q17 q17) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
        Type) q16 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q16 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q55 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q6) p) q5.n) q5.bar) q56) q17) q17) q111 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run
        (q76.run (q84.run (q91.run i))))))))))))))))⟩, q59 (q69.run (q76.run (q84.run (q91.run i))))⟩, q20 (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))))⟩, q29
        (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))⟩, q53 (q57.run (q69.run (q76.run (q84.run (q91.run i)))))⟩, q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run
        (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i)))))))))))))⟩, q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i)))))))))))))⟩) (fun
        (i : ShelfModel.Sample) => @Atlas.nib (q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))))))))) (q59 (q69.run (q76.run
        (q84.run (q91.run i))))) (q20 (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))))) (q29 (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run
        (q84.run (q91.run i))))))))))) (q53 (q57.run (q69.run (q76.run (q84.run (q91.run i))))) (q59 (q69.run (q76.run (q84.run (q91.run i)))))) (q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run
        (q76.run (q84.run (q91.run i)))))))))))))) (Fintype.ofFinite (q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))))))) (q77 (q84.run
        (q91.run i)))) q115 q114 :); have q117 := (@Transfer.Prog.models_push q91.stage
        ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2) q108 (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ =>
        Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (rods q5 p q17 q17) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
        (fun ρ => Type) q16 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q16 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q55 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q6) p) q5.n) q5.bar) q56) q17) q17) q111) q109 (fun (i : ShelfModel.Sample) => @Sigma.mk
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2
        (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))))))))⟩, q59 (q69.run (q76.run (q84.run (q91.run i))))⟩, q20 (q22.run (q27.run
        (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))))⟩, q29 (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))⟩, q53 (q57.run
        (q69.run (q76.run (q84.run (q91.run i)))))⟩, q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i)))))))))))))⟩, q14 (q18.run (q22.run (q27.run (q31.run (q37.run
        (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i)))))))))))))⟩) (@Atlas.nib (q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run
        (q84.run (q91.run i))))))))))))))))) (q59 (q69.run (q76.run (q84.run (q91.run i))))) (q20 (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))))) (q29 (q31.run
        (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))) (q53 (q57.run (q69.run (q76.run (q84.run (q91.run i))))) (q59 (q69.run (q76.run (q84.run (q91.run i)))))) (q14 (q18.run (q22.run (q27.run
        (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i)))))))))))))) (Fintype.ofFinite (q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run
        (q84.run (q91.run i))))))))))))))) (q77 (q84.run (q91.run i))))) (fun i => Atlas.berth (q53 (q57.run (q69.run (q76.run (q84.run (q91.run i))))) (q59 (q69.run (q76.run (q84.run (q91.run i)))))) (q86 (q91.run i)) (q88
        (q91.run i))) q116 q107 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@Rod.pull._proof_1 qi1 q5 p q17 q17 q111 q109) _ q117 :); have q119 := (@Transfer.Prog.models_push q91.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q108 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q108 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q16 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q55 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q6) p) q5.n) q5.bar) q56) q17) q109) (Rod.pull q111 q109) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run
        (q69.run (q76.run (q84.run (q91.run i))))))))))))))))⟩, q59 (q69.run (q76.run (q84.run (q91.run i))))⟩, q20 (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run
        (q91.run i))))))))))))⟩, q29 (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))⟩, q53 (q57.run (q69.run (q76.run (q84.run (q91.run i)))))⟩, q14 (q18.run (q22.run (q27.run (q31.run
        (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i)))))))))))))⟩, Atlas.berth (q53 (q57.run (q69.run (q76.run (q84.run (q91.run i))))) (q59 (q69.run (q76.run (q84.run (q91.run i)))))) (q86
        (q91.run i)) (q88 (q91.run i))⟩) (fun (i : ShelfModel.Sample) => @Atlas.Rod.pull (q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run
        (q91.run i))))))))))))))))) (q59 (q69.run (q76.run (q84.run (q91.run i))))) (q20 (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))))) (q29 (q31.run (q37.run
        (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))) (q53 (q57.run (q69.run (q76.run (q84.run (q91.run i))))) (q59 (q69.run (q76.run (q84.run (q91.run i)))))) (q14 (q18.run (q22.run (q27.run (q31.run
        (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i)))))))))))))) (q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run
        (q91.run i)))))))))))))) (@Atlas.nib (q2 (q7.run (q9.run (q12.run (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))))))))) (q59 (q69.run (q76.run
        (q84.run (q91.run i))))) (q20 (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))))) (q29 (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run
        (q84.run (q91.run i))))))))))) (q53 (q57.run (q69.run (q76.run (q84.run (q91.run i))))) (q59 (q69.run (q76.run (q84.run (q91.run i)))))) (q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run
        (q76.run (q84.run (q91.run i)))))))))))))) (Fintype.ofFinite (q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run i))))))))))))))) (q77 (q84.run (q91.run i))))
        (Atlas.berth (q53 (q57.run (q69.run (q76.run (q84.run (q91.run i))))) (q59 (q69.run (q76.run (q84.run (q91.run i)))))) (q86 (q91.run i)) (q88 (q91.run i)))) q110 q118 :); have q120 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Atlas.landLe ρ.1.2 ρ.2) _ _ q119 :); have q128 : (∀ (q121 : ShelfModel.Sample), let a₀ := q53 (q57.run (q69.run (q76.run (q84.run (q91.run q121))))) (q59 (q69.run (q76.run (q84.run (q91.run q121))))); let this := q38 (q42.run
                                               (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run q121)))))))); let this := q43 (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run q121)))))));
                                               let this := Fintype.ofFinite (q14 (q18.run (q22.run (q27.run (q31.run (q37.run (q42.run (q44.run (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run q121))))))))))))));
                                               let this := q45 (q52.run (q57.run (q69.run (q76.run (q84.run (q91.run q121)))))); Atlas.landLe (Atlas.berth (q53 (q57.run (q69.run (q76.run (q84.run (q91.run q121))))) (q59 (q69.run (q76.run
                                               (q84.run (q91.run q121)))))) (q86 (q91.run q121)) (q88 (q91.run q121))) (Atlas.Rod.pull (Atlas.nib (q53 (q57.run (q69.run (q76.run (q84.run (q91.run q121))))) (q59 (q69.run (q76.run (q84.run
                                               (q91.run q121)))))) (q77 (q84.run (q91.run q121)))) (Atlas.berth (q53 (q57.run (q69.run (q76.run (q84.run (q91.run q121))))) (q59 (q69.run (q76.run (q84.run (q91.run q121)))))) (q86
                                               (q91.run q121)) (q88 (q91.run q121))))) := (fun (q121 : ShelfModel.Sample) => let q122 := (q57.run (q69.run (q76.run (q84.run (q91.run q121)))) :); let q123 := (q52.run q122 :);
        let q124 := (q44.run q123 :); let q125 := (q42.run q124 :); let q126 := (q31.run (q37.run q125) :); (@q0 _ (q10 (q12.run (q18.run (q22.run (q27.run q126))))) _ _ (q28 q126) (q29 q126) (q38 q125) (q43 q124) (q45 q123) (q53 q122) (q59
        (q69.run (q76.run (q84.run (q91.run q121))))) _ (q85 (q91.run q121)) (q86 (q91.run q121)) (q88 (q91.run q121)) (q92 q121) :) :); (Transfer.doneBase q91.stage _ (Transfer.finish _ _ q120 q128) :) :); (Transfer.dischargeProof _ _ _
        (id (nib._proof_2 q5)) _ q90 q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84.stage Type Gauge) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84.stage Type Stamp) q134 :) :);
        (Transfer.dischargeProof _ _ _ h _ q83 q136 :) :); (Transfer.discharge _ _ (mat q5) _ _ q75 q137 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ q68 q68 _ _ q67 q67) q138 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q57.stage Type Nat.Primes) q140 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q55 _ q56 q56 q53 q53 q54 q54) q142 :) :); (Transfer.discharge _ _ q55 _ _ q51 q144 :) :);
        (Transfer.dischargeProof _ _ _ (@Settings.nonempty _) _ (@Transfer.tr_nonempty _ q17 _ (@Rep.reidx _ q16 _ _ _ (Rep.reidx q39 q37) q42)) q145 :) :); (Transfer.dischargeProof _ _ _ (@Settings.finite _) _ (Transfer.tr_fact
        (IsHFinite q17) _ q41) q147 :) :); (Transfer.dischargeProof _ _ _ (@Ambient.complex _) _ q36 q149 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q29 q29 q30 q30) q151 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q27.stage Type ℝ) q153 :) :); (Transfer.dischargeProof _ _ _ (@Settings.n_pos _) _ q26 q155 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q20 q20 q21 q21) q157 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℕ) q159 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q15 q15) q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage
        (Type 1) Type) q163 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q10 q10 q11 q11) q165 :) :); (Transfer.discharge _ _ (NF.kits q6) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q7))) q167 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q169 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q171 :)
      exact Transfer.doneClose _ _ q173); clear p M nib_berth h s a; intro fld kit L n hn bar _ _ _ maps p M h s a capture a₀ _ _ _ _); exact fun c => a₀.nib_le M h c _

include hp hs

lemma cruise_upright₂ (h : z.OK M) : z.Cruise₂ (z.upright₂ s p M) (z.nib M) :=
  z.plot_sail₂ hp hs hs (z.nib_berth h ..)

end
include hp hs ha

lemma cruise_upright (h : z.OK M) : z.Cruise (z.upright s p a a M) (z.nib M) :=
  z.cruise_note hp hs ha ha (z.note_nib ..) (z.nib_berth h ..)

lemma cruise_power (e) : z.Cruise (z.rowPower s p a e) (z.ballast e).pen := by
  rw [← z.nib_p]
  refine z.cruise_note hp hs ha ha (z.note_nib ..) ?_
  rw [z.nib_p,← Rod.send_iff]
  exact z.ballast_le_nat ..

end Boat
end OAI.NumberTheory.RankCircuits.Square
