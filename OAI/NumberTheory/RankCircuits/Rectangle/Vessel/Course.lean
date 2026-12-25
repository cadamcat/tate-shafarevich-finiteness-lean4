-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.SlotOrder
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Hull
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Plot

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
variable {s t : Slot} {a b : Mode}
variable {r : z.Pen p}

/-- Render double-slot arrow from pen. -/
def sail₂ (s t : Slot) (p : HPrime) (r : z.Pen p) :
    (z.hull₂ s p).obj ⟶ₕ (z.hull₂ t p).obj :=
  render (z.Live s ∧ z.Live t) _ _ _ _ _ _ r
    (fun st hp => ⟨(z.model_hull₂ hp st.1).fits,z.model_hull₂ hp st.2⟩)

set_option maxRecDepth 100000 in
lemma legal_sail₂ : Legal z.sail₂ := by unfold sail₂; (set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 qi2
                                                                let q6 := internalSpace Dyn
                                                                let q18 := z.toParams
                                                                let q20 := q18.toSettings
                                                                let q21 := q20.L
                                                                let q37 := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2
                                                                let q85 := fun (ρ : PUnit.{1}) => StationField
                                                                let q92 := fun (ρ : (_ : (_ : (_ : Sigma q85) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                                let q110 := fun (ρ : (_ : (_ : Sigma q92) × Type) × Type) => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2
                                                                let q141 := (Chassis.H z.toChassis).zoneSpace
                                                                have q149 := fun (q142 : Slot) (q143 : Slot) (q144 : HPrime) (q145 : Live q18 q142 ∧ Live q18 q143) (q146 : Settings.Has q20 q144) =>
                                                                  have q147 := (@model_hull₂ qi1 _ qi2 _ _ q146 (@And.right _ _ q145) :);
                                                                  (And.intro (@Model.fits qi1 z q144 _ _ _ (@model_hull₂ qi1 z qi2 q144 q142 q146 (@And.left _ _ q145))) q147 :)
                                                                let q153 := Space.hom q6 q141
                                                                let q156 := Space.hom q6 q153
                                                                exact fun (q1 : Probe) => have q158 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : NSA.Plot q4) => have q155 := (fun
                                                                  (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Slot) (q10 : NSA.Plot q9) => have q152 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                  (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → HPrime) (q14 : NSA.Plot q13) =>
                                                                  have q150 : (∀ (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj)) (q17 : (j : NSA.Obj.El q15.obj) → Pen q18 (q13 (ieval q16 j))), NSA.Plot q17 → NSA.Plot fun i => render
                                                                    (Live q18 (q4 (ieval q8 (ieval q12 (ieval q16 i)))) ∧ Live q18 (q9 (ieval q12 (ieval q16 i)))) (hull₂ z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q13 (ieval q16 i)))
                                                                    (hull₂ z (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i))) (baseboard z (q4 (ieval q8 (ieval q12 (ieval q16 i))))) ((fun i => Params.plain q18 (q4 (ieval q8 (ieval q12
                                                                    (ieval q16 i))))) i) (baseboard z (q9 (ieval q12 (ieval q16 i)))) ((fun i => Params.plain q18 (q9 (ieval q12 (ieval q16 i)))) i) (q17 i) ((fun i => q149 (q4 (ieval q8
                                                                    (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i))) i)) := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj))
                                                                  (q17 : (j : NSA.Obj.El q15.obj) → Pen q18 (q13 (ieval q16 j))) (q19 : NSA.Plot q17) => have q22 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q15) (plot_id q15) :);
                                                                  have q23 := (Plot.app (@legal_render qi1 _ qi2 q15) (Plot.app (Plot.asLegal q14 q15) q22) :); have q24 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                  (Option Unit))) Transfer.Prog.empty q15 :); have q27 := (fun (q25 : NSA.Obj.El q15.obj) => HB.b._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 (ieval q16 q25))))) :);
                                                                  have q30 := (fun (q28 : NSA.Obj.El q15.obj) => Slot.I._proof_1 (q4 (ieval q8 (ieval q12 (ieval q16 q28)))) :); have q31 := (Plot.app
                                                                  (@legal_ieval_const q11.obj q7.obj q12 q15) q22 :); have q32 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q15) q31 :); have q33 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                  Stamp) q24 (Plot.app (Plot.asLegal q5 q15) q32) :); have q34 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4 (ieval q8 (ieval q12
                                                                  (ieval q16 i))))) q24 (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q33) :); have q35 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (q4 (ieval q8 (ieval q12
                                                                  (ieval q16 i))))) q24 (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q34) :); have q36 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) (slotCap q18) q15 :);
                                                                  have q38 := (Transfer.Prog.plot_readProp _ q37 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q35 q36) :); have q41 := (fun (q39 : NSA.Obj.El q15.obj) =>
                                                                  @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q4 (ieval q8 (ieval q12 (ieval q16 q39))))) :); have q44 := (fun (q42 : NSA.Obj.El q15.obj) => HB.a._proof_1 (Slot.I (q4 (ieval q8
                                                                  (ieval q12 (ieval q16 q42))))) :); have q45 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q24
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q34) :); have q46 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q24 (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q45) :);
                                                                  have q47 := (Transfer.Prog.plot_readProp _ q37 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q46 q36) :); have q50 := (fun (q48 : NSA.Obj.El q15.obj) => Slot.t._proof_1 (q4
                                                                  (ieval q8 (ieval q12 (ieval q16 q48)))) :); have q51 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q24
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q50 q33) :); have q52 := (Transfer.Prog.plot_readProp _ q37 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q51 q36) :); have q53 := (Plot.app
                                                                  (Plot.app (legal_and q15) q38) (Plot.app (Plot.app (legal_and q15) q47) q52) :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q15) (fun i => Live q18 (q4 (ieval q8
                                                                  (ieval q12 (ieval q16 i))))) q53 :); have q57 := (fun (q55 : NSA.Obj.El q15.obj) => HB.b._proof_1 (Slot.I (q9 (ieval q12 (ieval q16 q55)))) :); have q59 := (fun
                                                                  (q58 : NSA.Obj.El q15.obj) => Slot.I._proof_1 (q9 (ieval q12 (ieval q16 q58))) :); have q60 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q24 (Plot.app
                                                                  (Plot.asLegal q10 q15) q31) :); have q61 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q9 (ieval q12 (ieval q16 i)))) q24
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 q60) :); have q62 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (q9 (ieval q12 (ieval q16 i)))) q24
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 q61) :); have q63 := (Transfer.Prog.plot_readProp _ q37 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q62 q36) :); have q66 := (fun
                                                                  (q64 : NSA.Obj.El q15.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q9 (ieval q12 (ieval q16 q64)))) :); have q69 := (fun (q67 : NSA.Obj.El q15.obj) => HB.a._proof_1
                                                                  (Slot.I (q9 (ieval q12 (ieval q16 q67)))) :); have q70 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a (q9 (ieval q12 (ieval q16 i)))) q24
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q69 q61) :); have q71 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q24 (@Transfer.Prog.plot_read _ _ _ _ _ _ q66 q70) :);
                                                                  have q72 := (Transfer.Prog.plot_readProp _ q37 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q71 q36) :); have q74 := (fun (q73 : NSA.Obj.El q15.obj) => Slot.t._proof_1 (q9
                                                                  (ieval q12 (ieval q16 q73))) :); have q75 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q9 (ieval q12 (ieval q16 i)))) q24
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q74 q60) :); have q76 := (Transfer.Prog.plot_readProp _ q37 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q75 q36) :); have q77 := (Plot.app
                                                                  (Plot.app (legal_and q15) q63) (Plot.app (Plot.app (legal_and q15) q72) q76) :); have q78 := (@Plot.app _ _ _ _ _ _ _ _ q54 (fun i => Live q18 (q9 (ieval q12
                                                                  (ieval q16 i)))) q77 :); have q79 := (Plot.app (@legal_hull₂ qi1 _ qi2 q15) (Plot.app (Plot.asLegal q5 q15) q32) :); have q80 := (Plot.app q79 (Plot.app
                                                                  (Plot.asLegal q14 q15) q22) :); have q81 := (Plot.app (Plot.app (Plot.app q23 q78) q80) (@Plot.app q15 _ _ q6 _ _ _ _ (@Plot.app q15 _ _ q6 _ _ _ _
                                                                  (@legal_hull₂ qi1 _ qi2 q15) _ (Plot.app (Plot.asLegal q10 q15) q31)) _ (Plot.app (Plot.asLegal q14 q15) q22)) :); have q84 := (fun (q82 : NSA.Obj.El q15.obj) =>
                                                                  @Rod.send._proof_1 qi1 q18 (q13 (ieval q16 q82)) q21 q21 (Wind.pen (stroke q18 8)) (Params.plain q18 (q4 (ieval q8 (ieval q12 (ieval q16 q82))))) :);
                                                                  have q86 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q85)))) (Transfer.Prog.push PUnit.{1} q85 (fixed StationField) Transfer.Prog.empty q18.k) q15 :);
                                                                  have q87 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q86 (Plot.app (Plot.asLegal q14 q15) q22) :); have q88 := (@legal_auto _ _ _ (instAllLegalEl
                                                                  (fixed ℕ)) q20.n q15 :); have q89 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) q20.bar q15 :); have q90 := (Transfer.Prog.plot_push _ (fun ρ => ℝ)
                                                                  (Transfer.Prog.plot_push _ (fun ρ => ℕ) q87 q88) q89 :); have q91 := (@legal_auto _ _ _ (@instAllLegalEl _) (maps q18) q15 :); have q93 := (@legal_auto _ _ _ (instAllLegalEl
                                                                  (GermKit.U.standard Type)) q21 q15 :); have q94 := (Transfer.Prog.plot_push _ (fun ρ => Type) (Transfer.Prog.plot_push _ q92 q90 q91) q93 :);
                                                                  have q95 := (Transfer.Prog.plot_push _ (fun ρ => Type) q94 q93 :); have q98 := (fun (q96 : NSA.Obj.El q15.obj) => @Wind.pen._proof_1 qi1 q18 (q13 (ieval q16 q96))
                                                                  (stroke q18 8) :); have q101 := (fun (q99 : NSA.Obj.El q15.obj) => @gust._proof_1 qi1 q18 (q13 (ieval q16 q99)) (rhythm q18 8) :); have q104 := (fun
                                                                  (q102 : NSA.Obj.El q15.obj) => @rhythm._proof_1 qi1 q18 (q13 (ieval q16 q102)) 8 :); have q105 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 8 q15 :);
                                                                  have q106 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ q92 q90 q91) q105 :); have q107 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Chip
                                                                  (ρ.2 ρ.1.1.1.2) → ℕ) _ _ (fun i => rhythm q18 8) (Transfer.Prog.plot_push _ q92 q90 q91) (@Transfer.Prog.plot_read _ _ _ _ _ _ q104 q106) :);
                                                                  have q108 := (Transfer.Prog.plot_push _ (fun ρ => Type) (Transfer.Prog.plot_push _ q92 q90 q91) q93 :); have q109 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Wind
                                                                  (ρ.1.2 ρ.1.1.1.1.2)) _ _ (fun i => stroke q18 8) q108 (@Transfer.Prog.plot_read _ _ _ _ _ _ q101 q107) :); have q111 := (@Transfer.Prog.plot_push _ _ q110 _ _ (fun i =>
                                                                  Wind.pen (stroke q18 8)) q95 (@Transfer.Prog.plot_read _ _ _ _ _ _ q98 q109) :); have q114 := (fun (q112 : NSA.Obj.El q15.obj) => @berth._proof_1 qi1 q18 (q13
                                                                  (ieval q16 q112)) (q4 (ieval q8 (ieval q12 (ieval q16 q112)))) Mode.canon :); have q115 := (@legal_auto _ _ _ (instAllLegalEl (fixed Gauge)) Mode.canon q15 :);
                                                                  have q116 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q108 (Plot.app (Plot.asLegal q5 q15) q32) :); have q117 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q116 q115 :);
                                                                  let q118 : ((i : NSA.Obj.El q15.obj) → soil q18 (q13 (ieval q16 i))) := fun i => Params.plain q18 (q4 (ieval q8 (ieval q12 (ieval q16 i))));
                                                                  have q119 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) _ _ q118 q111 (@Transfer.Prog.plot_read _ _ _ _ _ _ q114 q117) :);
                                                                  have q120 := (@Plot.app _ _ _ _ _ _ _ _ q81 (fun i => baseboard z (q4 (ieval q8 (ieval q12 (ieval q16 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q84 q119) :);
                                                                  have q121 := (@Plot.app _ _ _ _ _ _ _ _ q120 q118 (@Transfer.Prog.plot_read _ _ _ _ _ _ q114 q117) :); have q124 := (fun (q122 : NSA.Obj.El q15.obj) =>
                                                                  @Rod.send._proof_1 qi1 q18 (q13 (ieval q16 q122)) q21 q21 (Wind.pen (stroke q18 8)) (Params.plain q18 (q9 (ieval q12 (ieval q16 q122)))) :); have q127 := (fun
                                                                  (q125 : NSA.Obj.El q15.obj) => @berth._proof_1 qi1 q18 (q13 (ieval q16 q125)) (q9 (ieval q12 (ieval q16 q125))) Mode.canon :);
                                                                  have q128 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q127 (@Transfer.Prog.plot_push q15 _ _ _ _ _ (@Transfer.Prog.plot_push q15 _ _ _ _ _ q108 (Plot.app
                                                                  (Plot.asLegal q10 q15) q31)) q115) :); let q129 : ((i : NSA.Obj.El q15.obj) → soil q18 (q13 (ieval q16 i))) := fun i => Params.plain q18 (q9 (ieval q12 (ieval q16 i)));
                                                                  have q130 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) _ _ q129 q111 q128 :); have q131 := (@Plot.app _ _ _ _ _ _ _ _ q121
                                                                  (fun i => baseboard z (q9 (ieval q12 (ieval q16 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q124 q130) :); have q132 := (Plot.app
                                                                  (@Plot.app _ _ _ _ _ _ _ _ q131 q129 q128) q19 :); have q139 := (fun (q133 : NSA.Obj.El q15.obj) => fun (q134 : Live q18 (q4 (ieval q8 (ieval q12
                                                                  (ieval q16 q133)))) ∧ Live q18 (q9 (ieval q12 (ieval q16 q133)))) (q135 : Settings.Has q20 (q13 (ieval q16 q133))) => have q136 := (@model_hull₂ qi1 _ qi2 _ _ q135
                                                                  (@And.right _ _ q134) :); (And.intro (@Model.fits qi1 z _ _ _ _ (@model_hull₂ qi1 z qi2 _ _ q135 (@And.left _ _ q134))) q136 :) :); (@Plot.app _ _ _ _ _ _ _ _ q132 q139
                                                                  (@plot_proof q15 _ q139) :) :); (@plot_fun q11 (fun i => Pen q18 (q13 i)) (fun i x => Hom (Stage.obj (hull₂ z (q4 (ieval q8 (ieval q12 i))) (q13 i))) (Stage.obj (hull₂ z (q9
                                                                  (ieval q12 i)) (q13 i)))) q6 q141 (fun i => instLawElInternalSpaceDyn (rods q18 (q13 i) q21 q21)) (fun i x => Hom.instLawZoneSpace) (fun i r => render (Live q18 (q4 (ieval q8
                                                                  (ieval q12 i))) ∧ Live q18 (q9 (ieval q12 i))) (hull₂ z (q4 (ieval q8 (ieval q12 i))) (q13 i)) (hull₂ z (q9 (ieval q12 i)) (q13 i)) (baseboard z (q4 (ieval q8
                                                                  (ieval q12 i)))) (Params.plain q18 (q4 (ieval q8 (ieval q12 i)))) (baseboard z (q9 (ieval q12 i))) (Params.plain q18 (q9 (ieval q12 i))) r (q149 (q4 (ieval q8 (ieval q12 i)))
                                                                  (q9 (ieval q12 i)) (q13 i))) q150 :) :); (@plot_fun q7 (fun i => HPrime) (fun i x => Pen q18 x → Hom (Stage.obj (hull₂ z (q4 (ieval q8 i)) x)) (Stage.obj (hull₂ z
                                                                  (q9 i) x))) q6 q153 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p r => render (Live q18 (q4 (ieval q8 i)) ∧ Live q18 (q9 i)) (hull₂ z
                                                                  (q4 (ieval q8 i)) p) (hull₂ z (q9 i) p) (baseboard z (q4 (ieval q8 i))) (Params.plain q18 (q4 (ieval q8 i))) (baseboard z (q9 i)) (Params.plain q18 (q9 i)) r (q149 (q4
                                                                  (ieval q8 i)) (q9 i) p)) q152 :) :); (@plot_fun q2 (fun i => Slot) (fun i x => (p : HPrime) → Pen q18 p → Hom (Stage.obj (hull₂ z (q4 i) p)) (Stage.obj
                                                                  (hull₂ z x p))) q6 q156 (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i t p r => render (Live q18 (q4 i) ∧ Live q18 t) (hull₂ z
                                                                  (q4 i) p) (hull₂ z t p) (baseboard z (q4 i)) (Params.plain q18 (q4 i)) (baseboard z t) (Params.plain q18 t) r (q149 (q4 i) t p)) q155 :) :);
                                                                  (@plot_fun q1 (fun i => Slot) (fun i x => (t : Slot) → (p : HPrime) → Pen q18 p → Hom (Stage.obj (hull₂ z x p)) (Stage.obj (hull₂ z t p))) q6 (Space.hom q6 q156) (fun i =>
                                                                     instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s t p r => render (Live q18 s ∧ Live q18 t) (hull₂ z s p) (hull₂ z t p) (baseboard z s)
                                                                     (Params.plain q18 s) (baseboard z t) (Params.plain q18 t) r (q149 s t p)) q158 :))

abbrev Cruise₂ {s t : Slot} (f : (z.hull₂ s p).obj ⟶ₕ (z.hull₂ t p).obj)
    (r : z.Pen p) :=
  Plot (z.hull₂ s p) (z.hull₂ t p) f (z.baseboard s) (z.plain s) (z.baseboard t) (z.plain t) r

lemma plot_sail₂ (hp : z.Has p) (hs : z.Live s) (ht : z.Live t)
    (h : r.Sends (z.plain s) (z.plain t)) :
    z.Cruise₂ (z.sail₂ s t p r) r :=
  plot_render ⟨hs,ht⟩ hp ((Wind.sends ..).mpr h) h

/-- Render single-slot arrow from pen; can change modes. -/
def sail (s t : Slot) (p : HPrime) (a b : Mode) (r : z.Pen p) :
    (z.hull s p a).obj ⟶ₕ (z.hull t p b).obj :=
  render (z.Live s ∧ z.Live t) _ _ _ _ _ _ r
    (fun st hp => ⟨(z.model_hull_any hp st.1 a).fits,z.model_hull_any hp st.2 b⟩)

lemma legal_sail : Legal z.sail := by unfold sail; (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1 qi2
                                                    let q6 := internalSpace Dyn
                                                    let q26 := z.toParams
                                                    let q28 := q26.toSettings
                                                    let q29 := q28.L
                                                    let q47 := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2
                                                    let q98 := fun (ρ : PUnit.{1}) => StationField
                                                    let q101 := q28.n
                                                    let q106 := fun (ρ : (_ : (_ : (_ : Sigma q98) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                    let q124 := fun (ρ : (_ : (_ : Sigma q106) × Type) × Type) => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2
                                                    let q131 : (Hy ℝ) := hnatCast q101
                                                    let q146 := Scale.v (buoy q26)
                                                    let q153 := fun (ρ : Sigma q124) => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2
                                                    let q215 := (Chassis.H z.toChassis).zoneSpace
                                                    have q235 := fun (q226 : Slot) (q227 : Slot) (q228 : HPrime) (q229 : Mode) (q230 : Mode) (q231 : Live q26 q226 ∧ Live q26 q227) (q232 : Settings.Has q28 q228) =>
                                                      have q233 := (@model_hull_any qi1 _ qi2 _ _ q232 (@And.right _ _ q231) q230 :);
                                                      (And.intro (@Model.fits qi1 z q228 _ _ _ (@model_hull_any qi1 z qi2 q228 q226 q232 (@And.left _ _ q231) q229)) q233 :)
                                                    let q238 := Space.hom q6 q215
                                                    let q241 := Space.hom q6 q238
                                                    let q244 := Space.hom q6 q241
                                                    let q247 := Space.hom q6 q244
                                                    exact fun (q1 : Probe) => have q249 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : NSA.Plot q4) => have q246 := (fun (q7 : Probe)
                                                      (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Slot) (q10 : NSA.Plot q9) => have q243 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj))
                                                      (q13 : NSA.Obj.El q11.obj → HPrime) (q14 : NSA.Plot q13) => have q240 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj)) (q17 : NSA.Obj.El q15.obj → Mode)
                                                      (q18 : NSA.Plot q17) => have q237 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q15.obj)) (q21 : NSA.Obj.El q19.obj → Mode) (q22 : NSA.Plot q21) => have q224 := (fun
                                                      (q216 : Probe) (q217 : NSA.Obj.El (Arr q216.obj q19.obj)) (q218 : NSA.Obj.El q216.obj) => fun (q219 : Live q26 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20
                                                      (ieval q217 q218)))))) ∧ Live q26 (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q217 q218)))))) (q220 : Settings.Has q28 (q13 (ieval q16 (ieval q20 (ieval q217 q218))))) =>
                                                      have q221 := (@model_hull_any qi1 _ qi2 _ _ q220 (@And.left _ _ q219) (q17 (ieval q20 (ieval q217 q218))) :); have q222 := (@model_hull_any qi1 _ qi2 _ _ q220 (@And.right _ _ q219) (q21
                                                      (ieval q217 q218)) :); (And.intro (@Model.fits qi1 _ _ _ _ _ q221) q222 :) :);
                                                      have q225 : (∀ (q23 : Probe) (q24 : NSA.Obj.El (Arr q23.obj q19.obj)) (q25 : (j : NSA.Obj.El q23.obj) → Pen q26 (q13 (ieval q16 (ieval q20 (ieval q24 j))))), NSA.Plot q25 → NSA.Plot
                                                        fun i => render (Live q26 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))) ∧ Live q26 (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))) (hull z (q4 (ieval q8
                                                        (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))) (q13 (ieval q16 (ieval q20 (ieval q24 i)))) (q17 (ieval q20 (ieval q24 i)))) (hull z (q9 (ieval q12 (ieval q16 (ieval q20
                                                        (ieval q24 i))))) (q13 (ieval q16 (ieval q20 (ieval q24 i)))) (q21 (ieval q24 i))) (stern z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))) (stow q26 (q17 (ieval q20
                                                        (ieval q24 i))))) (bowtop z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))) (stow q26 (q17 (ieval q20 (ieval q24 i))))) (stern z (q9 (ieval q12 (ieval q16 (ieval q20
                                                        (ieval q24 i))))) (stow q26 (q21 (ieval q24 i)))) (bowtop z (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))) (stow q26 (q21 (ieval q24 i)))) (q25 i) ((fun i =>
                                                        q224 q23 q24 i) i)) := (fun (q23 : Probe) (q24 : NSA.Obj.El (Arr q23.obj q19.obj)) (q25 : (j : NSA.Obj.El q23.obj) → Pen q26 (q13 (ieval q16 (ieval q20 (ieval q24 j)))))
                                                      (q27 : NSA.Plot q25) => have q30 := (Plot.app (@legal_ieval_const q23.obj q19.obj q24 q23) (plot_id q23) :); have q31 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q23) q30 :);
                                                      have q32 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q23) q31 :); have q33 := (Plot.app (@legal_render qi1 _ qi2 q23) (Plot.app (Plot.asLegal q14 q23) q32) :);
                                                      have q34 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q23 :); have q37 := (fun (q35 : NSA.Obj.El q23.obj) => HB.b._proof_1 (Slot.I (q4 (ieval q8
                                                      (ieval q12 (ieval q16 (ieval q20 (ieval q24 q35))))))) :); have q40 := (fun (q38 : NSA.Obj.El q23.obj) => Slot.I._proof_1 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20
                                                      (ieval q24 q38)))))) :); have q41 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q23) q32 :); have q42 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q23) q41 :);
                                                      have q43 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q34 (Plot.app (Plot.asLegal q5 q23) q42) :); have q44 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4
                                                      (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))))) q34 (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q43) :); have q45 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i =>
                                                      Slot.b (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))))) q34 (@Transfer.Prog.plot_read _ _ _ _ _ _ q37 q44) :); have q46 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ))
                                                      (slotCap q26) q23 :); have q48 := (Transfer.Prog.plot_readProp _ q47 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q45 q46) :); have q51 := (fun (q49 : NSA.Obj.El q23.obj) =>
                                                      @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q49))))))) :); have q54 := (fun (q52 : NSA.Obj.El q23.obj) => HB.a._proof_1 (Slot.I
                                                      (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q52))))))) :); have q55 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a (q4 (ieval q8 (ieval q12 (ieval q16
                                                      (ieval q20 (ieval q24 i))))))) q34 (@Transfer.Prog.plot_read _ _ _ _ _ _ q54 q44) :); have q56 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q34
                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q51 q55) :); have q57 := (Transfer.Prog.plot_readProp _ q47 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q56 q46) :); have q60 := (fun
                                                      (q58 : NSA.Obj.El q23.obj) => Slot.t._proof_1 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q58)))))) :); have q61 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i =>
                                                      Slot.t (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))))) q34 (@Transfer.Prog.plot_read _ _ _ _ _ _ q60 q43) :); have q62 := (Transfer.Prog.plot_readProp _ q47
                                                      (Transfer.Prog.plot_push _ (fun ρ => ℝ) q61 q46) :); have q63 := (Plot.app (Plot.app (legal_and q23) q48) (Plot.app (Plot.app (legal_and q23) q57) q62) :);
                                                      have q64 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q23) (fun i => Live q26 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))))) q63 :); have q67 := (fun
                                                      (q65 : NSA.Obj.El q23.obj) => HB.b._proof_1 (Slot.I (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q65)))))) :); have q70 := (fun (q68 : NSA.Obj.El q23.obj) => Slot.I._proof_1 (q9
                                                      (ieval q12 (ieval q16 (ieval q20 (ieval q24 q68))))) :); have q71 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q34 (Plot.app (Plot.asLegal q10 q23) q41) :);
                                                      have q72 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))) q34
                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q70 q71) :); have q73 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))) q34
                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q72) :); have q74 := (Transfer.Prog.plot_readProp _ q47 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q73 q46) :); have q77 := (fun
                                                      (q75 : NSA.Obj.El q23.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q75)))))) :); have q80 := (fun (q78 : NSA.Obj.El q23.obj) =>
                                                      HB.a._proof_1 (Slot.I (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q78)))))) :); have q81 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a (q9 (ieval q12 (ieval q16
                                                      (ieval q20 (ieval q24 i)))))) q34 (@Transfer.Prog.plot_read _ _ _ _ _ _ q80 q72) :); have q82 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q34
                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q77 q81) :); have q83 := (Transfer.Prog.plot_readProp _ q47 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q82 q46) :); have q86 := (fun
                                                      (q84 : NSA.Obj.El q23.obj) => Slot.t._proof_1 (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q84))))) :); have q87 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q9
                                                      (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))) q34 (@Transfer.Prog.plot_read _ _ _ _ _ _ q86 q71) :); have q88 := (Transfer.Prog.plot_readProp _ q47 (Transfer.Prog.plot_push _
                                                      (fun ρ => ℝ) q87 q46) :); have q89 := (Plot.app (Plot.app (legal_and q23) q74) (Plot.app (Plot.app (legal_and q23) q83) q88) :); have q90 := (@Plot.app _ _ _ _ _ _ _ _ q64 (fun i =>
                                                      Live q26 (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))) q89 :); have q91 := (Plot.app (@legal_hull qi1 _ qi2 q23) (Plot.app (Plot.asLegal q5 q23) q42) :);
                                                      have q92 := (Plot.app q91 (Plot.app (Plot.asLegal q14 q23) q32) :); have q93 := (Plot.app q92 (Plot.app (Plot.asLegal q18 q23) q31) :); have q94 := (Plot.app
                                                      (@Plot.app q23 _ _ q6 _ _ _ _ (@Plot.app q23 _ _ q6 _ _ _ _ (@legal_hull qi1 _ qi2 q23) _ (Plot.app (Plot.asLegal q10 q23) q41)) _ (Plot.app (Plot.asLegal q14 q23) q32)) (Plot.app
                                                      (Plot.asLegal q22 q23) q30) :); have q97 := (fun (q95 : NSA.Obj.El q23.obj) => @Rod.send._proof_1 qi1 q26 (q13 (ieval q16 (ieval q20 (ieval q24 q95)))) q29 q29 (Wind.pen (stroke q26 6))
                                                      (berth q26 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q95)))))) (stow q26 (q17 (ieval q20 (ieval q24 q95))))) :); have q99 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                      (Option (Sigma q98)))) (Transfer.Prog.push PUnit.{1} q98 (fixed StationField) Transfer.Prog.empty q26.k) q23 :); have q100 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q99
                                                      (Plot.app (Plot.asLegal q14 q23) q32) :); have q102 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) q101 q23 :); have q103 := (@legal_auto _ _ _ (instAllLegalEl
                                                      (fixed ℝ)) q28.bar q23 :); have q104 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q100 q102) q103 :); have q105 := (@legal_auto _ _ _
                                                      (@instAllLegalEl _) (maps q26) q23 :); have q107 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q29 q23 :); have q108 := (Transfer.Prog.plot_push _ (fun ρ => Type)
                                                      (Transfer.Prog.plot_push _ q106 q104 q105) q107 :); have q109 := (Transfer.Prog.plot_push _ (fun ρ => Type) q108 q107 :); have q112 := (fun (q110 : NSA.Obj.El q23.obj) =>
                                                      @Wind.pen._proof_1 qi1 q26 (q13 (ieval q16 (ieval q20 (ieval q24 q110)))) (stroke q26 6) :); have q115 := (fun (q113 : NSA.Obj.El q23.obj) => @gust._proof_1 qi1 q26 (q13 (ieval q16
                                                      (ieval q20 (ieval q24 q113)))) (rhythm q26 6) :); have q118 := (fun (q116 : NSA.Obj.El q23.obj) => @rhythm._proof_1 qi1 q26 (q13 (ieval q16 (ieval q20 (ieval q24 q116)))) 6 :);
                                                      have q119 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 6 q23 :); have q120 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ q106 q104 q105) q119 :);
                                                      have q121 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) _ _ (fun i => rhythm q26 6) (Transfer.Prog.plot_push _ q106 q104 q105)
                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q118 q120) :); have q122 := (Transfer.Prog.plot_push _ (fun ρ => Type) (Transfer.Prog.plot_push _ q106 q104 q105) q107 :);
                                                      have q123 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) _ _ (fun i => stroke q26 6) q122 (@Transfer.Prog.plot_read _ _ _ _ _ _ q115 q121) :);
                                                      have q125 := (@Transfer.Prog.plot_push _ _ q124 _ _ (fun i => Wind.pen (stroke q26 6)) q109 (@Transfer.Prog.plot_read _ _ _ _ _ _ q112 q123) :); have q128 := (fun
                                                      (q126 : NSA.Obj.El q23.obj) => @berth._proof_1 qi1 q26 (q13 (ieval q16 (ieval q20 (ieval q24 q126)))) (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q126)))))) (stow q26 (q17
                                                      (ieval q20 (ieval q24 q126)))) :); have q129 := (@legal_abs ℝ Real.linearOrder Real.instAddGroup q23 :); have q133 := (fun (q130 : NSA.Obj.El q23.obj) =>
                                                      @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (Mode.shift (q17 (ieval q20 (ieval q24 q130))))) q131 :); have q136 := (fun (q134 : NSA.Obj.El q23.obj) =>
                                                      @hintCast._proof_1 ℝ Real.instIntCast (Mode.shift (q17 (ieval q20 (ieval q24 q134)))) :); have q139 := (fun (q137 : NSA.Obj.El q23.obj) => Mode.shift._proof_1 (q17 (ieval q20
                                                      (ieval q24 q137))) :); have q140 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q34 (Plot.app (Plot.asLegal q18 q23) q31) :); have q141 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _
                                                      (fun i => Mode.shift (q17 (ieval q20 (ieval q24 i)))) q34 (@Transfer.Prog.plot_read _ _ _ _ _ _ q139 q140) :); have q142 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i =>
                                                      hintCast (Mode.shift (q17 (ieval q20 (ieval q24 i))))) q34 (@Transfer.Prog.plot_read _ _ _ _ _ _ q136 q141) :); have q143 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) q131 q23 :);
                                                      have q144 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q133 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q142 q143) :); have q145 := (@Plot.app _ _ _ _ _ _ _ _ q129 (fun i => load q26 (Mode.shift
                                                      (q17 (ieval q20 (ieval q24 i))))) q144 :); have q147 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) q146 q23 :); have q148 := (Transfer.Prog.plot_push _ (fun ρ => ℝ)
                                                      (Transfer.Prog.plot_push _ (fun ρ => ℝ) q34 q145) q147 :); have q149 := (@legal_auto _ _ _ (instAllLegalEl (fixed Gauge)) Mode.canon q23 :); have q150 := (@plot_ite _ _ _ _ _ (fun i =>
                                                      LinearOrder.toDecidableLE |load q26 (Mode.shift (q17 (ieval q20 (ieval q24 i))))| q146) _ _ (Transfer.Prog.plot_readProp _ q47 q148) (Plot.app (Plot.asLegal q18 q23) q31) q149 :);
                                                      have q151 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q122 (Plot.app (Plot.asLegal q5 q23) q42) :); have q152 := (@Transfer.Prog.plot_push _ _ (fun ρ => Gauge) _ _ (fun i => stow q26
                                                      (q17 (ieval q20 (ieval q24 i)))) q151 q150 :); let q154 := (fun (i : NSA.Obj.El q23.obj) => @berth qi1 q26 (q13 (@ieval q15.obj q11.obj q16 (@ieval q19.obj q15.obj q20
                                                      (@ieval q23.obj q19.obj q24 i)))) (q4 (@ieval q7.obj q2.obj q8 (@ieval q11.obj q7.obj q12 (@ieval q15.obj q11.obj q16 (@ieval q19.obj q15.obj q20 (@ieval q23.obj q19.obj q24 i))))))
                                                      (stow q26 (q17 (@ieval q19.obj q15.obj q20 (@ieval q23.obj q19.obj q24 i)))) :); have q155 := (@Transfer.Prog.plot_push _ _ q153 _ _ q154 q125
                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q128 q152) :); have q156 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (Plot.app q33 q90) q93) q94) (fun i => stern z (q4 (ieval q8 (ieval q12
                                                      (ieval q16 (ieval q20 (ieval q24 i)))))) (stow q26 (q17 (ieval q20 (ieval q24 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q97 q155) :); have q159 := (fun (q157 : NSA.Obj.El q23.obj) =>
                                                      @Rod.send._proof_1 qi1 q26 (q13 (ieval q16 (ieval q20 (ieval q24 q157)))) q29 q29 (Wind.pen (stroke q26 2)) (berth q26 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20
                                                      (ieval q24 q157)))))) (stow q26 (q17 (ieval q20 (ieval q24 q157))))) :); have q162 := (fun (q160 : NSA.Obj.El q23.obj) => @Wind.pen._proof_1 qi1 q26 (q13 (ieval q16 (ieval q20
                                                      (ieval q24 q160)))) (stroke q26 2) :); have q165 := (fun (q163 : NSA.Obj.El q23.obj) => @gust._proof_1 qi1 q26 (q13 (ieval q16 (ieval q20 (ieval q24 q163)))) (rhythm q26 2) :);
                                                      have q168 := (fun (q166 : NSA.Obj.El q23.obj) => @rhythm._proof_1 qi1 q26 (q13 (ieval q16 (ieval q20 (ieval q24 q166)))) 2 :); have q169 := (@legal_auto _ _ _ (instAllLegalEl
                                                      (fixed ℕ)) 2 q23 :); have q170 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ q106 q104 q105) q169 :); have q171 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                      Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) _ _ (fun i => rhythm q26 2) (Transfer.Prog.plot_push _ q106 q104 q105) (@Transfer.Prog.plot_read _ _ _ _ _ _ q168 q170) :);
                                                      have q172 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) _ _ (fun i => stroke q26 2) q122 (@Transfer.Prog.plot_read _ _ _ _ _ _ q165 q171) :);
                                                      have q173 := (@Transfer.Prog.plot_push _ _ q124 _ _ (fun i => Wind.pen (stroke q26 2)) q109 (@Transfer.Prog.plot_read _ _ _ _ _ _ q162 q172) :);
                                                      have q174 := (@Transfer.Prog.plot_push _ _ q153 _ _ q154 q173 (@Transfer.Prog.plot_read _ _ _ _ _ _ q128 q152) :); have q175 := (@Plot.app _ _ _ _ _ _ _ _ q156 (fun i => bowtop z (q4
                                                      (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))) (stow q26 (q17 (ieval q20 (ieval q24 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q159 q174) :); have q178 := (fun
                                                      (q176 : NSA.Obj.El q23.obj) => @Rod.send._proof_1 qi1 q26 (q13 (ieval q16 (ieval q20 (ieval q24 q176)))) q29 q29 (Wind.pen (stroke q26 6)) (berth q26 (q9 (ieval q12 (ieval q16 (ieval q20
                                                      (ieval q24 q176))))) (stow q26 (q21 (ieval q24 q176)))) :); have q181 := (fun (q179 : NSA.Obj.El q23.obj) => @berth._proof_1 qi1 q26 (q13 (ieval q16 (ieval q20 (ieval q24 q179)))) (q9
                                                      (ieval q12 (ieval q16 (ieval q20 (ieval q24 q179))))) (stow q26 (q21 (ieval q24 q179))) :); have q184 := (fun (q182 : NSA.Obj.El q23.obj) =>
                                                      @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (Mode.shift (q21 (ieval q24 q182)))) q131 :); have q187 := (fun (q185 : NSA.Obj.El q23.obj) =>
                                                      @hintCast._proof_1 ℝ Real.instIntCast (Mode.shift (q21 (ieval q24 q185))) :); have q189 := (fun (q188 : NSA.Obj.El q23.obj) => Mode.shift._proof_1 (q21 (ieval q24 q188)) :);
                                                      have q190 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q34 (Plot.app (Plot.asLegal q22 q23) q30) :); have q191 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => Mode.shift
                                                      (q21 (ieval q24 i))) q34 (@Transfer.Prog.plot_read _ _ _ _ _ _ q189 q190) :); have q192 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hintCast (Mode.shift (q21
                                                      (ieval q24 i)))) q34 (@Transfer.Prog.plot_read _ _ _ _ _ _ q187 q191) :); have q193 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q184 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q192 q143) :);
                                                      have q194 := (@Plot.app _ _ _ _ _ _ _ _ q129 (fun i => load q26 (Mode.shift (q21 (ieval q24 i)))) q193 :); have q195 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _
                                                      (fun ρ => ℝ) q34 q194) q147 :); have q196 := (@plot_ite _ _ _ _ _ (fun i => LinearOrder.toDecidableLE |load q26 (Mode.shift (q21 (ieval q24 i)))| q146) _ _
                                                      (Transfer.Prog.plot_readProp _ q47 q195) (Plot.app (Plot.asLegal q22 q23) q30) q149 :); have q197 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q122 (Plot.app
                                                      (Plot.asLegal q10 q23) q41) :); have q198 := (@Transfer.Prog.plot_push _ _ (fun ρ => Gauge) _ _ (fun i => stow q26 (q21 (ieval q24 i))) q197 q196 :);
                                                      have q199 := (@Transfer.Prog.plot_push _ _ q153 _ _ (fun i => berth q26 (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))) (stow q26 (q21 (ieval q24 i)))) q125
                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q181 q198) :); have q200 := (@Plot.app _ _ _ _ _ _ _ _ q175 (fun i => stern z (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))) (stow q26 (q21
                                                      (ieval q24 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q178 q199) :); have q203 := (fun (q201 : NSA.Obj.El q23.obj) => @Rod.send._proof_1 qi1 q26 (q13 (ieval q16 (ieval q20
                                                      (ieval q24 q201)))) q29 q29 (Wind.pen (stroke q26 2)) (berth q26 (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q201))))) (stow q26 (q21 (ieval q24 q201)))) :);
                                                      have q204 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q203 (@Transfer.Prog.plot_push q23 _ q153 _ _ _ q173 (@Transfer.Prog.plot_read _ _ _ _ _ _ q181 q198)) :);
                                                      have q205 := (@Plot.app _ _ _ _ _ _ _ _ q200 (fun i => bowtop z (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))) (stow q26 (q21 (ieval q24 i)))) q204 :);
                                                      have q213 : (∀ (q206 : NSA.Obj.El q23.obj), Live q26 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q206)))))) ∧ Live q26 (q9 (ieval q12 (ieval q16 (ieval q20
                                                        (ieval q24 q206))))) → Settings.Has q28 (q13 (ieval q16 (ieval q20 (ieval q24 q206)))) → Fits (p := q13 (ieval q16 (ieval q20 (ieval q24 q206)))) (hull z (q4 (ieval q8 (ieval q12
                                                        (ieval q16 (ieval q20 (ieval q24 q206)))))) (q13 (ieval q16 (ieval q20 (ieval q24 q206)))) (q17 (ieval q20 (ieval q24 q206)))) (stern z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20
                                                        (ieval q24 q206)))))) (stow q26 (q17 (ieval q20 (ieval q24 q206))))) (bowtop z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q206)))))) (stow q26 (q17 (ieval q20
                                                        (ieval q24 q206))))) ∧ Model (p := q13 (ieval q16 (ieval q20 (ieval q24 q206)))) (hull z (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q206))))) (q13 (ieval q16 (ieval q20
                                                        (ieval q24 q206)))) (q21 (ieval q24 q206))) (stern z (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q206))))) (stow q26 (q21 (ieval q24 q206)))) (bowtop z (q9 (ieval q12 (ieval q16
                                                        (ieval q20 (ieval q24 q206))))) (stow q26 (q21 (ieval q24 q206))))) := (fun (q206 : NSA.Obj.El q23.obj) => let q208 := (ieval q16 (ieval q20 (ieval q24 q206)) :); (fun (q207 : Live q26
                                                      (q4 (ieval q8 (ieval q12 q208))) ∧ Live q26 (q9 (ieval q12 q208))) (q209 : Settings.Has q28 (q13 q208)) => have q210 := (@model_hull_any qi1 _ qi2 _ _ q209 (@And.left _ _ q207) (q17
                                                      (ieval q20 (ieval q24 q206))) :); have q211 := (@model_hull_any qi1 _ qi2 _ _ q209 (@And.right _ _ q207) (q21 (ieval q24 q206)) :); (And.intro
                                                      (@Model.fits qi1 _ _ _ _ _ q210) q211 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q205 q27) q213 (@plot_proof q23 _ q213) :) :); (@plot_fun q19 (fun i => Pen q26 (q13 (ieval q16
                                                      (ieval q20 i)))) (fun i x => Hom (Stage.obj (hull z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 i))))) (q13 (ieval q16 (ieval q20 i))) (q17 (ieval q20 i)))) (Stage.obj (hull z (q9
                                                      (ieval q12 (ieval q16 (ieval q20 i)))) (q13 (ieval q16 (ieval q20 i))) (q21 i)))) q6 q215 (fun i => instLawElInternalSpaceDyn (rods q26 (q13 (ieval q16 (ieval q20 i))) q29 q29))
                                                      (fun i x => Hom.instLawZoneSpace) (fun i r => render (Live q26 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 i))))) ∧ Live q26 (q9 (ieval q12 (ieval q16 (ieval q20 i))))) (hull z (q4
                                                      (ieval q8 (ieval q12 (ieval q16 (ieval q20 i))))) (q13 (ieval q16 (ieval q20 i))) (q17 (ieval q20 i))) (hull z (q9 (ieval q12 (ieval q16 (ieval q20 i)))) (q13 (ieval q16 (ieval q20 i)))
                                                      (q21 i)) (stern z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 i))))) (stow q26 (q17 (ieval q20 i)))) (bowtop z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 i))))) (stow q26 (q17
                                                      (ieval q20 i)))) (stern z (q9 (ieval q12 (ieval q16 (ieval q20 i)))) (stow q26 (q21 i))) (bowtop z (q9 (ieval q12 (ieval q16 (ieval q20 i)))) (stow q26 (q21 i))) r (q235 (q4 (ieval q8
                                                      (ieval q12 (ieval q16 (ieval q20 i))))) (q9 (ieval q12 (ieval q16 (ieval q20 i)))) (q13 (ieval q16 (ieval q20 i))) (q17 (ieval q20 i)) (q21 i))) q225 :) :); (@plot_fun q15 (fun i =>
                                                      Mode) (fun i x => Pen q26 (q13 (ieval q16 i)) → Hom (Stage.obj (hull z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q13 (ieval q16 i)) (q17 i))) (Stage.obj (hull z (q9 (ieval q12
                                                      (ieval q16 i))) (q13 (ieval q16 i)) x))) q6 q238 (fun i => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => instLawForallHom) (fun i b r => render (Live q26 (q4 (ieval q8 (ieval q12
                                                      (ieval q16 i)))) ∧ Live q26 (q9 (ieval q12 (ieval q16 i)))) (hull z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q13 (ieval q16 i)) (q17 i)) (hull z (q9 (ieval q12 (ieval q16 i))) (q13
                                                      (ieval q16 i)) b) (stern z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (stow q26 (q17 i))) (bowtop z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (stow q26 (q17 i))) (stern z (q9 (ieval q12
                                                      (ieval q16 i))) (stow q26 b)) (bowtop z (q9 (ieval q12 (ieval q16 i))) (stow q26 b)) r (q235 (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i))
                                                      (q17 i) b)) q237 :) :); (@plot_fun q11 (fun i => Mode) (fun i x => (b : Mode) → Pen q26 (q13 i) → Hom (Stage.obj (hull z (q4 (ieval q8 (ieval q12 i))) (q13 i) x)) (Stage.obj (hull z (q9
                                                      (ieval q12 i)) (q13 i) b))) q6 q241 (fun i => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => instLawForallHom) (fun i a b r => render (Live q26 (q4 (ieval q8
                                                      (ieval q12 i))) ∧ Live q26 (q9 (ieval q12 i))) (hull z (q4 (ieval q8 (ieval q12 i))) (q13 i) a) (hull z (q9 (ieval q12 i)) (q13 i) b) (stern z (q4 (ieval q8 (ieval q12 i))) (stow q26 a))
                                                      (bowtop z (q4 (ieval q8 (ieval q12 i))) (stow q26 a)) (stern z (q9 (ieval q12 i)) (stow q26 b)) (bowtop z (q9 (ieval q12 i)) (stow q26 b)) r (q235 (q4 (ieval q8 (ieval q12 i))) (q9
                                                      (ieval q12 i)) (q13 i) a b)) q240 :) :); (@plot_fun q7 (fun i => HPrime) (fun i x => (a b : Mode) → Pen q26 x → Hom (Stage.obj (hull z (q4 (ieval q8 i)) x a)) (Stage.obj (hull z
                                                      (q9 i) x b))) q6 q244 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p a b r => render (Live q26 (q4 (ieval q8 i)) ∧ Live q26 (q9 i)) (hull z (q4
                                                      (ieval q8 i)) p a) (hull z (q9 i) p b) (stern z (q4 (ieval q8 i)) (stow q26 a)) (bowtop z (q4 (ieval q8 i)) (stow q26 a)) (stern z (q9 i) (stow q26 b)) (bowtop z (q9 i) (stow q26 b)) r
                                                      (q235 (q4 (ieval q8 i)) (q9 i) p a b)) q243 :) :); (@plot_fun q2 (fun i => Slot) (fun i x => (p : HPrime) → (a b : Mode) → Pen q26 p → Hom (Stage.obj (hull z (q4 i) p a)) (Stage.obj
                                                      (hull z x p b))) q6 q247 (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i t p a b r => render (Live q26 (q4 i) ∧ Live q26 t) (hull z (q4 i) p a)
                                                      (hull z t p b) (stern z (q4 i) (stow q26 a)) (bowtop z (q4 i) (stow q26 a)) (stern z t (stow q26 b)) (bowtop z t (stow q26 b)) r (q235 (q4 i) t p a b)) q246 :) :);
                                                      (@plot_fun q1 (fun i => Slot) (fun i x => (t : Slot) → (p : HPrime) → (a b : Mode) → Pen q26 p → Hom (Stage.obj (hull z x p a)) (Stage.obj (hull z t p b))) q6 (Space.hom q6 q247)
                                                         (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s t p a b r => render (Live q26 s ∧ Live q26 t) (hull z s p a) (hull z t p b) (stern z s
                                                         (stow q26 a)) (bowtop z s (stow q26 a)) (stern z t (stow q26 b)) (bowtop z t (stow q26 b)) r (q235 s t p a b)) q249 :))

/-- Arrow realizes pen on specified model intervals/framings (`Plot`). -/
abbrev Cruise {s t : Slot} {a b : Mode}
    (f : (z.hull s p a).obj ⟶ₕ (z.hull t p b).obj) (r : z.Pen p) :=
  Plot (z.hull s p a) (z.hull t p b) f
    (z.stern s a) (z.bowtop s a) (z.stern t b) (z.bowtop t b) r

lemma plot_sail (hp : z.Has p) (hs : z.Live s) (ht : z.Live t)
    (ha : z.Valid a) (hb : z.Valid b) (h : r.Sends (z.berth s a) (z.berth t b)) :
    z.Cruise (z.sail s t p a b r) r := by
  have : Plot _ _ (z.sail s t p a b r) _ _ _ _ r :=
    plot_render ⟨hs,ht⟩ hp
      ((Wind.sends ..).mpr (by rwa [z.stow_valid ha,z.stow_valid hb]))
      ((Wind.sends ..).mpr (by rwa [z.stow_valid ha,z.stow_valid hb]))
  rwa [z.stow_valid ha,z.stow_valid hb] at this

variable (hp : z.Has p) (hs : z.Live s)
variable (ha : z.Valid a) (hb : z.Valid b)

/-- Restriction (single). -/
def clipHull (s t p a) := z.sail s t p a a 1
/-- Restriction (double). -/
def clipHull₂ (s t p) := z.sail₂ s t p 1

theorem legal_clipHull : Legal z.clipHull := by unfold clipHull; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app
                                                  (Plot.app (Plot.app (legal_sail z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                  (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app
                                                  (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3) a_3) (Transfer.Prog.plot_read
  ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Rod (ρ.1.2 ρ.1.1.1.1.2) ρ.2 ρ.2) (fun ρ => Atlas.Rod.id)
  (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (Transfer.Prog.plot_push
  ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
  (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (legal_auto z.n J_3)) (legal_auto z.bar J_3)) (legal_auto (maps z.toParams) J_3))
  (legal_auto z.L J_3)))
theorem legal_clipHull₂ : Legal z.clipHull₂ := by unfold clipHull₂; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (legal_sail₂ z J_2) (Plot.app
                                                    (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                    (plot_id J_2)))) a_2) (Transfer.Prog.plot_read ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
  (fun ρ => Atlas.Rod (ρ.1.2 ρ.1.1.1.1.2) ρ.2 ρ.2) (fun ρ => Atlas.Rod.id) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ =>
  Type) (Transfer.Prog.plot_push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ =>
  Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J_2) a_2) (legal_auto z.n J_2)) (legal_auto z.bar J_2)) (legal_auto (maps z.toParams) J_2))
  (legal_auto z.L J_2)))

include hp hs
lemma plot_clipHull₂ (l : t ≤ s) : z.Cruise₂ (z.clipHull₂ s t p) 1 :=
  z.plot_sail₂ hp hs (hs.mono l) (Rod.sends_one.mpr (z.berth_mono l _))

include ha
lemma plot_clipHull (l : t ≤ s) : z.Cruise (z.clipHull s t p a) 1 :=
  z.plot_sail hp hs (hs.mono l) ha ha (Rod.sends_one.mpr (z.berth_mono l _))

lemma clipHull_self : z.clipHull s s p a = Hom.id _ :=
  (z.plot_clipHull hp hs ha le_rfl).eq (z.model_hull hp hs ha).idPlot rfl

lemma clipHull_comp {u} (l : t ≤ s) (k : u ≤ t) :
    (z.clipHull t u p a).comp (z.clipHull s t p a) = z.clipHull s u p a :=
  ((z.plot_clipHull hp (hs.mono l) ha k).comp (z.plot_clipHull hp hs ha l)).eq
    (z.plot_clipHull hp hs ha (k.trans l)) (one_mul _)

lemma clipHull_surj (l : t ≤ s) : (z.clipHull s t p a).Surjective := by
  refine (z.plot_clipHull hp hs ha l).surj
    (z.model_hull hp hs ha) (z.model_hull hp (hs.mono l) ha) ?_
  rw [Rod.one_send,bowtop, ← z.berth_pad l a, Wind.sup,ghost_wind]
  exact sup_le le_sup_right ((z.ghost_stern ..).trans le_sup_left)

end Boat
end OAI.NumberTheory.RankCircuits.Square
