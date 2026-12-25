-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Glass

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {z} {s t : Slot} {k : ℕˢ}

namespace Axis
variable (h : z.SplitJoint s t p)
include h

lemma polaris_stern (g : z.stroke 1 ◃ z.plain (p := p) s ≤ z.slit s t) :
    (z.polaris (p := p) s t).Sends (z.stern s .canon) (z.rimLens s t) := by
  rw [← Rod.pull_iff,rimLens,Wind.pull_blow,h.pull_polaris,stern,
    ← z.stroke_four_two,Wind.swap, Wind.le_iff]
  exact (z.stroke_anti (by norm_num : (1:ℕˢ) ≤ 4) _).trans g

lemma polaris_bow :
    (z.polaris (p := p) s t).Sends (z.bowtop s .canon) (z.ovalLens s t) :=
  (Wind.sends ..).mpr h.sends_polaris

lemma polaris_full :
    z.ovalLens (p := p) s t ≤
      z.rimLens s t ⊔ (z.polaris s t).send (z.bowtop s .canon) := by
  rw [ovalLens,rimLens,bowtop,Wind.send_blow,← Wind.sup,Wind.le_iff]
  exact h.polaris_onto

end Axis

namespace LensOnAir
variable (h : z.LensOnAir s t p)
include h

lemma portSide :
    Model (z.hull s p .canon) (z.stern (p := p) s .canon) (z.bowtop s .canon) := by
  obtain ⟨_,h⟩ := h; exact z.model_hull h.has h.low z.valid_canon

lemma starSide :
    Model (z.hull t p .canon) (z.stern (p := p) t .canon) (z.bowtop t .canon) := by
  obtain ⟨_,h⟩ := h; exact z.model_hull h.has h.high z.valid_canon

end LensOnAir

variable (z)

/-- Projection from low slot via CRT selector. -/
def sightLo (s t : Slot) (p : HPrime) :
    (z.hull s p .canon).obj ⟶ₕ (z.glass s t p).obj :=
  render (z.LensOnAir s t p) _ _ _ _ _ _ (z.polaris s t)
    (fun h _ => ⟨h.portSide.fits,h.glass⟩)

def sightAux (s t : Slot) (p : HPrime) :
    (z.hull t p .canon).obj ⟶ₕ (z.glass s t p).obj :=
  render (z.LensOnAir s t p) _ _ _ _ _ _ (z.polaris t s)
    (fun h _ => ⟨h.starSide.fits,h.glass'⟩)

/-- The high branch uses the opposite sign. -/
def sightHi (s t p) := -(z.sightAux s t p)

set_option maxRecDepth 100000 in
theorem legal_sightLo : Legal z.sightLo := by unfold sightLo; (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1 qi2
                                                                        let q6 := internalSpace Dyn
                                                                        let q26 := z.toParams
                                                                        let q27 := q26.toSettings
                                                                        let q28 := q27.L
                                                                        let q31 := fun (ρ : PUnit.{1}) => StationField
                                                                        let q38 := fun (ρ : (_ : (_ : (_ : Sigma q31) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                                        let q51 := fun (ρ : Sigma q38) => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ
                                                                        let q53 := fun (ρ : (_ : Sigma q38) × Type) => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)
                                                                        let q55 := fun (ρ : (_ : (_ : Sigma q38) × Type) × Type) => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2
                                                                        let q61 := fun (ρ : Sigma q55) => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2
                                                                        let q129 := (Chassis.H z.toChassis).zoneSpace
                                                                        have q137 := fun (q130 : Slot) (q131 : Slot) (q132 : HPrime) (q133 : LensOnAir z q130 q131 q132) (q134 : Settings.Has q27 q132) =>
                                                                          have q135 := (@Model.fits qi1 _ _ _ _ _ (@LensOnAir.portSide qi1 _ qi2 _ _ _ q133) :); (And.intro q135 (@LensOnAir.glass qi1 _ qi2 _ _ _ q133) :)
                                                                        let q141 := Space.hom q6 q129
                                                                        exact fun (q1 : Probe) => have q143 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : NSA.Plot q4) => have q140 := (fun
                                                                          (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Slot) (q10 : NSA.Plot q9) =>
                                                                          have q138 : (∀ (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → HPrime), NSA.Plot q13 → NSA.Plot fun i => render (LensOnAir z (q4
                                                                            (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i)) (hull z (q4 (ieval q8 (ieval q12 i))) (q13 i) Mode.canon) (glass z (q4 (ieval q8 (ieval q12 i))) (q9
                                                                            (ieval q12 i)) (q13 i)) (stern z (q4 (ieval q8 (ieval q12 i))) Mode.canon) (bowtop z (q4 (ieval q8 (ieval q12 i))) Mode.canon) (rimLens z (q4 (ieval q8
                                                                            (ieval q12 i))) (q9 (ieval q12 i))) (ovalLens z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i))) (polaris q26 (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)))
                                                                            ((fun i => q137 (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i)) i)) := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj))
                                                                          (q13 : NSA.Obj.El q11.obj → HPrime) (q14 : NSA.Plot q13) => have q15 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q16 := (Plot.app
                                                                          (@legal_ieval_const q7.obj q2.obj q8 q11) q15 :); have q17 := (Plot.app (@legal_LensOnAir qi1 _ qi2 q11) (Plot.app (Plot.asLegal q5 q11) q16) :);
                                                                          have q18 := (Plot.app q17 (Plot.app (Plot.asLegal q10 q11) q15) :); have q19 := (Plot.app (Plot.app (@legal_render qi1 _ qi2 q11) q14) (Plot.app q18 q14) :);
                                                                          have q20 := (Plot.app (@legal_hull qi1 _ qi2 q11) (Plot.app (Plot.asLegal q5 q11) q16) :); have q21 := (@legal_auto _ _ _ (instAllLegalEl
                                                                          (fixed Gauge)) Mode.canon q11 :); have q22 := (Plot.app (@legal_glass qi1 _ qi2 q11) (Plot.app (Plot.asLegal q5 q11) q16) :); have q23 := (Plot.app q22 (Plot.app
                                                                          (Plot.asLegal q10 q11) q15) :); have q24 := (Plot.app (Plot.app q19 (Plot.app (Plot.app q20 q14) q21)) (Plot.app q23 q14) :); have q30 := (fun
                                                                          (q25 : NSA.Obj.El q11.obj) => @Rod.send._proof_1 qi1 q26 (q13 q25) q28 q28 (Wind.pen (stroke q26 6)) (berth q26 (q4 (ieval q8 (ieval q12 q25))) Mode.canon) :);
                                                                          have q32 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q31)))) (Transfer.Prog.push PUnit.{1} q31 (fixed StationField) Transfer.Prog.empty q26.k) q11 :);
                                                                          have q33 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q32 q14 :); have q34 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) q27.n q11 :);
                                                                          have q35 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) q27.bar q11 :); have q36 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ =>
                                                                          ℕ) q33 q34) q35 :); have q37 := (@legal_auto _ _ _ (@instAllLegalEl _) (maps q26) q11 :); have q39 := (@legal_auto _ _ _ (instAllLegalEl
                                                                          (GermKit.U.standard Type)) q28 q11 :); have q40 := (Transfer.Prog.plot_push _ (fun ρ => Type) (Transfer.Prog.plot_push _ q38 q36 q37) q39 :);
                                                                          have q41 := (Transfer.Prog.plot_push _ (fun ρ => Type) q40 q39 :); have q44 := (fun (q42 : NSA.Obj.El q11.obj) => @Wind.pen._proof_1 qi1 q26 (q13 q42)
                                                                          (stroke q26 6) :); have q46 := (fun (q45 : NSA.Obj.El q11.obj) => @gust._proof_1 qi1 q26 (q13 q45) (rhythm q26 6) :); have q48 := (fun (q47 : NSA.Obj.El q11.obj) =>
                                                                          @rhythm._proof_1 qi1 q26 (q13 q47) 6 :); have q49 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 6 q11 :); have q50 := (Transfer.Prog.plot_push _ (fun ρ => ℕ)
                                                                          (Transfer.Prog.plot_push _ q38 q36 q37) q49 :); have q52 := (@Transfer.Prog.plot_push _ _ q51 _ _ (fun i => rhythm q26 6) (Transfer.Prog.plot_push _ q38 q36 q37)
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q50) :); have q54 := (@Transfer.Prog.plot_push _ _ q53 _ _ (fun i => stroke q26 6) (@Transfer.Prog.plot_push q11 _ _ _ _ _
                                                                          (Transfer.Prog.plot_push _ q38 q36 q37) q39) (@Transfer.Prog.plot_read _ _ _ _ _ _ q46 q52) :); have q56 := (@Transfer.Prog.plot_push _ _ q55 _ _ (fun i => Wind.pen
                                                                          (stroke q26 6)) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q54) :); have q59 := (fun (q57 : NSA.Obj.El q11.obj) => @berth._proof_1 qi1 q26 (q13 q57) (q4 (ieval q8
                                                                          (ieval q12 q57))) Mode.canon :); have q60 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 (@Transfer.Prog.plot_push q11 _ _ _ _ _ (@Transfer.Prog.plot_push q11 _ _ _ _ _
                                                                          (@Transfer.Prog.plot_push q11 _ _ _ _ _ (Transfer.Prog.plot_push _ q38 q36 q37) q39) (Plot.app (Plot.asLegal q5 q11) q16)) q21) :);
                                                                          let q62 : ((i : NSA.Obj.El q11.obj) → soil q26 (q13 i)) := fun i => berth q26 (q4 (ieval q8 (ieval q12 i))) Mode.canon;
                                                                          have q63 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 (@Transfer.Prog.plot_push _ _ q61 _ _ q62 q56 q60) :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ q24 (fun i =>
                                                                          stern z (q4 (ieval q8 (ieval q12 i))) Mode.canon) q63 :); have q67 := (fun (q65 : NSA.Obj.El q11.obj) => @Rod.send._proof_1 qi1 q26 (q13 q65) q28 q28 (Wind.pen
                                                                          (stroke q26 2)) (berth q26 (q4 (ieval q8 (ieval q12 q65))) Mode.canon) :); have q70 := (fun (q68 : NSA.Obj.El q11.obj) => @Wind.pen._proof_1 qi1 q26 (q13 q68)
                                                                          (stroke q26 2) :); have q72 := (fun (q71 : NSA.Obj.El q11.obj) => @gust._proof_1 qi1 q26 (q13 q71) (rhythm q26 2) :); have q74 := (fun (q73 : NSA.Obj.El q11.obj) =>
                                                                          @rhythm._proof_1 qi1 q26 (q13 q73) 2 :); have q75 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 2 q11 :); have q76 := (Transfer.Prog.plot_push _ (fun ρ => ℕ)
                                                                          (Transfer.Prog.plot_push _ q38 q36 q37) q75 :); have q77 := (@Transfer.Prog.plot_push _ _ q51 _ _ (fun i => rhythm q26 2) (Transfer.Prog.plot_push _ q38 q36 q37)
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q74 q76) :); have q78 := (@Transfer.Prog.plot_push _ _ q53 _ _ (fun i => stroke q26 2) (@Transfer.Prog.plot_push q11 _ _ _ _ _
                                                                          (Transfer.Prog.plot_push _ q38 q36 q37) q39) (@Transfer.Prog.plot_read _ _ _ _ _ _ q72 q77) :); have q79 := (@Transfer.Prog.plot_push _ _ q55 _ _ (fun i => Wind.pen
                                                                          (stroke q26 2)) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q70 q78) :); have q80 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q67
                                                                          (@Transfer.Prog.plot_push _ _ q61 _ _ q62 q79 q60) :); have q81 := (@Plot.app _ _ _ _ _ _ _ _ q64 (fun i => bowtop z (q4 (ieval q8 (ieval q12 i))) Mode.canon) q80 :);
                                                                          have q84 := (fun (q82 : NSA.Obj.El q11.obj) => @Rod.send._proof_1 qi1 q26 (q13 q82) q28 q28 (Wind.pen (stroke q26 2)) (joint q26 (q4 (ieval q8 (ieval q12 q82))) (q9
                                                                          (ieval q12 q82))) :); have q87 := (fun (q85 : NSA.Obj.El q11.obj) => @Wind.pen._proof_1 qi1 q26 (q13 q85) (stroke q26 2) :); have q89 := (fun
                                                                          (q88 : NSA.Obj.El q11.obj) => @gust._proof_1 qi1 q26 (q13 q88) (rhythm q26 2) :); have q91 := (fun (q90 : NSA.Obj.El q11.obj) => @rhythm._proof_1 qi1 q26
                                                                          (q13 q90) 2 :); have q92 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 2 q11 :); have q93 := (Transfer.Prog.plot_push _ (fun ρ => ℕ)
                                                                          (Transfer.Prog.plot_push _ q38 q36 q37) q92 :); have q94 := (@Transfer.Prog.plot_push _ _ q51 _ _ (fun i => rhythm q26 2) (Transfer.Prog.plot_push _ q38 q36 q37)
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q91 q93) :); have q95 := (@Transfer.Prog.plot_push _ _ q53 _ _ (fun i => stroke q26 2) (@Transfer.Prog.plot_push q11 _ _ _ _ _
                                                                          (Transfer.Prog.plot_push _ q38 q36 q37) q39) (@Transfer.Prog.plot_read _ _ _ _ _ _ q89 q94) :); have q96 := (@Transfer.Prog.plot_push _ _ q55 _ _ (fun i => Wind.pen
                                                                          (stroke q26 2)) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q87 q95) :); have q99 := (fun (q97 : NSA.Obj.El q11.obj) => @joint._proof_1 qi1 q26 (q13 q97) (q4 (ieval q8
                                                                          (ieval q12 q97))) (q9 (ieval q12 q97)) :); have q100 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q99 (@Transfer.Prog.plot_push q11 _ _ _ _ _
                                                                          (@Transfer.Prog.plot_push q11 _ _ _ _ _ (@Transfer.Prog.plot_push q11 _ _ _ _ _ (Transfer.Prog.plot_push _ q38 q36 q37) q39) (Plot.app (Plot.asLegal q5 q11) q16))
                                                                          (Plot.app (Plot.asLegal q10 q11) q15)) :); have q101 := (@Transfer.Prog.plot_push _ _ q61 _ _ (fun i => joint q26 (q4 (ieval q8 (ieval q12 i))) (q9
                                                                          (ieval q12 i))) q96 q100 :); have q102 := (@Plot.app _ _ _ _ _ _ _ _ q81 (fun i => rimLens z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)))
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q84 q101) :); have q105 := (fun (q103 : NSA.Obj.El q11.obj) => @Rod.send._proof_1 qi1 q26 (q13 q103) q28 q28 (Wind.pen
                                                                          (stroke q26 2)) (freejoint q26 (q4 (ieval q8 (ieval q12 q103))) (q9 (ieval q12 q103))) :); have q108 := (fun (q106 : NSA.Obj.El q11.obj) =>
                                                                          @instMinLand._proof_1 qi1 q26 (q13 q106) q28 (plain q26 (q4 (ieval q8 (ieval q12 q106)))) (plain q26 (q9 (ieval q12 q106))) :); have q111 := (fun
                                                                          (q109 : NSA.Obj.El q11.obj) => @berth._proof_1 qi1 q26 (q13 q109) (q9 (ieval q12 q109)) Mode.canon :); have q112 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q111
                                                                          (@Transfer.Prog.plot_push q11 _ _ _ _ _ (@Transfer.Prog.plot_push q11 _ _ _ _ _ (@Transfer.Prog.plot_push q11 _ _ _ _ _ (Transfer.Prog.plot_push _ q38 q36 q37) q39)
                                                                          (Plot.app (Plot.asLegal q10 q11) q15)) q21) :); have q113 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ (fun i => plain q26 (q4
                                                                          (ieval q8 (ieval q12 i)))) q40 q60 :); have q114 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) _ _ (fun i => plain q26 (q9
                                                                          (ieval q12 i))) q113 q112 :); have q115 := (Transfer.Prog.plot_push _ q61 q96 (@Transfer.Prog.plot_read _ _ _ _ _ _ q108 q114) :);
                                                                          have q116 := (@Plot.app _ _ _ _ _ _ _ _ q102 (fun i => ovalLens z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)))
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q105 q115) :); have q119 := (fun (q117 : NSA.Obj.El q11.obj) => @polaris._proof_1 qi1 q26 (q13 q117) (q4 (ieval q8
                                                                          (ieval q12 q117))) (q9 (ieval q12 q117)) :); have q120 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q119 (@Transfer.Prog.plot_push q11 _ _ _ _ _
                                                                          (@Transfer.Prog.plot_push q11 _ _ _ _ _ (@Transfer.Prog.plot_push q11 _ _ _ _ _ (Transfer.Prog.plot_push _ q38 q36 q37) q39) (Plot.app (Plot.asLegal q5 q11) q16))
                                                                          (Plot.app (Plot.asLegal q10 q11) q15)) :); have q121 := (@Plot.app _ _ _ _ _ _ _ _ q116 (fun i => polaris q26 (q4 (ieval q8 (ieval q12 i))) (q9
                                                                          (ieval q12 i))) q120 :); have q127 := (fun (q122 : NSA.Obj.El q11.obj) => fun (q123 : LensOnAir z (q4 (ieval q8 (ieval q12 q122))) (q9 (ieval q12 q122)) (q13 q122))
                                                                          (q124 : Settings.Has q27 (q13 q122)) => And.intro (@Model.fits qi1 z _ _ _ _ (@LensOnAir.portSide qi1 z qi2 _ _ _ q123)) (@LensOnAir.glass qi1 _ qi2 _ _ _ q123) :);
                                                                          (@Plot.app _ _ _ _ _ _ _ _ q121 q127 (@plot_proof q11 _ q127) :) :); (@plot_fun q7 (fun i => HPrime) (fun i x => Hom (Stage.obj (hull z (q4
                                                                          (ieval q8 i)) x Mode.canon)) (Stage.obj (glass z (q4 (ieval q8 i)) (q9 i) x))) q6 q129 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => Hom.instLawZoneSpace)
                                                                          (fun i p => render (LensOnAir z (q4 (ieval q8 i)) (q9 i) p) (hull z (q4 (ieval q8 i)) p Mode.canon) (glass z (q4 (ieval q8 i)) (q9 i) p) (stern z (q4
                                                                          (ieval q8 i)) Mode.canon) (bowtop z (q4 (ieval q8 i)) Mode.canon) (rimLens z (q4 (ieval q8 i)) (q9 i)) (ovalLens z (q4 (ieval q8 i)) (q9 i)) (polaris q26 (q4
                                                                          (ieval q8 i)) (q9 i)) (q137 (q4 (ieval q8 i)) (q9 i) p)) q138 :) :); (@plot_fun q2 (fun i => Slot) (fun i x => (p : HPrime) → Hom (Stage.obj (hull z
                                                                          (q4 i) p Mode.canon)) (Stage.obj (glass z (q4 i) x p))) q6 q141 (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i t p => render
                                                                          (LensOnAir z (q4 i) t p) (hull z (q4 i) p Mode.canon) (glass z (q4 i) t p) (stern z (q4 i) Mode.canon) (bowtop z (q4 i) Mode.canon) (rimLens z (q4 i) t) (ovalLens z
                                                                          (q4 i) t) (polaris q26 (q4 i) t) (q137 (q4 i) t p)) q140 :) :);
                                                                          (@plot_fun q1 (fun i => Slot) (fun i x => (t : Slot) → (p : HPrime) → Hom (Stage.obj (hull z x p Mode.canon)) (Stage.obj (glass z x t p))) q6 (Space.hom q6 q141)
                                                                             (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s t p => render (LensOnAir z s t p) (hull z s p Mode.canon) (glass z s t p)
                                                                             (stern z s Mode.canon) (bowtop z s Mode.canon) (rimLens z s t) (ovalLens z s t) (polaris q26 s t) (q137 s t p)) q143 :))
set_option maxRecDepth 100000 in
theorem legal_sightAux : Legal z.sightAux := by unfold sightAux; (set_option backward.isDefEq.respectTransparency false in
                                                                           rename_i qi1 qi2
                                                                           let q6 := internalSpace Dyn
                                                                           let q26 := z.toParams
                                                                           let q27 := q26.toSettings
                                                                           let q28 := q27.L
                                                                           let q31 := fun (ρ : PUnit.{1}) => StationField
                                                                           let q38 := fun (ρ : (_ : (_ : (_ : Sigma q31) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                                           let q51 := fun (ρ : Sigma q38) => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ
                                                                           let q53 := fun (ρ : (_ : Sigma q38) × Type) => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)
                                                                           let q55 := fun (ρ : (_ : (_ : Sigma q38) × Type) × Type) => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2
                                                                           let q61 := fun (ρ : Sigma q55) => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2
                                                                           let q130 := (Chassis.H z.toChassis).zoneSpace
                                                                           have q138 := fun (q131 : Slot) (q132 : Slot) (q133 : HPrime) (q134 : LensOnAir z q131 q132 q133) (q135 : Settings.Has q27 q133) =>
                                                                             have q136 := (@Model.fits qi1 _ _ _ _ _ (@LensOnAir.starSide qi1 _ qi2 _ _ _ q134) :); (And.intro q136 (@LensOnAir.glass' qi1 _ qi2 _ _ _ q134) :)
                                                                           let q142 := Space.hom q6 q130
                                                                           exact fun (q1 : Probe) => have q144 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : NSA.Plot q4) =>
                                                                             have q141 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Slot) (q10 : NSA.Plot q9) =>
                                                                             have q139 : (∀ (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → HPrime), NSA.Plot q13 → NSA.Plot fun i => render (LensOnAir z (q4
                                                                               (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i)) (hull z (q9 (ieval q12 i)) (q13 i) Mode.canon) (glass z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i))
                                                                               (q13 i)) (stern z (q9 (ieval q12 i)) Mode.canon) (bowtop z (q9 (ieval q12 i)) Mode.canon) (rimLens z (q9 (ieval q12 i)) (q4 (ieval q8 (ieval q12 i))))
                                                                               (ovalLens z (q9 (ieval q12 i)) (q4 (ieval q8 (ieval q12 i)))) (polaris q26 (q9 (ieval q12 i)) (q4 (ieval q8 (ieval q12 i)))) ((fun i => q138 (q4 (ieval q8
                                                                               (ieval q12 i))) (q9 (ieval q12 i)) (q13 i)) i)) := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → HPrime)
                                                                             (q14 : NSA.Plot q13) => have q15 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q16 := (Plot.app
                                                                             (@legal_ieval_const q7.obj q2.obj q8 q11) q15 :); have q17 := (Plot.app (@legal_LensOnAir qi1 _ qi2 q11) (Plot.app (Plot.asLegal q5 q11) q16) :);
                                                                             have q18 := (Plot.app q17 (Plot.app (Plot.asLegal q10 q11) q15) :); have q19 := (Plot.app (Plot.app (@legal_render qi1 _ qi2 q11) q14) (Plot.app q18 q14) :);
                                                                             have q20 := (Plot.app (@legal_hull qi1 _ qi2 q11) (Plot.app (Plot.asLegal q10 q11) q15) :); have q21 := (@legal_auto _ _ _ (instAllLegalEl
                                                                             (fixed Gauge)) Mode.canon q11 :); have q22 := (Plot.app (@legal_glass qi1 _ qi2 q11) (Plot.app (Plot.asLegal q5 q11) q16) :); have q23 := (Plot.app q22 (Plot.app
                                                                             (Plot.asLegal q10 q11) q15) :); have q24 := (Plot.app (Plot.app q19 (Plot.app (Plot.app q20 q14) q21)) (Plot.app q23 q14) :); have q30 := (fun
                                                                             (q25 : NSA.Obj.El q11.obj) => @Rod.send._proof_1 qi1 q26 (q13 q25) q28 q28 (Wind.pen (stroke q26 6)) (berth q26 (q9 (ieval q12 q25)) Mode.canon) :);
                                                                             have q32 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q31)))) (Transfer.Prog.push PUnit.{1} q31
                                                                             (fixed StationField) Transfer.Prog.empty q26.k) q11 :); have q33 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q32 q14 :); have q34 := (@legal_auto _ _ _
                                                                             (instAllLegalEl (fixed ℕ)) q27.n q11 :); have q35 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) q27.bar q11 :); have q36 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                             ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q33 q34) q35 :); have q37 := (@legal_auto _ _ _ (@instAllLegalEl _) (maps q26) q11 :); have q39 := (@legal_auto _ _ _
                                                                             (instAllLegalEl (GermKit.U.standard Type)) q28 q11 :); have q40 := (Transfer.Prog.plot_push _ (fun ρ => Type) (Transfer.Prog.plot_push _ q38 q36 q37) q39 :);
                                                                             have q41 := (Transfer.Prog.plot_push _ (fun ρ => Type) q40 q39 :); have q44 := (fun (q42 : NSA.Obj.El q11.obj) => @Wind.pen._proof_1 qi1 q26 (q13 q42)
                                                                             (stroke q26 6) :); have q46 := (fun (q45 : NSA.Obj.El q11.obj) => @gust._proof_1 qi1 q26 (q13 q45) (rhythm q26 6) :); have q48 := (fun
                                                                             (q47 : NSA.Obj.El q11.obj) => @rhythm._proof_1 qi1 q26 (q13 q47) 6 :); have q49 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 6 q11 :);
                                                                             have q50 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ q38 q36 q37) q49 :); have q52 := (@Transfer.Prog.plot_push _ _ q51 _ _ (fun i =>
                                                                             rhythm q26 6) (Transfer.Prog.plot_push _ q38 q36 q37) (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q50) :); have q54 := (@Transfer.Prog.plot_push _ _ q53 _ _
                                                                             (fun i => stroke q26 6) (@Transfer.Prog.plot_push q11 _ _ _ _ _ (Transfer.Prog.plot_push _ q38 q36 q37) q39) (@Transfer.Prog.plot_read _ _ _ _ _ _ q46 q52) :);
                                                                             have q56 := (@Transfer.Prog.plot_push _ _ q55 _ _ (fun i => Wind.pen (stroke q26 6)) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q54) :); have q59 := (fun
                                                                             (q57 : NSA.Obj.El q11.obj) => @berth._proof_1 qi1 q26 (q13 q57) (q9 (ieval q12 q57)) Mode.canon :); have q60 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q59
                                                                             (@Transfer.Prog.plot_push q11 _ _ _ _ _ (@Transfer.Prog.plot_push q11 _ _ _ _ _ (@Transfer.Prog.plot_push q11 _ _ _ _ _
                                                                             (Transfer.Prog.plot_push _ q38 q36 q37) q39) (Plot.app (Plot.asLegal q10 q11) q15)) q21) :);
                                                                             let q62 : ((i : NSA.Obj.El q11.obj) → soil q26 (q13 i)) := fun i => berth q26 (q9 (ieval q12 i)) Mode.canon; have q63 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q30
                                                                             (@Transfer.Prog.plot_push _ _ q61 _ _ q62 q56 q60) :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ q24 (fun i => stern z (q9 (ieval q12 i)) Mode.canon) q63 :);
                                                                             have q67 := (fun (q65 : NSA.Obj.El q11.obj) => @Rod.send._proof_1 qi1 q26 (q13 q65) q28 q28 (Wind.pen (stroke q26 2)) (berth q26 (q9
                                                                             (ieval q12 q65)) Mode.canon) :); have q70 := (fun (q68 : NSA.Obj.El q11.obj) => @Wind.pen._proof_1 qi1 q26 (q13 q68) (stroke q26 2) :); have q72 := (fun
                                                                             (q71 : NSA.Obj.El q11.obj) => @gust._proof_1 qi1 q26 (q13 q71) (rhythm q26 2) :); have q74 := (fun (q73 : NSA.Obj.El q11.obj) => @rhythm._proof_1 qi1 q26
                                                                             (q13 q73) 2 :); have q75 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 2 q11 :); have q76 := (Transfer.Prog.plot_push _ (fun ρ => ℕ)
                                                                             (Transfer.Prog.plot_push _ q38 q36 q37) q75 :); have q77 := (@Transfer.Prog.plot_push _ _ q51 _ _ (fun i => rhythm q26 2) (Transfer.Prog.plot_push _ q38 q36 q37)
                                                                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q74 q76) :); have q78 := (@Transfer.Prog.plot_push _ _ q53 _ _ (fun i => stroke q26 2)
                                                                             (@Transfer.Prog.plot_push q11 _ _ _ _ _ (Transfer.Prog.plot_push _ q38 q36 q37) q39) (@Transfer.Prog.plot_read _ _ _ _ _ _ q72 q77) :);
                                                                             have q79 := (@Transfer.Prog.plot_push _ _ q55 _ _ (fun i => Wind.pen (stroke q26 2)) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q70 q78) :);
                                                                             have q80 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 (@Transfer.Prog.plot_push _ _ q61 _ _ q62 q79 q60) :); have q81 := (@Plot.app _ _ _ _ _ _ _ _ q64 (fun i =>
                                                                             bowtop z (q9 (ieval q12 i)) Mode.canon) q80 :); have q84 := (fun (q82 : NSA.Obj.El q11.obj) => @Rod.send._proof_1 qi1 q26 (q13 q82) q28 q28 (Wind.pen
                                                                             (stroke q26 2)) (joint q26 (q9 (ieval q12 q82)) (q4 (ieval q8 (ieval q12 q82)))) :); have q87 := (fun (q85 : NSA.Obj.El q11.obj) => @Wind.pen._proof_1 qi1 q26
                                                                             (q13 q85) (stroke q26 2) :); have q89 := (fun (q88 : NSA.Obj.El q11.obj) => @gust._proof_1 qi1 q26 (q13 q88) (rhythm q26 2) :); have q91 := (fun
                                                                             (q90 : NSA.Obj.El q11.obj) => @rhythm._proof_1 qi1 q26 (q13 q90) 2 :); have q92 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 2 q11 :);
                                                                             have q93 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ q38 q36 q37) q92 :); have q94 := (@Transfer.Prog.plot_push _ _ q51 _ _ (fun i =>
                                                                             rhythm q26 2) (Transfer.Prog.plot_push _ q38 q36 q37) (@Transfer.Prog.plot_read _ _ _ _ _ _ q91 q93) :); have q95 := (@Transfer.Prog.plot_push _ _ q53 _ _
                                                                             (fun i => stroke q26 2) (@Transfer.Prog.plot_push q11 _ _ _ _ _ (Transfer.Prog.plot_push _ q38 q36 q37) q39) (@Transfer.Prog.plot_read _ _ _ _ _ _ q89 q94) :);
                                                                             have q96 := (@Transfer.Prog.plot_push _ _ q55 _ _ (fun i => Wind.pen (stroke q26 2)) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q87 q95) :); have q99 := (fun
                                                                             (q97 : NSA.Obj.El q11.obj) => @joint._proof_1 qi1 q26 (q13 q97) (q9 (ieval q12 q97)) (q4 (ieval q8 (ieval q12 q97))) :);
                                                                             have q100 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q99 (@Transfer.Prog.plot_push q11 _ _ _ _ _ (@Transfer.Prog.plot_push q11 _ _ _ _ _
                                                                             (@Transfer.Prog.plot_push q11 _ _ _ _ _ (Transfer.Prog.plot_push _ q38 q36 q37) q39) (Plot.app (Plot.asLegal q10 q11) q15)) (Plot.app
                                                                             (Plot.asLegal q5 q11) q16)) :); have q101 := (@Transfer.Prog.plot_push _ _ q61 _ _ (fun i => joint q26 (q9 (ieval q12 i)) (q4 (ieval q8
                                                                             (ieval q12 i)))) q96 q100 :); have q102 := (@Plot.app _ _ _ _ _ _ _ _ q81 (fun i => rimLens z (q9 (ieval q12 i)) (q4 (ieval q8 (ieval q12 i))))
                                                                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q84 q101) :); have q105 := (fun (q103 : NSA.Obj.El q11.obj) => @Rod.send._proof_1 qi1 q26 (q13 q103) q28 q28 (Wind.pen
                                                                             (stroke q26 2)) (freejoint q26 (q9 (ieval q12 q103)) (q4 (ieval q8 (ieval q12 q103)))) :); have q108 := (fun (q106 : NSA.Obj.El q11.obj) =>
                                                                             @instMinLand._proof_1 qi1 q26 (q13 q106) q28 (plain q26 (q9 (ieval q12 q106))) (plain q26 (q4 (ieval q8 (ieval q12 q106)))) :); have q111 := (fun
                                                                             (q109 : NSA.Obj.El q11.obj) => @berth._proof_1 qi1 q26 (q13 q109) (q4 (ieval q8 (ieval q12 q109))) Mode.canon :);
                                                                             have q112 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q111 (@Transfer.Prog.plot_push q11 _ _ _ _ _ (@Transfer.Prog.plot_push q11 _ _ _ _ _
                                                                             (@Transfer.Prog.plot_push q11 _ _ _ _ _ (Transfer.Prog.plot_push _ q38 q36 q37) q39) (Plot.app (Plot.asLegal q5 q11) q16)) q21) :);
                                                                             have q113 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ (fun i => plain q26 (q9 (ieval q12 i))) q40 q60 :);
                                                                             have q114 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) _ _ (fun i => plain q26 (q4 (ieval q8 (ieval q12 i)))) q113 q112 :);
                                                                             have q115 := (Transfer.Prog.plot_push _ q61 q96 (@Transfer.Prog.plot_read _ _ _ _ _ _ q108 q114) :); have q116 := (@Plot.app _ _ _ _ _ _ _ _ q102 (fun i =>
                                                                             ovalLens z (q9 (ieval q12 i)) (q4 (ieval q8 (ieval q12 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q105 q115) :); have q119 := (fun (q117 : NSA.Obj.El q11.obj) =>
                                                                             @polaris._proof_1 qi1 q26 (q13 q117) (q9 (ieval q12 q117)) (q4 (ieval q8 (ieval q12 q117))) :); have q120 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q119
                                                                             (@Transfer.Prog.plot_push q11 _ _ _ _ _ (@Transfer.Prog.plot_push q11 _ _ _ _ _ (@Transfer.Prog.plot_push q11 _ _ _ _ _
                                                                             (Transfer.Prog.plot_push _ q38 q36 q37) q39) (Plot.app (Plot.asLegal q10 q11) q15)) (Plot.app (Plot.asLegal q5 q11) q16)) :);
                                                                             have q121 := (@Plot.app _ _ _ _ _ _ _ _ q116 (fun i => polaris q26 (q9 (ieval q12 i)) (q4 (ieval q8 (ieval q12 i)))) q120 :); have q128 := (fun
                                                                             (q122 : NSA.Obj.El q11.obj) => fun (q123 : LensOnAir z (q4 (ieval q8 (ieval q12 q122))) (q9 (ieval q12 q122)) (q13 q122)) (q124 : Settings.Has q27 (q13 q122)) =>
                                                                             have q125 := (@Model.fits qi1 _ _ _ _ _ (@LensOnAir.starSide qi1 _ qi2 _ _ _ q123) :); (And.intro q125 (@LensOnAir.glass' qi1 _ qi2 _ _ _ q123) :) :);
                                                                             (@Plot.app _ _ _ _ _ _ _ _ q121 q128 (@plot_proof q11 _ q128) :) :); (@plot_fun q7 (fun i => HPrime) (fun i x => Hom (Stage.obj (hull z (q9 i) x Mode.canon))
                                                                             (Stage.obj (glass z (q4 (ieval q8 i)) (q9 i) x))) q6 q130 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => Hom.instLawZoneSpace) (fun i p => render
                                                                             (LensOnAir z (q4 (ieval q8 i)) (q9 i) p) (hull z (q9 i) p Mode.canon) (glass z (q4 (ieval q8 i)) (q9 i) p) (stern z (q9 i) Mode.canon) (bowtop z (q9 i) Mode.canon)
                                                                             (rimLens z (q9 i) (q4 (ieval q8 i))) (ovalLens z (q9 i) (q4 (ieval q8 i))) (polaris q26 (q9 i) (q4 (ieval q8 i))) (q138 (q4 (ieval q8 i)) (q9 i) p)) q139 :) :);
                                                                             (@plot_fun q2 (fun i => Slot) (fun i x => (p : HPrime) → Hom (Stage.obj (hull z x p Mode.canon)) (Stage.obj (glass z (q4 i) x p))) q6 q142 (fun i =>
                                                                             instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i t p => render (LensOnAir z (q4 i) t p) (hull z t p Mode.canon) (glass z (q4 i) t p)
                                                                             (stern z t Mode.canon) (bowtop z t Mode.canon) (rimLens z t (q4 i)) (ovalLens z t (q4 i)) (polaris q26 t (q4 i)) (q138 (q4 i) t p)) q141 :) :);
                                                                             (@plot_fun q1 (fun i => Slot) (fun i x => (t : Slot) → (p : HPrime) → Hom (Stage.obj (hull z t p Mode.canon)) (Stage.obj (glass z x t p))) q6 (Space.hom q6 q142)
                                                                                (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s t p => render (LensOnAir z s t p) (hull z t p Mode.canon)
                                                                                (glass z s t p) (stern z t Mode.canon) (bowtop z t Mode.canon) (rimLens z t s) (ovalLens z t s) (polaris q26 t s) (q138 s t p)) q144 :))
theorem legal_sightHi : Legal z.sightHi := by unfold sightHi; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Hom.legal_neg J_2) (Plot.app (Stage.legal_obj J_2)
                                                (Plot.app (Plot.app (Plot.app (legal_hull z J_2) (Plot.app (Plot.asLegal ‹NSA.Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹NSA.Plot x_2›)
                                                (legal_auto Mode.canon J_2)))) (Plot.app (Stage.legal_obj J_2) (Plot.app (Plot.app (Plot.app (legal_glass z J_2) (Plot.app (Plot.asLegal ‹NSA.Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
                                                (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹NSA.Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹NSA.Plot x_2›))) (Plot.app (Plot.app
  (Plot.app (legal_sightAux z J_2) (Plot.app (Plot.asLegal ‹NSA.Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹NSA.Plot x_1› J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹NSA.Plot x_2›)

namespace Hinge
variable {z} (h : z.Hinge s t p k)
include h

lemma plot_Lo :
    Plot _ _ (z.sightLo s t p) (z.stern s .canon) (z.bowtop s .canon)
      (z.rimLens s t) (z.ovalLens s t) (z.polaris (p := p) s t) :=
  plot_render h.air h.has (Axis.polaris_stern (z := z) h.split h.stroke_slits.1) (Axis.polaris_bow (z := z) h.split)

lemma plot_aux' :
    Plot _ _ (z.sightAux s t p) (z.stern t .canon) (z.bowtop t .canon)
      (z.rimLens t s) (z.ovalLens t s) (z.polaris (p := p) t s) :=
  plot_render h.air h.has (Axis.polaris_stern (z := z) h.split.swap h.stroke_slits.2)
    (Axis.polaris_bow (z := z) h.split.swap)

lemma plot_aux :
    Plot _ _ (z.sightAux s t p) (z.stern t .canon) (z.bowtop t .canon)
      (z.rimLens s t) (z.ovalLens s t) (z.polaris (p := p) t s) := by
  rw [rim_swap,oval_swap]; exact h.plot_aux'

lemma marks_Lo :
    Marks _ (z.sightLo s t p).ker (z.stroke 2 ◃ z.slit (p := p) s t) := by
  have m := h.plot_Lo.ker
  rwa [rimLens,Wind.pull_blow,h.split.pull_polaris] at m

lemma full_Lo : (z.sightLo s t p).Surjective :=
  h.plot_Lo.surj h.air.portSide h.air.glass (Axis.polaris_full (z := z) h.split)

lemma marks_Hi :
    Marks _ (z.sightHi s t p).ker (z.stroke 2 ◃ z.slit (p := p) t s) := by
  have e : (z.sightHi s t p).ker = (z.sightAux s t p).ker := by
    ext; simp [sightHi,Hom.mem_ker,Hom.neg_apply]
  rw [e]
  have m := h.plot_aux'.ker
  rwa [rimLens,Wind.pull_blow,h.split.swap.pull_polaris] at m

lemma full_Hi : (z.sightHi s t p).Surjective := by
  have g := h.plot_aux'.surj h.air.starSide h.air.glass' (Axis.polaris_full (z := z) h.split.swap)
  intro _ x; obtain ⟨y,e⟩ := g (-x)
  exact ⟨y, by rw [sightHi,Hom.neg_apply,e,neg_neg]⟩
end Hinge

end Boat
end OAI.NumberTheory.RankCircuits.Square
