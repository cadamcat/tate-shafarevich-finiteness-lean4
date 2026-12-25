-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Carry
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Cut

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
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime} {x : ℝˢ}

variable {y w : ℝˢ} {j : ℕˢ}
variable {s t : Slot} {a b : Mode}
variable (hp : z.Has p) (hs : z.Live s)

lemma fits_sea (hp : z.Has p) (hx : z.Strip x) :
    Fits (z.stage₂ p x) (z.sea (p := p)) z.earth := by
  rw [← z.wall_sea]; exact z.master_fits₂ hp hx

/-- Evaluate double section. -/
def launch₂ (s : Slot) (p : HPrime) (x : ℝˢ) :
    (z.stage₂ p x).obj ⟶ₕ (z.hull₂ s p).obj :=
  render (z.Live s ∧ z.Strip x) _ _ _ _ _ _ 1
    (fun h hp => ⟨z.fits_sea hp h.2,z.model_hull₂ hp h.1⟩)

/-- Evaluate middle section. -/
def launch (s : Slot) (p : HPrime) (x : ℝˢ) :
    (z.stageY p x).obj ⟶ₕ (z.hull s p .canon).obj :=
  render (z.Live s ∧ z.Strip x) _ _ _ _ _ _ 1
    (fun h hp => ⟨z.master_fitsY hp h.2,z.model_hull hp h.1 z.valid_canon⟩)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem legal_launch : Legal z.launch := by unfold launch; (set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1 qi2
                                                                     let q6 := internalSpace Dyn
                                                                     let q14 := fixed ℝ
                                                                     let q28 := z.toParams
                                                                     let q30 := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2
                                                                     have q47 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                                     let q50 := q28.toSettings
                                                                     let q61 := q50.L
                                                                     let q64 := fun (ρ : PUnit.{1}) => StationField
                                                                     let q70 := fun (ρ : (_ : (_ : (_ : Sigma q64) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                                     let q75 := fun (ρ : (_ : Sigma q70) × Type) => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2
                                                                     let q90 := fun (ρ : Sigma q70) => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ
                                                                     let q92 := fun (ρ : (_ : Sigma q70) × Type) => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)
                                                                     let q94 := fun (ρ : (_ : (_ : Sigma q70) × Type) × Type) => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2
                                                                     let q115 := fun (ρ : Sigma q94) => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2
                                                                     let q182 := (Chassis.H z.toChassis).zoneSpace
                                                                     have q183 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                     have q191 := fun (q184 : Slot) (q185 : HPrime) (q186 : NSA.Obj.El q14) (q187 : Live q28 q184 ∧ Strip q28 q186) (q188 : Settings.Has q50 q185) =>
                                                                       have q189 := (@master_fitsY qi1 _ qi2 _ _ q188 (@And.right _ _ q187) :); have q190 := (@model_hull qi1 _ qi2 _ _ _ q188 (@And.left _ _ q187) (valid_canon q28) :);
                                                                       (And.intro q189 q190 :)
                                                                     let q195 := Space.hom q6 q182
                                                                     exact fun (q1 : Probe) => have q197 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : NSA.Plot q4) => have q194 := (fun
                                                                       (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : NSA.Plot q9) =>
                                                                       have q192 : (∀ (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El q14), NSA.Plot q13 → NSA.Plot fun i => render (Live q28 (q4
                                                                         (ieval q8 (ieval q12 i))) ∧ Strip q28 (q13 i)) (stageY z (q9 (ieval q12 i)) (q13 i)) (hull z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) Mode.canon) (raise q28
                                                                         (Wind.blow (stroke q28 4) (earth q28))) (raise q28 (earth q28)) (stern z (q4 (ieval q8 (ieval q12 i))) Mode.canon) (bowtop z (q4 (ieval q8
                                                                         (ieval q12 i))) Mode.canon) 1 ((fun i => q191 (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i)) i)) := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                       (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El q14) (q15 : NSA.Plot q13) => have q16 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11)
                                                                       (plot_id q11) :); have q17 := (Plot.app (@legal_render qi1 _ qi2 q11) (Plot.app (Plot.asLegal q10 q11) q16) :); have q18 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                       (Option Unit))) Transfer.Prog.empty q11 :); have q21 := (fun (q19 : NSA.Obj.El q11.obj) => HB.b._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 q19)))) :); have q23 := (fun
                                                                       (q22 : NSA.Obj.El q11.obj) => Slot.I._proof_1 (q4 (ieval q8 (ieval q12 q22))) :); have q24 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q16 :);
                                                                       have q25 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q18 (Plot.app (Plot.asLegal q5 q11) q24) :); have q26 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _
                                                                       (fun i => Slot.I (q4 (ieval q8 (ieval q12 i)))) q18 (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q25) :); have q27 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _
                                                                       (fun i => Slot.b (q4 (ieval q8 (ieval q12 i)))) q18 (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q26) :); have q29 := (@legal_auto _ _ _ (instAllLegalEl q14)
                                                                       (slotCap q28) q11 :); have q31 := (Transfer.Prog.plot_readProp _ q30 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q27 q29) :); have q34 := (fun (q32 : NSA.Obj.El q11.obj) =>
                                                                       @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q4 (ieval q8 (ieval q12 q32)))) :); have q37 := (fun (q35 : NSA.Obj.El q11.obj) => HB.a._proof_1 (Slot.I (q4 (ieval q8
                                                                       (ieval q12 q35)))) :); have q38 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a (q4 (ieval q8 (ieval q12 i)))) q18
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q37 q26) :); have q39 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q18 (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q38) :);
                                                                       have q40 := (Transfer.Prog.plot_readProp _ q30 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q39 q29) :); have q42 := (fun (q41 : NSA.Obj.El q11.obj) => Slot.t._proof_1 (q4
                                                                       (ieval q8 (ieval q12 q41))) :); have q43 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q12 i)))) q18
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q25) :); have q44 := (Transfer.Prog.plot_readProp _ q30 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q43 q29) :);
                                                                       have q45 := (Plot.app (Plot.app (legal_and q11) q31) (Plot.app (Plot.app (legal_and q11) q40) q44) :); have q46 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q11) (fun i =>
                                                                       Live q28 (q4 (ieval q8 (ieval q12 i)))) q45 :); have q48 := (@legal_auto _ _ _ q47 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q14 Transfer.Prog.empty 0) q11 :);
                                                                       have q49 := (Transfer.Prog.plot_readProp _ q30 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q48 q15) :); have q51 := (@legal_auto _ _ _ (instAllLegalEl q14) q50.bar q11 :);
                                                                       have q52 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q18 q15) q51 :); have q53 := (Plot.app (Plot.app (legal_and q11) q49)
                                                                       (Transfer.Prog.plot_readProp _ q30 q52) :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ q46 (fun i => Strip q28 (q13 i)) q53 :); have q55 := (Plot.app
                                                                       (@legal_stageY qi1 _ qi2 q11) (Plot.app (Plot.asLegal q10 q11) q16) :); have q56 := (Plot.app (@legal_hull qi1 _ qi2 q11) (Plot.app (Plot.asLegal q5 q11) q24) :);
                                                                       have q57 := (Plot.app q56 (Plot.app (Plot.asLegal q10 q11) q16) :); have q58 := (@legal_auto _ _ _ (instAllLegalEl (fixed Gauge)) Mode.canon q11 :);
                                                                       have q59 := (Plot.app (Plot.app (Plot.app q17 q54) (Plot.app q55 q15)) (Plot.app q57 q58) :); have q63 := (fun (q60 : NSA.Obj.El q11.obj) =>
                                                                       @instMaxLand._proof_1 qi1 q28 (q9 (ieval q12 q60)) q61 (sea q28) (Wind.blow (stroke q28 2) (Wind.blow (stroke q28 4) (earth q28))) :); have q65 := (@legal_auto _ _ _
                                                                       (instAllLegalEl (fixed (Option (Sigma q64)))) (Transfer.Prog.push PUnit.{1} q64 (fixed StationField) Transfer.Prog.empty q28.k) q11 :);
                                                                       have q66 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q65 (Plot.app (Plot.asLegal q10 q11) q16) :); have q67 := (@legal_auto _ _ _ (instAllLegalEl
                                                                       (fixed ℕ)) q50.n q11 :); have q68 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q66 q67) q51 :); have q69 := (@legal_auto _ _ _
                                                                       (@instAllLegalEl _) (maps q28) q11 :); have q71 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q61 q11 :); have q72 := (Transfer.Prog.plot_push _
                                                                       (fun ρ => Type) (Transfer.Prog.plot_push _ q70 q68 q69) q71 :); have q74 := (fun (q73 : NSA.Obj.El q11.obj) => @sea._proof_1 qi1 q28 (q9 (ieval q12 q73)) q61 :);
                                                                       have q76 := (@Transfer.Prog.plot_push _ _ q75 _ _ (fun i => sea q28) q72 (@Transfer.Prog.plot_read _ _ _ _ _ _ q74 q72) :); have q79 := (fun
                                                                       (q77 : NSA.Obj.El q11.obj) => @Rod.send._proof_1 qi1 q28 (q9 (ieval q12 q77)) q61 q61 (Wind.pen (stroke q28 2)) (Wind.blow (stroke q28 4) (earth q28)) :);
                                                                       have q82 := (fun (q80 : NSA.Obj.El q11.obj) => @Wind.pen._proof_1 qi1 q28 (q9 (ieval q12 q80)) (stroke q28 2) :); have q85 := (fun (q83 : NSA.Obj.El q11.obj) =>
                                                                       @gust._proof_1 qi1 q28 (q9 (ieval q12 q83)) (rhythm q28 2) :); have q87 := (fun (q86 : NSA.Obj.El q11.obj) => @rhythm._proof_1 qi1 q28 (q9 (ieval q12 q86)) 2 :);
                                                                       have q88 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 2 q11 :); have q89 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ q70 q68 q69) q88 :);
                                                                       have q91 := (@Transfer.Prog.plot_push _ _ q90 _ _ (fun i => rhythm q28 2) (Transfer.Prog.plot_push _ q70 q68 q69) (@Transfer.Prog.plot_read _ _ _ _ _ _ q87 q89) :);
                                                                       have q93 := (@Transfer.Prog.plot_push _ _ q92 _ _ (fun i => stroke q28 2) (@Transfer.Prog.plot_push q11 _ _ _ _ _ (Transfer.Prog.plot_push _ q70 q68 q69) q71)
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q85 q91) :); have q95 := (@Transfer.Prog.plot_push _ _ q94 _ _ (fun i => Wind.pen (stroke q28 2))
                                                                       (@Transfer.Prog.plot_push q11 _ _ _ _ _ q72 q71) (@Transfer.Prog.plot_read _ _ _ _ _ _ q82 q93) :); have q98 := (fun (q96 : NSA.Obj.El q11.obj) =>
                                                                       @Rod.send._proof_1 qi1 q28 (q9 (ieval q12 q96)) q61 q61 (Wind.pen (stroke q28 4)) (earth q28) :); have q101 := (fun (q99 : NSA.Obj.El q11.obj) =>
                                                                       @Wind.pen._proof_1 qi1 q28 (q9 (ieval q12 q99)) (stroke q28 4) :); have q104 := (fun (q102 : NSA.Obj.El q11.obj) => @gust._proof_1 qi1 q28 (q9 (ieval q12 q102))
                                                                       (rhythm q28 4) :); have q106 := (fun (q105 : NSA.Obj.El q11.obj) => @rhythm._proof_1 qi1 q28 (q9 (ieval q12 q105)) 4 :); have q107 := (@legal_auto _ _ _ (instAllLegalEl
                                                                       (fixed ℕ)) 4 q11 :); have q108 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ q70 q68 q69) q107 :);
                                                                       have q109 := (@Transfer.Prog.plot_push _ _ q90 _ _ (fun i => rhythm q28 4) (Transfer.Prog.plot_push _ q70 q68 q69) (@Transfer.Prog.plot_read _ _ _ _ _ _ q106 q108) :);
                                                                       have q110 := (@Transfer.Prog.plot_push _ _ q92 _ _ (fun i => stroke q28 4) (@Transfer.Prog.plot_push q11 _ _ _ _ _ (Transfer.Prog.plot_push _ q70 q68 q69) q71)
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q104 q109) :); have q111 := (@Transfer.Prog.plot_push _ _ q94 _ _ (fun i => Wind.pen (stroke q28 4))
                                                                       (@Transfer.Prog.plot_push q11 _ _ _ _ _ q72 q71) (@Transfer.Prog.plot_read _ _ _ _ _ _ q101 q110) :); have q114 := (fun (q112 : NSA.Obj.El q11.obj) =>
                                                                       @earth._proof_1 qi1 q28 (q9 (ieval q12 q112)) q61 :); have q116 := (@Transfer.Prog.plot_push _ _ q115 _ _ (fun i => earth q28) q111
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q114 q72) :); have q117 := (@Transfer.Prog.plot_push _ _ q115 _ _ (fun i => Wind.blow (stroke q28 4) (earth q28)) q95
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q98 q116) :); have q118 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) _ _ (fun i =>
                                                                       Wind.blow (stroke q28 2) (Wind.blow (stroke q28 4) (earth q28))) q76 (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q117) :); have q119 := (@Plot.app _ _ _ _ _ _ _ _ q59
                                                                       (fun i => raise q28 (Wind.blow (stroke q28 4) (earth q28))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q63 q118) :); have q122 := (fun (q120 : NSA.Obj.El q11.obj) =>
                                                                       @instMaxLand._proof_1 qi1 q28 (q9 (ieval q12 q120)) q61 (sea q28) (Wind.blow (stroke q28 2) (earth q28)) :); have q125 := (fun (q123 : NSA.Obj.El q11.obj) =>
                                                                       @Rod.send._proof_1 qi1 q28 (q9 (ieval q12 q123)) q61 q61 (Wind.pen (stroke q28 2)) (earth q28) :); have q126 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q125
                                                                       (@Transfer.Prog.plot_push q11 _ q115 _ _ _ q95 (@Transfer.Prog.plot_read _ _ _ _ _ _ q114 q72)) :); have q127 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land
                                                                       (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) _ _ (fun i => Wind.blow (stroke q28 2) (earth q28)) q76 q126 :); have q128 := (@Plot.app _ _ _ _ _ _ _ _ q119 (fun i => raise q28
                                                                       (earth q28)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q122 q127) :); have q131 := (fun (q129 : NSA.Obj.El q11.obj) => @Rod.send._proof_1 qi1 q28 (q9
                                                                       (ieval q12 q129)) q61 q61 (Wind.pen (stroke q28 6)) (berth q28 (q4 (ieval q8 (ieval q12 q129))) Mode.canon) :); have q134 := (fun (q132 : NSA.Obj.El q11.obj) =>
                                                                       @Wind.pen._proof_1 qi1 q28 (q9 (ieval q12 q132)) (stroke q28 6) :); have q137 := (fun (q135 : NSA.Obj.El q11.obj) => @gust._proof_1 qi1 q28 (q9 (ieval q12 q135))
                                                                       (rhythm q28 6) :); have q139 := (fun (q138 : NSA.Obj.El q11.obj) => @rhythm._proof_1 qi1 q28 (q9 (ieval q12 q138)) 6 :); have q140 := (@legal_auto _ _ _ (instAllLegalEl
                                                                       (fixed ℕ)) 6 q11 :); have q141 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ q70 q68 q69) q140 :);
                                                                       have q142 := (@Transfer.Prog.plot_push _ _ q90 _ _ (fun i => rhythm q28 6) (Transfer.Prog.plot_push _ q70 q68 q69) (@Transfer.Prog.plot_read _ _ _ _ _ _ q139 q141) :);
                                                                       have q143 := (@Transfer.Prog.plot_push _ _ q92 _ _ (fun i => stroke q28 6) (@Transfer.Prog.plot_push q11 _ _ _ _ _ (Transfer.Prog.plot_push _ q70 q68 q69) q71)
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q137 q142) :); have q144 := (@Transfer.Prog.plot_push _ _ q94 _ _ (fun i => Wind.pen (stroke q28 6))
                                                                       (@Transfer.Prog.plot_push q11 _ _ _ _ _ q72 q71) (@Transfer.Prog.plot_read _ _ _ _ _ _ q134 q143) :); have q147 := (fun (q145 : NSA.Obj.El q11.obj) =>
                                                                       @berth._proof_1 qi1 q28 (q9 (ieval q12 q145)) (q4 (ieval q8 (ieval q12 q145))) Mode.canon :); have q148 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q147
                                                                       (@Transfer.Prog.plot_push q11 _ _ _ _ _ (@Transfer.Prog.plot_push q11 _ _ _ _ _ (@Transfer.Prog.plot_push q11 _ _ _ _ _ (Transfer.Prog.plot_push _ q70 q68 q69) q71)
                                                                       (Plot.app (Plot.asLegal q5 q11) q24)) q58) :); let q149 : ((i : NSA.Obj.El q11.obj) → soil q28 (q9 (ieval q12 i))) := fun i => berth q28 (q4 (ieval q8
                                                                                                                        (ieval q12 i))) Mode.canon; have q150 := (@Transfer.Prog.plot_push _ _ q115 _ _ q149 q144 q148 :);
                                                                       have q151 := (@Plot.app _ _ _ _ _ _ _ _ q128 (fun i => stern z (q4 (ieval q8 (ieval q12 i))) Mode.canon) (@Transfer.Prog.plot_read _ _ _ _ _ _ q131 q150) :);
                                                                       have q154 := (fun (q152 : NSA.Obj.El q11.obj) => @Rod.send._proof_1 qi1 q28 (q9 (ieval q12 q152)) q61 q61 (Wind.pen (stroke q28 2)) (berth q28 (q4 (ieval q8
                                                                       (ieval q12 q152))) Mode.canon) :); have q157 := (fun (q155 : NSA.Obj.El q11.obj) => @Wind.pen._proof_1 qi1 q28 (q9 (ieval q12 q155)) (stroke q28 2) :); have q160 := (fun
                                                                       (q158 : NSA.Obj.El q11.obj) => @gust._proof_1 qi1 q28 (q9 (ieval q12 q158)) (rhythm q28 2) :); have q162 := (fun (q161 : NSA.Obj.El q11.obj) => @rhythm._proof_1 qi1 q28
                                                                       (q9 (ieval q12 q161)) 2 :); have q163 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 2 q11 :); have q164 := (Transfer.Prog.plot_push _ (fun ρ => ℕ)
                                                                       (Transfer.Prog.plot_push _ q70 q68 q69) q163 :); have q165 := (@Transfer.Prog.plot_push _ _ q90 _ _ (fun i => rhythm q28 2) (Transfer.Prog.plot_push _ q70 q68 q69)
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q162 q164) :); have q166 := (@Transfer.Prog.plot_push _ _ q92 _ _ (fun i => stroke q28 2) (@Transfer.Prog.plot_push q11 _ _ _ _ _
                                                                       (Transfer.Prog.plot_push _ q70 q68 q69) q71) (@Transfer.Prog.plot_read _ _ _ _ _ _ q160 q165) :); have q167 := (@Transfer.Prog.plot_push _ _ q94 _ _ (fun i => Wind.pen
                                                                       (stroke q28 2)) (@Transfer.Prog.plot_push q11 _ _ _ _ _ q72 q71) (@Transfer.Prog.plot_read _ _ _ _ _ _ q157 q166) :);
                                                                       have q168 := (@Transfer.Prog.plot_push _ _ q115 _ _ q149 q167 q148 :); have q169 := (@Plot.app _ _ _ _ _ _ _ _ q151 (fun i => bowtop z (q4 (ieval q8
                                                                       (ieval q12 i))) Mode.canon) (@Transfer.Prog.plot_read _ _ _ _ _ _ q154 q168) :); have q172 := (fun (q170 : NSA.Obj.El q11.obj) => @Rod.id._proof_1 qi1 q28 (q9
                                                                       (ieval q12 q170)) q61 :); have q173 := (@Plot.app _ _ _ _ _ _ _ _ q169 (fun i => 1) (@Transfer.Prog.plot_read _ _ _ _ _ _ q172 q72) :); have q180 := (fun
                                                                       (q174 : NSA.Obj.El q11.obj) => fun (q175 : Live q28 (q4 (ieval q8 (ieval q12 q174))) ∧ Strip q28 (q13 q174)) (q176 : Settings.Has q50 (q9 (ieval q12 q174))) =>
                                                                       have q177 := (@master_fitsY qi1 _ qi2 _ _ q176 (@And.right _ _ q175) :); have q178 := (@model_hull qi1 _ qi2 _ _ _ q176 (@And.left _ _ q175) (valid_canon q28) :);
                                                                       (And.intro q177 q178 :) :); (@Plot.app _ _ _ _ _ _ _ _ q173 q180 (@plot_proof q11 _ q180) :) :); (@plot_fun q7 (fun i => NSA.Obj.El q14) (fun i x => Hom (Stage.obj
                                                                       (stageY z (q9 i) x)) (Stage.obj (hull z (q4 (ieval q8 i)) (q9 i) Mode.canon))) q6 q182 (fun i => instLawElInternalSpaceDyn q14) (fun i x => Hom.instLawZoneSpace)
                                                                       (fun i x => render (Live q28 (q4 (ieval q8 i)) ∧ Strip q28 x) (stageY z (q9 i) x) (hull z (q4 (ieval q8 i)) (q9 i) Mode.canon) (raise q28 (Wind.blow (stroke q28 4)
                                                                       (earth q28))) (raise q28 (earth q28)) (stern z (q4 (ieval q8 i)) Mode.canon) (bowtop z (q4 (ieval q8 i)) Mode.canon) 1 (q191 (q4 (ieval q8 i)) (q9 i) x)) q192 :) :);
                                                                       (@plot_fun q2 (fun i => HPrime) (fun i x => (x_1 : NSA.Obj.El q14) → Hom (Stage.obj (stageY z x x_1)) (Stage.obj (hull z (q4 i) x Mode.canon))) q6 q195 (fun i =>
                                                                       instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p x => render (Live q28 (q4 i) ∧ Strip q28 x) (stageY z p x) (hull z (q4 i) p Mode.canon)
                                                                       (raise q28 (Wind.blow (stroke q28 4) (earth q28))) (raise q28 (earth q28)) (stern z (q4 i) Mode.canon) (bowtop z (q4 i) Mode.canon) 1 (q191 (q4 i) p x)) q194 :) :);
                                                                       (@plot_fun q1 (fun i => Slot) (fun i x => (p : HPrime) → (x_1 : NSA.Obj.El q14) → Hom (Stage.obj (stageY z p x_1)) (Stage.obj (hull z x p Mode.canon))) q6
                                                                          (Space.hom q6 q195) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s p x => render (Live q28 s ∧ Strip q28 x) (stageY z p x)
                                                                          (hull z s p Mode.canon) (raise q28 (Wind.blow (stroke q28 4) (earth q28))) (raise q28 (earth q28)) (stern z s Mode.canon) (bowtop z s Mode.canon) 1
                                                                          (q191 s p x)) q197 :))
set_option maxRecDepth 100000 in
theorem legal_launch₂ : Legal z.launch₂ := by unfold launch₂; (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1 qi2
                                                                        let q6 := internalSpace Dyn
                                                                        let q14 := fixed ℝ
                                                                        let q28 := z.toParams
                                                                        let q30 := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2
                                                                        have q47 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                                        let q50 := q28.toSettings
                                                                        let q60 := q50.L
                                                                        let q62 := fun (ρ : PUnit.{1}) => StationField
                                                                        let q68 := fun (ρ : (_ : (_ : (_ : Sigma q62) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                                        let q115 := (Chassis.H z.toChassis).zoneSpace
                                                                        have q123 := fun (q116 : Slot) (q117 : HPrime) (q118 : NSA.Obj.El q14) (q119 : Live q28 q116 ∧ Strip q28 q118) (q120 : Settings.Has q50 q117) =>
                                                                          have q121 := (@fits_sea qi1 _ qi2 _ _ q120 (@And.right _ _ q119) :); have q122 := (@model_hull₂ qi1 _ qi2 _ _ q120 (@And.left _ _ q119) :); (And.intro q121 q122 :)
                                                                        let q127 := Space.hom q6 q115
                                                                        exact fun (q1 : Probe) => have q129 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : NSA.Plot q4) => have q126 := (fun
                                                                          (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : NSA.Plot q9) =>
                                                                          have q124 : (∀ (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El q14), NSA.Plot q13 → NSA.Plot fun i => render (Live q28
                                                                            (q4 (ieval q8 (ieval q12 i))) ∧ Strip q28 (q13 i)) (stage₂ z (q9 (ieval q12 i)) (q13 i)) (hull₂ z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i))) (sea q28)
                                                                            (earth q28) (baseboard z (q4 (ieval q8 (ieval q12 i)))) ((fun i => Params.plain q28 (q4 (ieval q8 (ieval q12 i)))) i) 1 ((fun i => q123 (q4 (ieval q8
                                                                            (ieval q12 i))) (q9 (ieval q12 i)) (q13 i)) i)) := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El q14)
                                                                          (q15 : NSA.Plot q13) => have q16 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q17 := (Plot.app (@legal_render qi1 _ qi2 q11)
                                                                          (Plot.app (Plot.asLegal q10 q11) q16) :); have q18 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q11 :); have q21 := (fun
                                                                          (q19 : NSA.Obj.El q11.obj) => HB.b._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 q19)))) :); have q23 := (fun (q22 : NSA.Obj.El q11.obj) => Slot.I._proof_1 (q4 (ieval q8
                                                                          (ieval q12 q22))) :); have q24 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q16 :); have q25 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q18 (Plot.app
                                                                          (Plot.asLegal q5 q11) q24) :); have q26 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4 (ieval q8 (ieval q12 i)))) q18
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q25) :); have q27 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (q4 (ieval q8 (ieval q12 i)))) q18
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q26) :); have q29 := (@legal_auto _ _ _ (instAllLegalEl q14) (slotCap q28) q11 :);
                                                                          have q31 := (Transfer.Prog.plot_readProp _ q30 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q27 q29) :); have q34 := (fun (q32 : NSA.Obj.El q11.obj) =>
                                                                          @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q4 (ieval q8 (ieval q12 q32)))) :); have q37 := (fun (q35 : NSA.Obj.El q11.obj) => HB.a._proof_1 (Slot.I (q4 (ieval q8
                                                                          (ieval q12 q35)))) :); have q38 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a (q4 (ieval q8 (ieval q12 i)))) q18
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q37 q26) :); have q39 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q18 (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q38) :);
                                                                          have q40 := (Transfer.Prog.plot_readProp _ q30 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q39 q29) :); have q42 := (fun (q41 : NSA.Obj.El q11.obj) => Slot.t._proof_1 (q4
                                                                          (ieval q8 (ieval q12 q41))) :); have q43 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q12 i)))) q18
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q25) :); have q44 := (Transfer.Prog.plot_readProp _ q30 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q43 q29) :);
                                                                          have q45 := (Plot.app (Plot.app (legal_and q11) q31) (Plot.app (Plot.app (legal_and q11) q40) q44) :); have q46 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q11)
                                                                          (fun i => Live q28 (q4 (ieval q8 (ieval q12 i)))) q45 :); have q48 := (@legal_auto _ _ _ q47 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                          ℝ) q14 Transfer.Prog.empty 0) q11 :); have q49 := (Transfer.Prog.plot_readProp _ q30 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q48 q15) :);
                                                                          have q51 := (@legal_auto _ _ _ (instAllLegalEl q14) q50.bar q11 :); have q52 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ =>
                                                                          ℝ) q18 q15) q51 :); have q53 := (Plot.app (Plot.app (legal_and q11) q49) (Transfer.Prog.plot_readProp _ q30 q52) :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ q46
                                                                          (fun i => Strip q28 (q13 i)) q53 :); have q55 := (Plot.app (@legal_stage₂ qi1 _ qi2 q11) (Plot.app (Plot.asLegal q10 q11) q16) :); have q56 := (Plot.app
                                                                          (@legal_hull₂ qi1 _ qi2 q11) (Plot.app (Plot.asLegal q5 q11) q24) :); have q57 := (Plot.app q56 (Plot.app (Plot.asLegal q10 q11) q16) :); have q58 := (Plot.app
                                                                          (Plot.app (Plot.app q17 q54) (Plot.app q55 q15)) q57 :); have q61 := (fun (q59 : NSA.Obj.El q11.obj) => @sea._proof_1 qi1 q28 (q9 (ieval q12 q59)) q60 :);
                                                                          have q63 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q62)))) (Transfer.Prog.push PUnit.{1} q62 (fixed StationField) Transfer.Prog.empty q28.k) q11 :);
                                                                          have q64 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q63 (Plot.app (Plot.asLegal q10 q11) q16) :); have q65 := (@legal_auto _ _ _ (instAllLegalEl
                                                                          (fixed ℕ)) q50.n q11 :); have q66 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q64 q65) q51 :); have q67 := (@legal_auto _ _ _
                                                                          (@instAllLegalEl _) (maps q28) q11 :); have q69 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q60 q11 :); have q70 := (Transfer.Prog.plot_push _
                                                                          (fun ρ => Type) (Transfer.Prog.plot_push _ q68 q66 q67) q69 :); have q71 := (@Plot.app _ _ _ _ _ _ _ _ q58 (fun i => sea q28)
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q61 q70) :); have q73 := (fun (q72 : NSA.Obj.El q11.obj) => @earth._proof_1 qi1 q28 (q9 (ieval q12 q72)) q60 :);
                                                                          have q74 := (@Plot.app _ _ _ _ _ _ _ _ q71 (fun i => earth q28) (@Transfer.Prog.plot_read _ _ _ _ _ _ q73 q70) :); have q77 := (fun (q75 : NSA.Obj.El q11.obj) =>
                                                                          @Rod.send._proof_1 qi1 q28 (q9 (ieval q12 q75)) q60 q60 (Wind.pen (stroke q28 8)) (Params.plain q28 (q4 (ieval q8 (ieval q12 q75)))) :); have q80 := (fun
                                                                          (q78 : NSA.Obj.El q11.obj) => @Wind.pen._proof_1 qi1 q28 (q9 (ieval q12 q78)) (stroke q28 8) :); have q83 := (fun (q81 : NSA.Obj.El q11.obj) => @gust._proof_1 qi1 q28
                                                                          (q9 (ieval q12 q81)) (rhythm q28 8) :); have q85 := (fun (q84 : NSA.Obj.El q11.obj) => @rhythm._proof_1 qi1 q28 (q9 (ieval q12 q84)) 8 :);
                                                                          have q86 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 8 q11 :); have q87 := (Transfer.Prog.plot_push _ (fun ρ => ℕ)
                                                                          (Transfer.Prog.plot_push _ q68 q66 q67) q86 :); have q88 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) _ _ (fun i => rhythm q28 8)
                                                                          (Transfer.Prog.plot_push _ q68 q66 q67) (@Transfer.Prog.plot_read _ _ _ _ _ _ q85 q87) :); have q89 := (Transfer.Prog.plot_push _ (fun ρ => Type)
                                                                          (Transfer.Prog.plot_push _ q68 q66 q67) q69 :); have q90 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) _ _ (fun i => stroke q28 8) q89
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 q88) :); have q91 := (Transfer.Prog.plot_push _ (fun ρ => Type) q70 q69 :); have q92 := (@Transfer.Prog.plot_push _ _
                                                                          (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ (fun i => Wind.pen (stroke q28 8)) q91 (@Transfer.Prog.plot_read _ _ _ _ _ _ q80 q90) :); have q95 := (fun
                                                                          (q93 : NSA.Obj.El q11.obj) => @berth._proof_1 qi1 q28 (q9 (ieval q12 q93)) (q4 (ieval q8 (ieval q12 q93))) Mode.canon :); have q96 := (@legal_auto _ _ _
                                                                          (instAllLegalEl (fixed Gauge)) Mode.canon q11 :); have q97 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q89 (Plot.app (Plot.asLegal q5 q11) q24) :);
                                                                          have q98 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q97 q96 :);
                                                                          let q99 : ((i : NSA.Obj.El q11.obj) → soil q28 (q9 (ieval q12 i))) := fun i => Params.plain q28 (q4 (ieval q8 (ieval q12 i)));
                                                                          have q100 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) _ _ q99 q92 (@Transfer.Prog.plot_read _ _ _ _ _ _ q95 q98) :);
                                                                          have q101 := (@Plot.app _ _ _ _ _ _ _ _ q74 (fun i => baseboard z (q4 (ieval q8 (ieval q12 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q77 q100) :);
                                                                          have q102 := (@Plot.app _ _ _ _ _ _ _ _ q101 q99 (@Transfer.Prog.plot_read _ _ _ _ _ _ q95 q98) :); have q105 := (fun (q103 : NSA.Obj.El q11.obj) =>
                                                                          @Rod.id._proof_1 qi1 q28 (q9 (ieval q12 q103)) q60 :); have q106 := (@Plot.app _ _ _ _ _ _ _ _ q102 (fun i => 1) (@Transfer.Prog.plot_read _ _ _ _ _ _ q105 q70) :);
                                                                          have q113 := (fun (q107 : NSA.Obj.El q11.obj) => fun (q108 : Live q28 (q4 (ieval q8 (ieval q12 q107))) ∧ Strip q28 (q13 q107)) (q109 : Settings.Has q50 (q9
                                                                          (ieval q12 q107))) => have q110 := (@fits_sea qi1 _ qi2 _ _ q109 (@And.right _ _ q108) :); have q111 := (@model_hull₂ qi1 _ qi2 _ _ q109 (@And.left _ _ q108) :);
                                                                          (And.intro q110 q111 :) :); (@Plot.app _ _ _ _ _ _ _ _ q106 q113 (@plot_proof q11 _ q113) :) :); (@plot_fun q7 (fun i => NSA.Obj.El q14) (fun i x => Hom (Stage.obj
                                                                          (stage₂ z (q9 i) x)) (Stage.obj (hull₂ z (q4 (ieval q8 i)) (q9 i)))) q6 q115 (fun i => instLawElInternalSpaceDyn q14) (fun i x => Hom.instLawZoneSpace) (fun i x =>
                                                                          render (Live q28 (q4 (ieval q8 i)) ∧ Strip q28 x) (stage₂ z (q9 i) x) (hull₂ z (q4 (ieval q8 i)) (q9 i)) (sea q28) (earth q28) (baseboard z (q4 (ieval q8 i)))
                                                                          (Params.plain q28 (q4 (ieval q8 i))) 1 (q123 (q4 (ieval q8 i)) (q9 i) x)) q124 :) :); (@plot_fun q2 (fun i => HPrime) (fun i x => (x_1 : NSA.Obj.El q14) → Hom
                                                                          (Stage.obj (stage₂ z x x_1)) (Stage.obj (hull₂ z (q4 i) x))) q6 q127 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p x => render
                                                                          (Live q28 (q4 i) ∧ Strip q28 x) (stage₂ z p x) (hull₂ z (q4 i) p) (sea q28) (earth q28) (baseboard z (q4 i)) (Params.plain q28 (q4 i)) 1 (q123
                                                                          (q4 i) p x)) q126 :) :); (@plot_fun q1 (fun i => Slot) (fun i x => (p : HPrime) → (x_1 : NSA.Obj.El q14) → Hom (Stage.obj (stage₂ z p x_1)) (Stage.obj
                                                                                                      (hull₂ z x p))) q6 (Space.hom q6 q127) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s p x =>
                                                                                                      render (Live q28 s ∧ Strip q28 x) (stage₂ z p x) (hull₂ z s p) (sea q28) (earth q28) (baseboard z s) (Params.plain q28 s) 1
                                                                                                      (q123 s p x)) q129 :))

section

lemma earth_plain (s) : z.earth ≤ z.plain (p := p) s := by rw [plain_eq]; exact le_sup_left

lemma stroke_two_four (K : z.soil p) : z.stroke 2 ◃ z.stroke 4 ◃ K = z.stroke 6 ◃ K := by
  rw [Wind.swap,stroke_four_two]
end
include hp hs

lemma plot_launch₂ (hx : z.Strip x) :
    Plot (z.stage₂ p x) (z.hull₂ s p) (z.launch₂ s p x)
      z.sea z.earth (z.baseboard (p := p) s) (z.plain s) 1 :=
  plot_render ⟨hs,hx⟩ hp (Rod.sends_one.mpr (z.sea_plain hp hs))
    (Rod.sends_one.mpr (z.earth_plain s))

lemma plot_launch (hx : z.Strip x) :
    Plot (z.stageY p x) (z.hull s p .canon) (z.launch s p x)
      z.tailstock z.stock (z.stern (p := p) s .canon) (z.bowtop s .canon) 1 := by
  have m := z.model_hull hp hs z.valid_canon
  refine plot_render ⟨hs,hx⟩ hp (Rod.sends_one.mpr ?_) (Rod.sends_one.mpr ?_)
  · exact sup_le m.low (by rw [stroke_two_four]; exact Wind.mono _ (z.earth_plain s))
  · exact sup_le m.high (Wind.mono _ (z.earth_plain s))

lemma clip_launch₂ (hx : z.Strip x) (l : t ≤ s) :
    (z.clipHull₂ s t p).comp (z.launch₂ s p x) = z.launch₂ t p x :=
  ((z.plot_clipHull₂ hp hs l).comp (z.plot_launch₂ hp hs hx)).eq
    (z.plot_launch₂ hp (hs.mono l) hx) (one_mul _)

lemma clip_launch (hx : z.Strip x) (l : t ≤ s) :
    (z.clipHull s t p .canon).comp (z.launch s p x) = z.launch t p x :=
  ((z.plot_clipHull hp hs z.valid_canon l).comp (z.plot_launch hp hs hx)).eq
    (z.plot_launch hp (hs.mono l) hx) (one_mul _)

omit hs
variable {M : z.mat} (g : z.Pass x y M)
include g

lemma plot_iy₂ :
    Plot (z.stage₂ p x) (z.stage₂ p y) (z.vy₂ p x y M)
      (z.sea (p := p)) z.earth z.sea z.earth (z.nib M) :=
  ⟨z.sign_iy₂ hp g, z.fits_sea hp g.left.strip,z.fits_sea hp g.right.strip,
    z.nib_sea g.ok,z.nib_earth g.ok⟩

lemma plot_iy :
    Plot (z.stageY p x) (z.stageY p y) (z.vy p x y M)
      (z.tailstock (p := p)) z.stock z.tailstock z.stock (z.nib M) :=
  ⟨z.sign_iy hp g,z.master_fitsY hp g.left.strip,z.master_fitsY hp g.right.strip,
    z.raise_send (z.nib_sea g.ok) ((Wind.sends ..).mpr (z.nib_earth g.ok)),
    z.raise_send (z.nib_sea g.ok) (z.nib_earth g.ok)⟩

include hs

lemma launch_iy₂ :
    (z.launch₂ s p y).comp (z.vy₂ p x y M) = (z.upright₂ s p M).comp (z.launch₂ s p x) :=
  ((z.plot_launch₂ hp hs g.right.strip).comp (z.plot_iy₂ hp g)).eq
    ((z.cruise_upright₂ hp hs g.ok).comp (z.plot_launch₂ hp hs g.left.strip)) (by simp)

lemma launch_iy :
    (z.launch s p y).comp (z.vy p x y M) =
      (z.upright s p .canon .canon M).comp (z.launch s p x) :=
  ((z.plot_launch hp hs g.right.strip).comp (z.plot_iy hp g)).eq
    ((z.cruise_upright hp hs z.valid_canon g.ok).comp (z.plot_launch hp hs g.left.strip))
    (by simp)

end Boat
end OAI.NumberTheory.RankCircuits.Square
