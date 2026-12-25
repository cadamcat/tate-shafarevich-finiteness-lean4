-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Sign
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Draw

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

lemma rim_anti {j k} (l : j ≤ k) : z.rim (p := p) k ≤ z.rim j :=
  z.raise_mono (z.wall_anti l le_rfl)
lemma tailstock_rim (j) : z.tailstock (p := p) ≤ z.rim j :=
  z.raise_mono le_sup_right
lemma rim_stock (j) : z.rim (p := p) j ≤ z.stock :=
  z.raise_mono (z.wall_earth ..)

end Boat

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime} {x : ℝˢ}

variable {y w : ℝˢ} {j : ℕˢ}

/-- General renderer into digit strip y via r. -/
def exposeDigit (p) (x y) (r : z.Pen p) : z.Vy x p ⟶ₕ z.Vy y p :=
  render (z.Strip x ∧ z.Strip y) (z.stageY p x) (z.stageY p y)
    z.tailstock z.stock (z.rim (z.step p y)) z.stock r
    (fun h hp => ⟨z.master_fitsY hp h.1, z.model_stageY (z.step_digits hp h.2)⟩)

/-- Digit cut by identity pen. -/
def snip (p) (x y) : z.Vy x p ⟶ₕ z.Vy y p := z.exposeDigit p x y 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem legal_exposeDigit : Legal z.exposeDigit := by unfold exposeDigit; (set_option backward.isDefEq.respectTransparency false in
                                                                                    rename_i qi1 qi2
                                                                                    let q6 := internalSpace Dyn
                                                                                    let q10 := fixed ℝ
                                                                                    let q19 := z.toParams
                                                                                    let q21 := q19.toSettings
                                                                                    let q22 := q21.L
                                                                                    have q27 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                                                    let q47 := fun (ρ : PUnit.{1}) => StationField
                                                                                    let q53 := fun (ρ : (_ : (_ : (_ : Sigma q47) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                                                    let q59 := fun (ρ : (_ : Sigma q53) × Type) => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2
                                                                                    let q76 := fun (ρ : (_ : Sigma q53) × Type) => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)
                                                                                    let q78 := fun (ρ : (_ : (_ : Sigma q53) × Type) × Type) => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2
                                                                                    let q100 := fun (ρ : Sigma q78) => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2
                                                                                    let q105 := fun (ρ : Sigma q59) => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2
                                                                                    have q127 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                                    let q164 := (Chassis.H z.toChassis).zoneSpace
                                                                                    have q172 := fun (q165 : HPrime) (q166 : NSA.Obj.El q10) (q167 : NSA.Obj.El q10) (q168 : Strip q19 q166 ∧ Strip q19 q167) (q169 : Settings.Has q21 q165) =>
                                                                                      have q170 := (@master_fitsY qi1 _ qi2 _ _ q169 (@And.left _ _ q168) :); (And.intro q170 (@model_stageY qi1 z qi2 q165 q167 _
                                                                                      (@step_digits q19 q165 q167 q169 (@And.right _ _ q168))) :)
                                                                                    let q176 := Space.hom q6 q164
                                                                                    let q179 := Space.hom q6 q176
                                                                                    exact fun (q1 : Probe) => have q181 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HPrime) (q5 : Plot q4) =>
                                                                                      have q178 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q10) (q11 : Plot q9) => have q175 := (fun
                                                                                      (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q7.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El q10) (q15 : Plot q14) =>
                                                                                      have q173 : (∀ (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q12.obj)) (q18 : (j : NSA.Obj.El q16.obj) → Pen q19 (q4 (ieval q8 (ieval q13
                                                                                        (ieval q17 j))))), Plot q18 → Plot fun i => render (Strip q19 (q9 (ieval q13 (ieval q17 i))) ∧ Strip q19 (q14 (ieval q17 i))) (stageY z (q4 (ieval q8
                                                                                        (ieval q13 (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i)))) (stageY z (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q14 (ieval q17 i))) (tailstock q19)
                                                                                        ((fun i => stock q19) i) (rim q19 (step q19 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q14 (ieval q17 i)))) ((fun i => stock q19) i) (q18 i) ((fun i =>
                                                                                        q172 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i))) i)) := (fun (q16 : Probe) (q17 : NSA.Obj.El
                                                                                      (Arr q16.obj q12.obj)) (q18 : (j : NSA.Obj.El q16.obj) → Pen q19 (q4 (ieval q8 (ieval q13 (ieval q17 j))))) (q20 : Plot q18) => have q23 := (Plot.app
                                                                                      (@legal_ieval_const q16.obj q12.obj q17 q16) (plot_id q16) :); have q24 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q16) q23 :);
                                                                                      have q25 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q16) q24 :); have q26 := (Plot.app (@legal_render qi1 _ qi2 q16) (Plot.app
                                                                                      (Plot.asLegal q5 q16) q25) :); have q28 := (@legal_auto _ _ _ q27 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q10 Transfer.Prog.empty 0) q16 :);
                                                                                      have q29 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q28 (Plot.app (Plot.asLegal q11 q16) q24) :); have q30 := (Transfer.Prog.plot_readProp _ (fun ρ =>
                                                                                      ρ.1.2 ≤ ρ.2) q29 :); have q31 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q16 :);
                                                                                      have q32 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q31 (Plot.app (Plot.asLegal q11 q16) q24) :); have q33 := (@legal_auto _ _ _
                                                                                      (instAllLegalEl q10) q21.bar q16 :); have q34 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ =>
                                                                                      ℝ) q32 q33) :); have q35 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q16) (fun i => Strip q19 (q9 (ieval q13 (ieval q17 i)))) (Plot.app (Plot.app
                                                                                      (legal_and q16) q30) q34) :); have q36 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q28 (Plot.app (Plot.asLegal q15 q16) q23) :);
                                                                                      have q37 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q36 :); have q38 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q31 (Plot.app
                                                                                      (Plot.asLegal q15 q16) q23) :); have q39 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q38 q33) :);
                                                                                      have q40 := (@Plot.app _ _ _ _ _ _ _ _ q35 (fun i => Strip q19 (q14 (ieval q17 i))) (Plot.app (Plot.app (legal_and q16) q37) q39) :);
                                                                                      have q41 := (Plot.app (@legal_stageY qi1 _ qi2 q16) (Plot.app (Plot.asLegal q5 q16) q25) :); have q42 := (Plot.app q41 (Plot.app
                                                                                      (Plot.asLegal q11 q16) q24) :); have q43 := (Plot.app (Plot.app (Plot.app q26 q40) q42) (@Plot.app q16 _ _ q6 _ _ _ _ q41 _ (Plot.app
                                                                                      (Plot.asLegal q15 q16) q23)) :); have q46 := (fun (q44 : NSA.Obj.El q16.obj) => @instMaxLand._proof_1 qi1 q19 (q4 (ieval q8 (ieval q13
                                                                                      (ieval q17 q44)))) q22 (sea q19) (Wind.blow (stroke q19 2) (Wind.blow (stroke q19 4) (earth q19))) :); have q48 := (@legal_auto _ _ _ (instAllLegalEl
                                                                                      (fixed (Option (Sigma q47)))) (Transfer.Prog.push PUnit.{1} q47 (fixed StationField) Transfer.Prog.empty q19.k) q16 :);
                                                                                      have q49 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q48 (Plot.app (Plot.asLegal q5 q16) q25) :); have q50 := (@legal_auto _ _ _ (instAllLegalEl
                                                                                      (fixed ℕ)) q21.n q16 :); have q51 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q49 q50) q33 :);
                                                                                      have q52 := (@legal_auto _ _ _ (@instAllLegalEl _) (maps q19) q16 :); have q54 := (@legal_auto _ _ _ (instAllLegalEl
                                                                                      (GermKit.U.standard Type)) q22 q16 :); have q55 := (Transfer.Prog.plot_push _ (fun ρ => Type) (Transfer.Prog.plot_push _ q53 q51 q52) q54 :);
                                                                                      have q58 := (fun (q56 : NSA.Obj.El q16.obj) => @sea._proof_1 qi1 q19 (q4 (ieval q8 (ieval q13 (ieval q17 q56)))) q22 :);
                                                                                      have q60 := (@Transfer.Prog.plot_push _ _ q59 _ _ (fun i => sea q19) q55 (@Transfer.Prog.plot_read _ _ _ _ _ _ q58 q55) :); have q63 := (fun
                                                                                      (q61 : NSA.Obj.El q16.obj) => @Rod.send._proof_1 qi1 q19 (q4 (ieval q8 (ieval q13 (ieval q17 q61)))) q22 q22 (Wind.pen (stroke q19 2)) (Wind.blow
                                                                                      (stroke q19 4) (earth q19)) :); have q66 := (fun (q64 : NSA.Obj.El q16.obj) => @Wind.pen._proof_1 qi1 q19 (q4 (ieval q8 (ieval q13 (ieval q17 q64))))
                                                                                      (stroke q19 2) :); have q69 := (fun (q67 : NSA.Obj.El q16.obj) => @gust._proof_1 qi1 q19 (q4 (ieval q8 (ieval q13 (ieval q17 q67)))) (rhythm q19 2) :);
                                                                                      have q72 := (fun (q70 : NSA.Obj.El q16.obj) => @rhythm._proof_1 qi1 q19 (q4 (ieval q8 (ieval q13 (ieval q17 q70)))) 2 :); have q73 := (@legal_auto _ _ _
                                                                                      (instAllLegalEl (fixed ℕ)) 2 q16 :); have q74 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ q53 q51 q52) q73 :);
                                                                                      have q75 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) _ _ (fun i => rhythm q19 2) (Transfer.Prog.plot_push _ q53 q51 q52)
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q72 q74) :); have q77 := (@Transfer.Prog.plot_push _ _ q76 _ _ (fun i => stroke q19 2)
                                                                                      (@Transfer.Prog.plot_push q16 _ _ _ _ _ (Transfer.Prog.plot_push _ q53 q51 q52) q54) (@Transfer.Prog.plot_read _ _ _ _ _ _ q69 q75) :);
                                                                                      have q79 := (@Transfer.Prog.plot_push _ _ q78 _ _ (fun i => Wind.pen (stroke q19 2)) (@Transfer.Prog.plot_push q16 _ _ _ _ _ q55 q54)
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q66 q77) :); have q82 := (fun (q80 : NSA.Obj.El q16.obj) => @Rod.send._proof_1 qi1 q19 (q4 (ieval q8 (ieval q13
                                                                                      (ieval q17 q80)))) q22 q22 (Wind.pen (stroke q19 4)) (earth q19) :); have q85 := (fun (q83 : NSA.Obj.El q16.obj) => @Wind.pen._proof_1 qi1 q19 (q4
                                                                                      (ieval q8 (ieval q13 (ieval q17 q83)))) (stroke q19 4) :); have q88 := (fun (q86 : NSA.Obj.El q16.obj) => @gust._proof_1 qi1 q19 (q4 (ieval q8 (ieval q13
                                                                                      (ieval q17 q86)))) (rhythm q19 4) :); have q91 := (fun (q89 : NSA.Obj.El q16.obj) => @rhythm._proof_1 qi1 q19 (q4 (ieval q8 (ieval q13
                                                                                      (ieval q17 q89)))) 4 :); have q92 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 4 q16 :); have q93 := (Transfer.Prog.plot_push _ (fun ρ => ℕ)
                                                                                      (Transfer.Prog.plot_push _ q53 q51 q52) q92 :); have q94 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) _ _ (fun i =>
                                                                                      rhythm q19 4) (Transfer.Prog.plot_push _ q53 q51 q52) (@Transfer.Prog.plot_read _ _ _ _ _ _ q91 q93) :); have q95 := (@Transfer.Prog.plot_push _ _ q76 _ _
                                                                                      (fun i => stroke q19 4) (@Transfer.Prog.plot_push q16 _ _ _ _ _ (Transfer.Prog.plot_push _ q53 q51 q52) q54)
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q88 q94) :); have q96 := (@Transfer.Prog.plot_push _ _ q78 _ _ (fun i => Wind.pen (stroke q19 4))
                                                                                      (@Transfer.Prog.plot_push q16 _ _ _ _ _ q55 q54) (@Transfer.Prog.plot_read _ _ _ _ _ _ q85 q95) :); have q99 := (fun (q97 : NSA.Obj.El q16.obj) =>
                                                                                      @earth._proof_1 qi1 q19 (q4 (ieval q8 (ieval q13 (ieval q17 q97)))) q22 :); let q101 := (fun (i : NSA.Obj.El q16.obj) => @earth qi1 q19 (q4
                                                                                      (@ieval q7.obj q2.obj q8 (@ieval q12.obj q7.obj q13 (@ieval q16.obj q12.obj q17 i)))) q22 :); have q102 := (@Transfer.Prog.plot_push _ _ q100 _ _ q101 q96
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q99 q55) :); let q103 := (fun (i : NSA.Obj.El q16.obj) => @Wind.blow qi1 q19 (q4 (@ieval q7.obj q2.obj q8
                                                                                      (@ieval q12.obj q7.obj q13 (@ieval q16.obj q12.obj q17 i)))) (@stroke qi1 q19 (q4 (@ieval q7.obj q2.obj q8 (@ieval q12.obj q7.obj q13
                                                                                      (@ieval q16.obj q12.obj q17 i)))) (@OfNat.ofNat (NSA.Obj.El (fixed Nat)) (nat_lit 4) (@instOfNatAtLeastTwo (NSA.Obj.El (fixed Nat)) (nat_lit 4)
                                                                                      (@instNatCastHy Nat instNatCastNat) tailstock._proof_1))) (@earth qi1 q19 (q4 (@ieval q7.obj q2.obj q8 (@ieval q12.obj q7.obj q13
                                                                                      (@ieval q16.obj q12.obj q17 i)))) q22) :); have q104 := (@Transfer.Prog.plot_push _ _ q100 _ _ q103 q79
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q82 q102) :); have q106 := (@Transfer.Prog.plot_push _ _ q105 _ _ (fun i => Wind.blow (stroke q19 2) (Wind.blow
                                                                                      (stroke q19 4) (earth q19))) q60 (@Transfer.Prog.plot_read _ _ _ _ _ _ q63 q104) :); have q107 := (@Plot.app _ _ _ _ _ _ _ _ q43 (fun i => tailstock q19)
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q46 q106) :); have q110 := (fun (q108 : NSA.Obj.El q16.obj) => @instMaxLand._proof_1 qi1 q19 (q4 (ieval q8
                                                                                      (ieval q13 (ieval q17 q108)))) q22 (sea q19) (Wind.blow (stroke q19 2) (earth q19)) :); have q113 := (fun (q111 : NSA.Obj.El q16.obj) =>
                                                                                      @Rod.send._proof_1 qi1 q19 (q4 (ieval q8 (ieval q13 (ieval q17 q111)))) q22 q22 (Wind.pen (stroke q19 2)) (earth q19) :);
                                                                                      have q114 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q113 (@Transfer.Prog.plot_push q16 _ q100 _ _ q101 q79
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q99 q55)) :); have q115 := (@Transfer.Prog.plot_push _ _ q105 _ _ (fun i => Wind.blow (stroke q19 2)
                                                                                      (earth q19)) q60 q114 :); let q116 := (fun (i : NSA.Obj.El q16.obj) => @stock qi1 q19 (q4 (@ieval q7.obj q2.obj q8 (@ieval q12.obj q7.obj q13
                                                                                      (@ieval q16.obj q12.obj q17 i)))) :); have q117 := (@Plot.app _ _ _ _ _ _ _ _ q107 q116 (@Transfer.Prog.plot_read _ _ _ _ _ _ q110 q115) :);
                                                                                      have q120 := (fun (q118 : NSA.Obj.El q16.obj) => @instMaxLand._proof_1 qi1 q19 (q4 (ieval q8 (ieval q13 (ieval q17 q118)))) q22 (sea q19) (Wind.blow
                                                                                      (stroke q19 2) (wall q19 (step q19 (q4 (ieval q8 (ieval q13 (ieval q17 q118)))) (q14 (ieval q17 q118))) 4)) :); have q123 := (fun
                                                                                      (q121 : NSA.Obj.El q16.obj) => @Rod.send._proof_1 qi1 q19 (q4 (ieval q8 (ieval q13 (ieval q17 q121)))) q22 q22 (Wind.pen (stroke q19 2)) (wall q19
                                                                                      (step q19 (q4 (ieval q8 (ieval q13 (ieval q17 q121)))) (q14 (ieval q17 q121))) 4) :);
                                                                                      have q128 : (∀ (q124 : NSA.Obj.El q16.obj), Transfer.Prog.Fits (Sigma q105) (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) (fun ρ =>
                                                                                        Atlas.landSup ρ.1.2 ρ.2) (Transfer.Prog.push (Sigma q59) q105 (parcel q19 (q4 (ieval q8 (ieval q13 (ieval q17 q124)))) q22) (Transfer.Prog.push
                                                                                        ((_ : Sigma q53) × Type) q59 (parcel q19 (q4 (ieval q8 (ieval q13 (ieval q17 q124)))) q22) (Transfer.Prog.push (Sigma q53) (fun ρ => Type)
                                                                                        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : Sigma q47) × Nat.Primes) × ℕ) × ℝ) q53 (atlases q19) (Transfer.Prog.push
                                                                                        ((_ : (_ : Sigma q47) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : Sigma q47) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                                                                        (Sigma q47) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} q47 (fixed StationField) Transfer.Prog.empty q19.k) (q4 (ieval q8 (ieval q13
                                                                                        (ieval q17 q124))))) q19.n) q19.bar) (maps q19)) q22) (Wind.blow (ballast q19 (hnatCast (step q19 (q4 (ieval q8 (ieval q13 (ieval q17 q124)))) (q14
                                                                                        (ieval q17 q124))))) (earth q19))) (Wind.blow (stroke q19 4) (earth q19))) (parcel q19 (q4 (ieval q8 (ieval q13 (ieval q17 q124)))) q22)) := (fun
                                                                                      (q124 : NSA.Obj.El q16.obj) => let q125 : (Land q19 (q4 (ieval q8 (ieval q13 (ieval q17 q124)))) q22) := earth q19; (@instMaxLand._proof_1 qi1 q19 (q4
                                                                                      (ieval q8 (ieval q13 (ieval q17 q124)))) q22 (Wind.blow (ballast q19 (hnatCast (step q19 (q4 (ieval q8 (ieval q13 (ieval q17 q124)))) (q14
                                                                                      (ieval q17 q124))))) q125) (Wind.blow (stroke q19 4) q125) :) :); have q131 := (fun (q129 : NSA.Obj.El q16.obj) => @Rod.send._proof_1 qi1 q19 (q4
                                                                                      (ieval q8 (ieval q13 (ieval q17 q129)))) q22 q22 (Wind.pen (ballast q19 (hnatCast (step q19 (q4 (ieval q8 (ieval q13 (ieval q17 q129)))) (q14
                                                                                      (ieval q17 q129)))))) (earth q19) :); have q134 := (fun (q132 : NSA.Obj.El q16.obj) => @Wind.pen._proof_1 qi1 q19 (q4 (ieval q8 (ieval q13
                                                                                      (ieval q17 q132)))) (ballast q19 (hnatCast (step q19 (q4 (ieval q8 (ieval q13 (ieval q17 q132)))) (q14 (ieval q17 q132))))) :); have q137 := (fun
                                                                                      (q135 : NSA.Obj.El q16.obj) => @ballast._proof_1 qi1 q19 (q4 (ieval q8 (ieval q13 (ieval q17 q135)))) (hnatCast (step q19 (q4 (ieval q8 (ieval q13
                                                                                      (ieval q17 q135)))) (q14 (ieval q17 q135)))) :); have q140 := (fun (q138 : NSA.Obj.El q16.obj) => @hnatCast._proof_1 ℤ instNatCastInt (step q19 (q4
                                                                                      (ieval q8 (ieval q13 (ieval q17 q138)))) (q14 (ieval q17 q138))) :); have q143 := (fun (q141 : NSA.Obj.El q16.obj) => step._proof_1 q19 (q4 (ieval q8
                                                                                      (ieval q13 (ieval q17 q141)))) (q14 (ieval q17 q141)) :); have q144 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q143 (@Transfer.Prog.plot_push q16 _ _ _ _ _
                                                                                      (@Transfer.Prog.plot_push q16 _ _ _ _ _ q38 q50) (Plot.app (Plot.asLegal q5 q16) q25)) :); have q145 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _
                                                                                      (fun i => step q19 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q14 (ieval q17 i))) q31 q144 :); have q146 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _
                                                                                      (fun i => hnatCast (step q19 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q14 (ieval q17 i)))) (Transfer.Prog.plot_push _ q53 q51 q52)
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q140 q145) :); have q147 := (@Transfer.Prog.plot_push _ _ q76 _ _ (fun i => ballast q19 (hnatCast (step q19 (q4
                                                                                      (ieval q8 (ieval q13 (ieval q17 i)))) (q14 (ieval q17 i))))) (@Transfer.Prog.plot_push q16 _ _ _ _ _ (Transfer.Prog.plot_push _ q53 q51 q52) q54)
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q137 q146) :); have q148 := (@Transfer.Prog.plot_push _ _ q78 _ _ (fun i => Wind.pen (ballast q19 (hnatCast
                                                                                      (step q19 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q14 (ieval q17 i)))))) (@Transfer.Prog.plot_push q16 _ _ _ _ _ q55 q54)
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q134 q147) :); have q149 := (@Transfer.Prog.plot_push _ _ q100 _ _ q101 q148
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q99 q55) :); have q150 := (@Transfer.Prog.plot_push _ _ q59 _ _ (fun i => Wind.blow (ballast q19 (hnatCast (step q19
                                                                                      (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q14 (ieval q17 i))))) (earth q19)) q55 (@Transfer.Prog.plot_read _ _ _ _ _ _ q131 q149) :);
                                                                                      have q151 := (@Transfer.Prog.plot_push _ _ q105 _ _ q103 q150 (@Transfer.Prog.plot_read _ _ _ _ _ _ q82 q102) :);
                                                                                      have q152 := (@Transfer.Prog.plot_push _ _ q100 _ _ (fun i => wall q19 (step q19 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q14 (ieval q17 i))) 4) q79
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q128 q151) :); have q153 := (@Transfer.Prog.plot_push _ _ q105 _ _ (fun i => Wind.blow (stroke q19 2) (wall q19
                                                                                      (step q19 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q14 (ieval q17 i))) 4)) q60 (@Transfer.Prog.plot_read _ _ _ _ _ _ q123 q152) :);
                                                                                      have q154 := (@Plot.app _ _ _ _ _ _ _ _ q117 (fun i => rim q19 (step q19 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q14 (ieval q17 i))))
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q120 q153) :); have q155 := (@Plot.app _ _ _ _ _ _ _ _ q154 q116
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q110 q115) :); have q162 := (fun (q156 : NSA.Obj.El q16.obj) => fun (q157 : Strip q19 (q9 (ieval q13
                                                                                      (ieval q17 q156))) ∧ Strip q19 (q14 (ieval q17 q156))) (q158 : Settings.Has q21 (q4 (ieval q8 (ieval q13 (ieval q17 q156))))) =>
                                                                                      have q159 := (@master_fitsY qi1 _ qi2 _ _ q158 (@And.left _ _ q157) :); (And.intro q159 (@model_stageY qi1 z qi2 _ _ _ (@step_digits q19 _ _ q158
                                                                                      (@And.right _ _ q157))) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q155 q20) q162 (@plot_proof q16 _ q162) :) :); (@plot_fun q12 (fun i => Pen q19 (q4
                                                                                      (ieval q8 (ieval q13 i)))) (fun i x => Hom (Stage.obj (stageY z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)))) (Stage.obj (stageY z (q4 (ieval q8
                                                                                      (ieval q13 i))) (q14 i)))) q6 q164 (fun i => instLawElInternalSpaceDyn (rods q19 (q4 (ieval q8 (ieval q13 i))) q22 q22)) (fun i x => Hom.instLawZoneSpace)
                                                                                      (fun i r => render (Strip q19 (q9 (ieval q13 i)) ∧ Strip q19 (q14 i)) (stageY z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i))) (stageY z (q4 (ieval q8
                                                                                      (ieval q13 i))) (q14 i)) (tailstock q19) (stock q19) (rim q19 (step q19 (q4 (ieval q8 (ieval q13 i))) (q14 i))) (stock q19) r (q172 (q4 (ieval q8
                                                                                      (ieval q13 i))) (q9 (ieval q13 i)) (q14 i))) q173 :) :); (@plot_fun q7 (fun i => NSA.Obj.El q10) (fun i x => Pen q19 (q4 (ieval q8 i)) → Hom (Stage.obj
                                                                                      (stageY z (q4 (ieval q8 i)) (q9 i))) (Stage.obj (stageY z (q4 (ieval q8 i)) x))) q6 q176 (fun i => instLawElInternalSpaceDyn q10) (fun i x =>
                                                                                      instLawForallHom) (fun i y r => render (Strip q19 (q9 i) ∧ Strip q19 y) (stageY z (q4 (ieval q8 i)) (q9 i)) (stageY z (q4 (ieval q8 i)) y) (tailstock q19)
                                                                                      (stock q19) (rim q19 (step q19 (q4 (ieval q8 i)) y)) (stock q19) r (q172 (q4 (ieval q8 i)) (q9 i) y)) q175 :) :); (@plot_fun q2 (fun i => NSA.Obj.El q10)
                                                                                      (fun i x => (y : NSA.Obj.El q10) → Pen q19 (q4 i) → Hom (Stage.obj (stageY z (q4 i) x)) (Stage.obj (stageY z (q4 i) y))) q6 q179 (fun i =>
                                                                                      instLawElInternalSpaceDyn q10) (fun i x => instLawForallHom) (fun i x y r => render (Strip q19 x ∧ Strip q19 y) (stageY z (q4 i) x) (stageY z (q4 i) y)
                                                                                      (tailstock q19) (stock q19) (rim q19 (step q19 (q4 i) y)) (stock q19) r (q172 (q4 i) x y)) q178 :) :);
                                                                                      (@plot_fun q1 (fun i => HPrime) (fun i x => (x_1 y : NSA.Obj.El q10) → Pen q19 x → Hom (Stage.obj (stageY z x x_1)) (Stage.obj (stageY z x y))) q6
                                                                                         (Space.hom q6 q179) (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p x y r => render (Strip q19 x ∧ Strip q19 y)
                                                                                         (stageY z p x) (stageY z p y) (tailstock q19) (stock q19) (rim q19 (step q19 p y)) (stock q19) r (q172 p x y)) q181 :))
theorem legal_snip : Legal z.snip := by unfold snip; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_exposeDigit z J_2) (Plot.app
                                          (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                          (plot_id J_2)))) ‹Plot x_2›) (Transfer.Prog.plot_read ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
  (fun ρ => Atlas.Rod (ρ.1.2 ρ.1.1.1.1.2) ρ.2 ρ.2) (fun ρ => Atlas.Rod.id) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ =>
  Type) (Transfer.Prog.plot_push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ =>
  Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2))))) (legal_auto z.n J_2)) (legal_auto z.bar J_2)) (legal_auto (maps z.toParams) J_2)) (legal_auto z.L J_2)))

lemma sign_exposeDigit {r : z.Pen p} (hx : z.Strip x) (h : z.Digits p j y)
    (low : r.Sends z.tailstock z.tailstock) (high : r.Sends z.stock z.stock) :
    Paints (z.stageY p x) (z.stageY p y) (z.exposeDigit p x y r) (z.rim j) r := by
  have std : Paints (z.stageY p x) (z.stageY p y) (z.exposeDigit p x y r)
      (z.rim (z.step p y)) r :=
    paints_render ⟨hx,h.strip⟩ h.hp (low.to (z.tailstock_rim _)) high
  rcases le_total j (z.step p y) with l|l
  · exact std.mono (z.rim_anti l)
  have c : CanDraw (z.stageY p x) (z.stageY p y)
      z.tailstock z.stock (z.rim j) z.stock r :=
    ⟨z.master_fitsY h.hp hx,z.model_stageY h,low.to (z.tailstock_rim _),high⟩
  rw [std.eq (c.paints.mono (z.rim_anti l)) (z.model_stageY (z.step_digits h.hp h.strip)).fits]
  exact c.paints

lemma sign_snip (hx : z.Strip x) (h : z.Digits p j y) :
    Paints (p := p) (z.stageY p x) (z.stageY p y) (z.snip p x y) (z.rim j) 1 :=
  z.sign_exposeDigit hx h (Rod.sends_one.mpr le_rfl) (Rod.sends_one.mpr le_rfl)

lemma snip_iy (hp : z.Has p) (hx : z.Width x) (hy : z.Width y) (l : x ≤ₐ[z.G.v] y) :
    (z.snip p y x).comp (z.vy p x y 1) = Hom.id _ := by
  have h := z.step_digits hp hx.strip
  have m := z.model_stageY h
  exact ((z.sign_snip hy.strip h).comp (z.sign_iy hp (hx.pass hy (z.sharp_eq.symm ▸ l)))
    (Rod.sends_one.mpr (z.tailstock_rim _))).eq_same m.paints_id m.fits
    (by rw [one_mul]; exact z.nib_one)

lemma snip_comp (hp : z.Has p) (hx : z.Strip x) (hy : z.Strip y) (hw : z.Strip w)
    (l : x ≤ₐ[z.G.v] y) :
    (z.snip p y x).comp (z.snip p w y) = z.snip p w x := by
  have j := z.step_digits hp hy
  have i := (z.step_digits hp hx).min j l
  exact ((z.sign_snip hy i).comp (z.sign_snip hw j)
    (Rod.sends_one.mpr (z.rim_anti (min_le_right ..)))).eq_same (z.sign_snip hw i)
    (z.model_stageY i).fits (one_mul _)

lemma pass_pow {e : ℕˢ} (hx : z.Width x) (hy : z.Width y)
    (l : x + z.fare p e ≤ₐ[z.G.v] y) :
    z.Pass x y (z.powMat p e) := by
  constructor <;> first | assumption | exact z.ok_powMat p e | rw [z.sharp_eq]; (set_option backward.isDefEq.respectTransparency false in
                                                                                 rename_i qi1 _
                                                                                 let q2 := z.toParams
                                                                                 let q3 := q2.toSettings
                                                                                 let q4 := Scale.v q3.G
                                                                                 let q5 := Params.ht q2 (powMat q2 p (hnatCast e))
                                                                                 let q6 := x + q5
                                                                                 have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                                 let q9 := q6 - y
                                                                                 let q10 := max q9 0
                                                                                 let q11 := Tropic.Step.zero q8
                                                                                 let q12 := Tropic.Op.sub q8 q10 q11
                                                                                 let q13 := fare q2 p (hnatCast e)
                                                                                 let q14 := Tropic.Step.one q8
                                                                                 let q15 := Tropic.Op.sub q8 q5 (hintCast (hnatCast e) * HPrime.log p / hnatCast q3.n)
                                                                                 let q16 : (Tropic.Basis q8) := { base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q12) fun h => q11)
                                                                                                                    (Tropic.fork q8 2 (fun h => q10) fun h => max (x + q13 - y) 0)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q14) fun h =>
                                                                                                                    x) (Tropic.fork q8 6 (fun h => q5) fun h => q6))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => q9)
                                                                                   fun h => y) (Tropic.fork q8 10 (fun h => Tropic.Op.sub q8 q10 q9) fun h => q15)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => hintCast
                                                                                   (hnatCast e) * HPrime.log p / hnatCast q3.n) fun h => x + q13) (Tropic.fork q8 14 (fun h => x + q13 - y) fun h => Tropic.Op.sub q8 (max (x + q13 - y) 0)
                                                                                   (x + q13 - y)))) }
                                                                                 have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 0 q12 31 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 q11 31 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q8 q16 2 q10 31 rfl rfl) (Tropic.Op.subRow q8 q10 q11)
                                                                                 have q18 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzNeg _ _ _ q17)
                                                                                 have q19 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q8 q16 1 q11 31 rfl rfl) rfl
                                                                                 let q21 := Tropic.Step.two q8
                                                                                 have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 5 x 31 rfl rfl) _ _ (Tropic.spot_intro q8 q16 6 q5 31 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q8 q16 7 q6 31 rfl rfl) rfl
                                                                                 have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q9 _ (@Tropic.spot_intro q8 q16 8 q9 31 rfl rfl) y _
                                                                                   (@Tropic.spot_intro q8 q16 9 y 31 rfl rfl) q6 _ (Tropic.spot_intro q8 q16 7 q6 31 rfl rfl) (@Tropic.Op.subRow q8 q6 y)))
                                                                                 have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzPlus q8 q16 _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 10 _ 31 rfl rfl) q9 _
                                                                                   (@Tropic.spot_intro q8 q16 8 q9 31 rfl rfl) q10 _ (Tropic.spot_intro q8 q16 2 q10 31 rfl rfl) (@Tropic.Op.subRow q8 q10 q9)) _ (Tropic.Lin.rzNeg _ _ _ q17))
                                                                                 have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q16 q15 _ (@Tropic.spot_intro q8 q16 11 q15 31 rfl rfl) _ _
                                                                                   (@Tropic.spot_intro q8 q16 12 _ 31 rfl rfl) q5 _ (Tropic.spot_intro q8 q16 6 q5 31 rfl rfl) (@Tropic.Op.subRow q8 q5 _)) _ (@Tropic.Lin.rzNeg q8 q16 _
                                                                                   (@Tropic.Lin.radd q8 q16 x _ (Tropic.spot_intro q8 q16 5 x 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 12 _ 31 rfl rfl) _ _
                                                                                   (@Tropic.spot_intro q8 q16 13 _ 31 rfl rfl) rfl))
                                                                                 have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 14 _ 31 rfl rfl) y _ (@Tropic.spot_intro q8 q16 9 y 31 rfl rfl) _ _
                                                                                   (@Tropic.spot_intro q8 q16 13 _ 31 rfl rfl) (@Tropic.Op.subRow q8 _ y)) _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 _ _
                                                                                   (@Tropic.spot_intro q8 q16 15 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 14 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 3 _ 31 rfl rfl)
                                                                                   (@Tropic.Op.subRow q8 _ _)))
                                                                                 have q28 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
                                                                                 have q29 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                                                                                 have q30 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q16 1 q11 31 rfl rfl) q29
                                                                                 let q36 := q3.bar
                                                                                 have q37 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.u) q36 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                 have q38 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q36 q14 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q37)
                                                                                 have q46 := @Iff.mp (q5 ≤ q13) (Tropic.Good q8 true true q15) (@Tropic.Op.leSub q8 q5 _) (ht_powMat q2 p e)
                                                                                 have q47 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q16 11 q15 31 rfl rfl) q46
                                                                                 have q49 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q8 q16 15 _ 31 rfl rfl) (@Tropic.Op.maxX q8 _ q11)
                                                                                 have q71 := fun (q1 : ¬AlmostLE q4 q6 y) => have q35 := (fun (q34 : ¬Tropic.Cmp q8 q4 q14 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :);
                                                                                   have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q38 :); have q41 := (fun (q31 : ¬Tropic.Good q8 false false
                                                                                   (Tropic.Op.sub q8 q10 q9)) => have q32 := (Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q8 q16 0 q12 31 rfl rfl)
                                                                                   (Tropic.Op.maxComp q8 q9 q11 q31) :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) q19 (Tropic.Pack.spot (Nat.pow 31 0)) q32 :);
                                                                                   (Tropic.Lin.finish q8 q16 false q10 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q8 q16 2 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q33) 0
                                                                                   (@Tropic.checked q8 q16 _ 31 rfl rfl) q39 :) :); have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :);
                                                                                   have q43 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q8 q16 10 _ 31 rfl rfl) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                   (Nat.pow 31 1)) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ _
                                                                                   (Tropic.Lin.ofZero _ _ true q12 _ q28) _ q44 :); have q57 := (fun (q52 : Tropic.Good q8 true true q12) => have q53 := (Tropic.Step.sign_zero _ q12
                                                                                   (Tropic.Op.maxY q8 q9 q11) q52 :); have q54 := (Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q8 q16 0 q12 31 rfl rfl) q53 :);
                                                                                   have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) q19 (Tropic.Pack.spot (Nat.pow 31 0)) q54 :);
                                                                                   (Tropic.Lin.finish q8 q16 false q10 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q8 q16 2 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q55) 0
                                                                                   (@Tropic.checked q8 q16 _ 31 rfl rfl) q39 :) :); have q59 := (fun (q22 : ¬Tropic.Promo q8 true q12 (max (x + q13 - y) 0)) =>
                                                                                   have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q16 3 _ 31 rfl rfl) q22 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 31 3))) q48 (Tropic.Pack.spot (Nat.pow 31 15)) q49 :); have q51 := (Tropic.Lin.plus q8 q16 true q12 (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 31 11))) q47 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.spot (Nat.pow 31 15))) q50 :);
                                                                                   (Tropic.Lin.finish q8 q16 true q12 true (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.spot_intro q8 q16 0 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot
                                                                                   (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))
                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11))
                                                                                   (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 31 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 14)))
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 31 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 31 3))) (Tropic.Pack.spot (Nat.pow 31 15))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q51) 0 (@Tropic.checked q8 q16 _ 31 rfl rfl) q57 :) :);
                                                                                   have q60 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59) :); have q63 := (fun (q61 : Tropic.Good q8 false false q12) =>
                                                                                   Tropic.Lin.finish q8 q16 false q10 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q8 q16 2 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 0)))) (@Tropic.Lin.plus q8 q16 _ q10 _ q18 _
                                                                                   (@Tropic.Lin.plus q8 q16 _ q10 _ q19 _ (@Tropic.Lin.ofGood q8 q16 _ q10 _ q12 _ (Tropic.spot_intro q8 q16 0 q12 31 rfl rfl) q61))) 0
                                                                                   (@Tropic.checked q8 q16 _ 31 rfl rfl) q39 :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 4 q14 31 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q8 q16 2 q10 31 rfl rfl) (Classical.byContradiction q35) q38 (Tropic.Mag.rootMark q8 q4) :); have q67 := (fun
                                                                                   (q20 : Tropic.Cmp q8 q21 q10 q12) => have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.plus q8 q16 q4 _ (@Tropic.Mag.weak q8 q16 q4 q21 q12 _
                                                                                   (Tropic.spot_intro q8 q16 0 q12 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 3 _ 31 rfl rfl) q60 q63 (@Tropic.Mag.twoMark q8 q4)) _
                                                                                   (@Tropic.Mag.weak q8 q16 q4 q21 q10 _ (Tropic.spot_intro q8 q16 2 q10 31 rfl rfl) q12 _ (Tropic.spot_intro q8 q16 0 q12 31 rfl rfl) q20 q39
                                                                                   (@Tropic.Mag.twoMark q8 q4))) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q16 3 _ 31 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q8 q16 4 q14 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) (Tropic.Step.cmp_link _ q21 _ _ q60 q63) _ q65
                                                                                   (@Tropic.checked q8 q16 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :); have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                   (Tropic.spot_intro q8 q16 0 q12 31 rfl rfl) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) q19 (Tropic.Pack.spot
                                                                                   (Nat.pow 31 0)) q68 :); (Tropic.Lin.finish q8 q16 false q10 false (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro _ _ 2 _ 31 rfl rfl) (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1)))
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot
                                                                                                              (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q69) 0 (@Tropic.checked q8 q16 _ 31 rfl rfl) q39 :)
                                                                                 exact Classical.byContradiction q71)

omit [PrismAPI] in
lemma _root_.OAI.NumberTheory.RankCircuits.Square.Params.Digits.clip {z : Params} (h : z.Digits p j x)
    {e : ℕˢ} (l : x ≤ₐ[z.G.v] z.fare p e) : z.Digits p (Min.min j e) x := by
  rcases le_total j e with a|a
  · rwa [min_eq_left a]
  rw [min_eq_right a]
  have := (z.fare_nat_le (p := p)).mpr a
  exact ⟨h.hp,h.strip,by (set_option backward.isDefEq.respectTransparency false in
                          let q2 := z.toSettings
                          let q3 := Scale.v q2.G
                          let q4 := fare z p (hnatCast e)
                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                          let q8 := x - q4
                          let q9 := max q8 0
                          let q10 := Tropic.Op.sub q7 q9 q8
                          let q11 := fare z p (hnatCast j) - x
                          let q12 := Tropic.Step.one q7
                          let q13 := q4 - x
                          let q14 := Tropic.Step.zero q7
                          let q15 := Tropic.Op.sub q7 (hintCast (hnatCast e) * HPrime.log p / hnatCast q2.n) (hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n)
                          let q16 : (Tropic.Basis q7) := { base := 21, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q11) (Tropic.fork q7 1 (fun h => q12) fun h => q13)) (Tropic.fork q7 3 (fun h => q10)
                                                             (Tropic.fork q7 4 (fun h => x) fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q8) (Tropic.fork q7 7 (fun h =>
                            hintCast (hnatCast e) * HPrime.log p / hnatCast q2.n) fun h => q9)) (Tropic.fork q7 9 (fun h => Tropic.Op.sub q7 q9 q14) (Tropic.fork q7 10 (fun h => q14) fun h => q15))) }
                          have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 3 q10 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 6 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 8 q9 21 rfl rfl) (Tropic.Op.subRow q7 q9 q8)
                          have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 9 _ 21 rfl rfl) q14 _ (@Tropic.spot_intro q7 q16 10 q14 21 rfl rfl) q9 _ (Tropic.spot_intro q7 q16 8 q9 21 rfl rfl)
                            (@Tropic.Op.subRow q7 q9 q14)) _ (@Tropic.Lin.radd q7 q16 q15 _ (@Tropic.spot_intro q7 q16 11 q15 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 5 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 7 _ 21 rfl rfl)
                            (@Tropic.Op.subRow q7 _ _))
                          have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                          have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 _ _ (@Tropic.Lin.radd q7 _ q11 _ (@Tropic.spot_intro q7 _ 0 q11 21 rfl rfl) x _ (@Tropic.spot_intro q7 _ 4 x 21 rfl rfl) _ _
                            (@Tropic.spot_intro q7 _ 5 _ 21 rfl rfl) (@Tropic.Op.subRow q7 _ x)) _ (@Tropic.Lin.radd q7 _ q8 _ (@Tropic.spot_intro q7 _ 6 q8 21 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 7 _ 21 rfl rfl) x _
                            (@Tropic.spot_intro q7 _ 4 x 21 rfl rfl) (@Tropic.Op.subRow q7 x _))) _ q19
                          have q21 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14)
                          have q22 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q16 10 q14 21 rfl rfl) q21
                          have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q22
                          let q26 := Tropic.Step.two q7
                          have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q8 _ (Tropic.spot_intro q7 q16 6 q8 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 7 _ 21 rfl rfl) x _
                            (@Tropic.spot_intro q7 q16 4 x 21 rfl rfl) (@Tropic.Op.subRow q7 x _))) _ q17
                          have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q13 _ (Tropic.spot_intro q7 q16 2 q13 21 rfl rfl) x _ (@Tropic.spot_intro q7 q16 4 x 21 rfl rfl) _ _
                            (@Tropic.spot_intro q7 q16 7 _ 21 rfl rfl) (@Tropic.Op.subRow q7 _ x))) _ q27
                          have q32 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                          have q33 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q2.bar q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                          have q34 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q12 (And.left q32) (Tropic.Step.cmp_z _ _ _ _ q33)
                          have q47 := @Iff.mp (q4 ≤ fare z p (hnatCast j)) (Tropic.Good q7 true true q15) (@Tropic.Op.leSub q7 _ _) this
                          have q48 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q16 11 q15 21 rfl rfl) q47
                          have q60 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q12 q11) (@Iff.refl _) (Digits.approx h)
                          have q61 := Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
                          have q63 := fun (q1 : ¬AlmostEq q3 q4 x) => have q31 := (fun (q30 : ¬Tropic.Cmp q7 q3 q12 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q35 := (Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction q31) q34 :); have q37 := (fun (q29 : Tropic.Cmp q7 q26 q13 q9) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 8 q9 21 rfl rfl) _ _
                            (Tropic.spot_intro q7 q16 1 q12 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) (Tropic.Step.cmp_link _ _ _ _ q29 q35) _ (@Tropic.Mag.plus q7 q16 q3 _ (@Tropic.Mag.weak q7 q16 q3 q3 q12 _
                            (Tropic.spot_intro q7 q16 1 q12 21 rfl rfl) q13 _ (Tropic.spot_intro q7 q16 2 q13 21 rfl rfl) (Classical.byContradiction q31) q34 (@Tropic.Mag.rootMark q7 q3)) _ (@Tropic.Mag.weak q7 q16 q3 q26 q13 _
                            (Tropic.spot_intro q7 q16 2 q13 21 rfl rfl) q9 _ (Tropic.spot_intro q7 q16 8 q9 21 rfl rfl) q29 q35 (@Tropic.Mag.twoMark q7 q3))) (@Tropic.checked q7 q16 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :) :);
                            have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q16 8 q9 21 rfl rfl) q37 :); have q43 := (fun (q25 : ¬Tropic.Cmp q7 q26 q13 q10) => have q39 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                            (Tropic.spot_intro q7 q16 3 q10 21 rfl rfl) q25 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 8)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q39 :);
                            have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q13 _ q28) _ q40 :); (Tropic.Lin.finish q7 q16 false q13 true (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q7 q16 2 q13 21 rfl rfl)
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))) (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) q41 0 (@Tropic.checked q7 q16 _ 21 rfl rfl) q35 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction q43) q35 :); have q45 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q9 q14) true (Tropic.Op.maxComp q7 q8 q14 q44) :); have q46 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                            (@Tropic.spot_intro q7 q16 9 _ 21 rfl rfl) q45 :); have q49 := (Tropic.Lin.plus q7 q16 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q46 (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 21 11))) q48 :); have q54 := (fun (q51 : Tropic.Good q7 true true q10) => have q52 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxX q7 q8 q14) q51 :); (Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction q43) q35 q52 :) :); have q56 := (fun (q5 : ¬Tropic.Promo q7 true q10 q11) => have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q11 21 rfl rfl) q5 :);
                            have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q24 _ q49 :); (Tropic.Lin.finish q7 q16 true q10 true (Tropic.Pack.spot (Nat.pow 21 3))
                            (@Tropic.spot_intro q7 _ 3 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot
                            (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 21 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 21 11)))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q50) 0 (@Tropic.checked q7 q16 _ 21 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :);
                            have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 2 q13 21 rfl rfl) (Classical.byContradiction q31) q34 (Tropic.Mag.rootMark q7 q3) :);
                            have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.plus q7 q16 q3 _ (@Tropic.Mag.weak q7 q16 q3 q26 q13 _ (Tropic.spot_intro q7 q16 2 q13 21 rfl rfl) q10 _ (Tropic.spot_intro q7 q16 3 q10 21 rfl rfl)
                            (Classical.byContradiction q43) q35 (@Tropic.Mag.twoMark q7 q3)) _ (@Tropic.Mag.weak q7 q16 q3 q26 q10 _ (Tropic.spot_intro q7 q16 3 q10 21 rfl rfl) q11 _ (Tropic.spot_intro q7 q16 0 q11 21 rfl rfl) q57 q44
                            (@Tropic.Mag.twoMark q7 q3))) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q12 21 rfl rfl) q60
                            (Tropic.Step.cmp_link _ q26 _ _ q57 q44) _ q59 q61 :); (Tropic.Mag.finish _ _ q62 :)
                          exact Classical.byContradiction q63)⟩

lemma snip_shift_zero (hp : z.Has p) {e : ℕˢ} (hx : z.Width x) (hy : z.Width y)
    (l : x + z.fare p e ≤ₐ[z.G.v] y) (hw : z.Width w) (small : w ≤ₐ[z.G.v] z.fare p e) :
    (z.snip p y w).comp (z.vy p x y (z.powMat p e)) = 0 := by
  have i := (z.step_digits hp hw.strip).clip small
  have m := z.model_stageY i
  have t := (z.sign_snip hy.strip i).comp (z.sign_iy hp (z.pass_pow hx hy l))
    (Rod.sends_one.mpr (z.tailstock_rim _))
  rw [one_mul] at t
  refine t.eq_of (m.paints_zero _) (z.master_fitsY hp hx.strip) m.fits ?_
  suffices s : (z.nib (p := p) (z.powMat p e)).Sends z.stock
      (z.rim (min (z.step p w) e)) from
    s.sub (fun _ _ _ => by rw [Rod.zero_hit]; simp)
  refine z.raise_send (z.nib_sea (z.ok_powMat p e)) ?_
  rw [z.nib_p, ← Rod.send_iff]
  exact (z.ballast_anti (by (suffices q0 : ∀ {w : ℝ} (capture : ℕ) {p : Nat.Primes} {e : ℕ}, LE.le (α := ℤ) (Nat.cast (min ⌈w * Nat.cast capture / Real.log (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p)))⌉₊ e)) (Nat.cast e) from (by
                                set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 _
                                let q10 := step z.toParams p w
                                let q11 := min q10 e
                                have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 w q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ w _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q33 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q4 q12 q5 :);
                                  have q31 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q6 q13 q7 :);
                                  have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (step._proof_1 z.toParams p w) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => ⌈q2 i * Nat.cast (q4 i) / Real.log
                                  (Nat.cast (q6 i).val)⌉₊) (@Transfer.Prog.models_empty q1) q15 :); have q29 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 e q8) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                  (fixed ℕ) _ e _ q8 q16 q9 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat q10 e) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _
                                  (fun i => min ⌈q2 i * Nat.cast (q4 i) / Real.log (Nat.cast (q6 i).val)⌉₊ (q8 i)) (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                                  (@hnatCast._proof_1 ℤ instNatCastInt q11) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast q11) _ (fun i => Nat.cast (min ⌈q2 i * Nat.cast (q4 i) / Real.log (Nat.cast
                                  (q6 i).val)⌉₊ (q8 i))) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ q8 (@Transfer.Prog.models_empty q1) q9 :);
                                  have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt e) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast e) _ (fun i => Nat.cast
                                  (q8 i)) q21 q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q27 := (fun (q26 : ShelfModel.Sample) => @q0 (q2 q26) (q4 q26) (q6 q26) (q8 q26) :);
                                  (Transfer.doneBase q1 _ (Transfer.finish _ _ q25 q27) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                  (@Transfer.tr_std q1 Type Nat.Primes) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q35 :)
                                exact Transfer.doneClose _ _ q37); clear p w snip_shift_zero hp e l hw small i m t; intro w capture p e); exact_mod_cast min_le_right _ _) _).trans le_sup_left

end Boat
end OAI.NumberTheory.RankCircuits.Square
