-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.Hem
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.Crochet
public import OAI.NumberTheory.EllipticRank.QBar.Flat
public import OAI.NumberTheory.RankCircuits.Rectangle.Crop

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open HX NSA Growth
open Square.Params
open scoped Classical

namespace Hem
variable (z : Sheets true)

variable [Bound z] {x y w : ℝˢ} {A : z.mat}

/-- Vertical map. Branch on internal envelope instead of Pass:
trim along complement there, put zero outside. Thus legal family and correct on Pass. -/
def vx (x y : ℝˢ) (A : z.mat) : z.V x ⟶ₕ z.V y :=
  if h : Ready z x y A then
    Crochet.baste _ _ _ _ (reserve z h).1 (reserve z h).2
  else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem legal_vx : Legal (vx z) := by unfold vx; (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1
                                                           let q5 := fixed ℝ
                                                           let q7 := internalSpace Dyn
                                                           let q15 := z.toChassis
                                                           let q16 := q15.toParams
                                                           let q17 := mat q16
                                                           have q19 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                           let q24 := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2
                                                           let q28 := q16.toSettings
                                                           let q34 := fun (ρ : PUnit.{1}) => StationField
                                                           have q35 := instAllLegalEl (fixed (Option ((_ : (_ : Sigma q34) × Type) × Type)))
                                                           let q36 := q28.L
                                                           let q45 : (Hy ℝ) := hnatCast q28.n
                                                           let q79 := (Chassis.C q15).zoneSpace
                                                           have q84 := fun (q80 : NSA.Obj.El q5) (q81 : NSA.Obj.El q5) (q82 : NSA.Obj.El q17) (q83 : Ready z q80 q81 q82) => And.left (@reserve _ qi1 _ _ _ q83)
                                                           have q89 := fun (q85 : NSA.Obj.El q5) (q86 : NSA.Obj.El q5) (q87 : NSA.Obj.El q17) (q88 : Ready z q85 q86 q87) => And.right (@reserve _ qi1 _ _ _ q88)
                                                           let q107 := Space.hom q7 q79
                                                           exact fun (q1 : Probe) => have q109 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) => have q106 := (fun
                                                             (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q2.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El q5) (q11 : Plot q10) =>
                                                             have q104 : (∀ (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q8.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El q17), Plot q14 → Plot fun i => if h : (fun i => Ready z (q4 (ieval q9
                                                               (ieval q13 i))) (q10 (ieval q13 i)) (q14 i)) i then Crochet.baste (Sheets.v z (q4 (ieval q9 (ieval q13 i)))) (Sheets.v z (q10 (ieval q13 i))) (tail z (q10 (ieval q13 i)))
                                                               (Chassis.track q15 (q14 i)) (q84 (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i)) (q14 i) h) (q89 (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i)) (q14 i) h) else 0) := (fun
                                                             (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q8.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El q17) (q18 : Plot q14) => have q20 := (@legal_auto _ _ _ q19
                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q5 Transfer.Prog.empty 0) q12 :); have q21 := (Plot.app (@legal_ieval_const q12.obj q8.obj q13 q12) (plot_id q12) :);
                                                             have q22 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q12) q21 :); have q23 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q20 (Plot.app (Plot.asLegal q6 q12) q22) :);
                                                             have q25 := (Plot.app (legal_and q12) (Transfer.Prog.plot_readProp _ q24 q23) :); have q26 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q12 :);
                                                             have q27 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q26 (Plot.app (Plot.asLegal q6 q12) q22) :); have q29 := (@legal_auto _ _ _ (instAllLegalEl q5) q28.bar q12 :);
                                                             have q30 := (Transfer.Prog.plot_readProp _ q24 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q27 q29) :); have q31 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q20 (Plot.app
                                                             (Plot.asLegal q11 q12) q21) :); have q32 := (Plot.app (legal_and q12) (Transfer.Prog.plot_readProp _ q24 q31) :); have q33 := (Plot.app q32
                                                             (@Transfer.Prog.plot_readProp q12 _ q24 _ (@Transfer.Prog.plot_push q12 _ _ _ _ _ (@Transfer.Prog.plot_push q12 (PUnit.{1}) _ _ _ _ q26 (Plot.app
                                                             (Plot.asLegal q11 q12) q21)) q29)) :); have q37 := (@legal_auto _ _ _ q35 (Transfer.Prog.push ((_ : Sigma q34) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                             (Transfer.Prog.push (Sigma q34) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} q34 (fixed StationField) Transfer.Prog.empty q16.k) q36) q36) q12 :);
                                                             have q38 := (Transfer.Prog.plot_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q37 q18 :); have q39 := (Transfer.Prog.plot_readProp _ (fun ρ => Integral ρ.2) q38 :);
                                                             have q40 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q12) (fun i => OK q16 (q14 i)) q39 :); have q43 := (fun (q41 : NSA.Obj.El q12.obj) => @instAddHy._proof_1 ℝ Real.instAdd (q4
                                                             (ieval q9 (ieval q13 q41))) (ht q16 (q14 q41)) :); have q47 := (fun (q44 : NSA.Obj.El q12.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht (q14 q44)) q45 :);
                                                             have q49 := (fun (q48 : NSA.Obj.El q12.obj) => @NF.ht._proof_1 q16.k q36 q36 (q14 q48) :); have q50 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => NF.ht (q14 i)) q26
                                                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q38) :); have q51 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q50 (@legal_auto _ _ _ (instAllLegalEl q5) q45 q12) :);
                                                             have q52 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => ht q16 (q14 i)) q27 (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q51) :); have q53 := (Transfer.Prog.plot_push _
                                                             (fun ρ => ℝ) q26 (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 q52) :); have q54 := (Transfer.Prog.plot_readProp _ q24 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q53 q29) :);
                                                             have q55 := (Plot.app (Plot.app (legal_and q12) q33) (Plot.app q40 q54) :); have q56 := (Plot.app (Plot.app (legal_and q12) (Plot.app q25 q30)) q55 :); have q77 := (fun
                                                             (q57 : Probe) (q58 : NSA.Obj.El (Arr q57.obj q12.obj)) (q59 : ∀ (j : NSA.Obj.El q57.obj), Ready z (q4 (ieval q9 (ieval q13 (ieval q58 j)))) (q10 (ieval q13 (ieval q58 j))) (q14
                                                             (ieval q58 j))) (q60 : Plot q59) => have q61 := (@Crochet.legal_baste q28.G (Chassis.sigX q15) (Chassis.C q15) q57 :); have q62 := (@legal_auto _ _ _
                                                             (Knobs.allWire q15.motor.sigX.toKnobs) (Chassis.w q15) q57 :); have q63 := (Plot.app (@legal_ieval_const q57.obj q12.obj q58 q57) (plot_id q57) :); have q64 := (Plot.app
                                                             (@legal_ieval_const q12.obj q8.obj q13 q57) q63 :); have q65 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q57) q64 :); have q66 := (Plot.app (@Sheets.legal_v true z q57)
                                                             (Plot.app (Plot.asLegal q6 q57) q65) :); have q67 := (Plot.app (@Sheets.legal_v true z q57) (Plot.app (Plot.asLegal q11 q57) q64) :); have q68 := (Plot.app (Plot.app (Plot.app
                                                             (Plot.app q61 q62) q62) q66) q67 :); have q69 := (Plot.app (legal_tail z q57) (Plot.app (Plot.asLegal q11 q57) q64) :); have q70 := (Plot.app (Chassis.legal_track q15 q57)
                                                             (Plot.app (Plot.asLegal q18 q57) q63) :); have q72 := (fun (q71 : NSA.Obj.El q57.obj) => And.left (@reserve _ qi1 _ _ _ (q59 q71)) :); have q73 := (@Plot.app _ _ _ _ _ _ _ _
                                                             (Plot.app (Plot.app q68 q69) q70) q72 (@plot_proof q57 _ q72) :); have q75 := (fun (q74 : NSA.Obj.El q57.obj) => And.right (@reserve _ qi1 _ _ _ (q59 q74)) :);
                                                             (@Plot.app _ _ _ _ _ _ _ _ q73 q75 (@plot_proof q57 _ q75) :) :); let q78 := (fun i => Ready z (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i)) (q14 i) :);
                                                             have q90 := (@plot_fun q12 q78 (fun i x => Hom (Zone.obj (Sheets.v z (q4 (ieval q9 (ieval q13 i))))) (Zone.obj (Sheets.v z (q10 (ieval q13 i))))) (trivialSpace Unit) q79 (fun i =>
                                                             instLawTrivialSpaceUnit (Ready z (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i)) (q14 i))) (fun i x => Hom.instLawZoneSpace) (fun i h => Crochet.baste (Sheets.v z (q4 (ieval q9
                                                             (ieval q13 i)))) (Sheets.v z (q10 (ieval q13 i))) (tail z (q10 (ieval q13 i))) (Chassis.track q15 (q14 i)) (q84 (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i)) (q14 i) h) (q89
                                                             (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i)) (q14 i) h)) q77 :); have q101 := (fun (q91 : Probe) (q92 : NSA.Obj.El (Arr q91.obj q12.obj))
                                                             (q93 : ∀ (j : NSA.Obj.El q91.obj), ¬Ready z (q4 (ieval q9 (ieval q13 (ieval q92 j)))) (q10 (ieval q13 (ieval q92 j))) (q14 (ieval q92 j))) (q94 : Plot q93) =>
                                                             have q95 := (@Hom.legal_zero q28.G (Chassis.sigX q15) (Chassis.C q15) q91 :); have q96 := (Plot.app (@legal_ieval_const q91.obj q12.obj q92 q91) (plot_id q91) :);
                                                             have q97 := (Plot.app (@legal_ieval_const q12.obj q8.obj q13 q91) q96 :); have q98 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q91) q97 :); have q99 := (Plot.app
                                                             (@Sheets.legal_V true z q91) (Plot.app (Plot.asLegal q6 q91) q98) :); have q100 := (Plot.app (@Sheets.legal_V true z q91) (Plot.app (Plot.asLegal q11 q91) q97) :); (Plot.app
                                                             (Plot.app q95 q99) q100 :) :); have q102 := (@plot_fun q12 (fun i => ¬Ready z (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i)) (q14 i)) (fun i x => Hom (Sheets.V z (q4 (ieval q9
                                                             (ieval q13 i)))) (Sheets.V z (q10 (ieval q13 i)))) (trivialSpace Unit) q79 (fun i => instLawTrivialSpaceUnit ¬Ready z (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i)) (q14 i))
                                                             (fun i x => Hom.instLawZoneSpace) (fun i h => 0) q101 :); (@plot_dite _ (fun i => Hom (Sheets.V z (q4 (ieval q9 (ieval q13 i)))) (Sheets.V z (q10 (ieval q13 i)))) _ _ q78
                                                             (fun i => Classical.propDecidable (Ready z (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i)) (q14 i))) _ _ q56 q90 q102 :) :); (@plot_fun q8 (fun i => NSA.Obj.El q17) (fun i x =>
                                                             Hom (Sheets.V z (q4 (ieval q9 i))) (Sheets.V z (q10 i))) q7 q79 (fun i => instLawElInternalSpaceDyn q17) (fun i x => Hom.instLawZoneSpace) (fun i A => if h : Ready z (q4
                                                             (ieval q9 i)) (q10 i) A then Crochet.baste (Sheets.v z (q4 (ieval q9 i))) (Sheets.v z (q10 i)) (tail z (q10 i)) (Chassis.track q15 A) (q84 (q4 (ieval q9 i)) (q10 i) A h) (q89 (q4
                                                             (ieval q9 i)) (q10 i) A h) else 0) q104 :) :); (@plot_fun q2 (fun i => NSA.Obj.El q5) (fun i x => NSA.Obj.El q17 → Hom (Sheets.V z (q4 i)) (Sheets.V z x)) q7 q107 (fun i =>
                                                             instLawElInternalSpaceDyn q5) (fun i x => instLawForallHom) (fun i y A => if h : Ready z (q4 i) y A then Crochet.baste (Sheets.v z (q4 i)) (Sheets.v z y) (tail z y)
                                                             (Chassis.track q15 A) (q84 (q4 i) y A h) (q89 (q4 i) y A h) else 0) q106 :) :);
                                                             (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => (y : NSA.Obj.El q5) → NSA.Obj.El q17 → Hom (Sheets.V z x) (Sheets.V z y)) q7 (Space.hom q7 q107) (fun i =>
                                                                instLawElInternalSpaceDyn q5) (fun i x => instLawForallHom) (fun i x y A => if h : Ready z x y A then Crochet.baste (Sheets.v z x) (Sheets.v z y) (tail z y)
                                                                (Chassis.track q15 A) (q84 x y A h) (q89 x y A h) else 0) q109 :))

lemma vx_map (h : z.Pass x y A) :
    vx z x y A = (z.v x).map _ _ (track_pass z h) := by
  rw [vx,dif_pos (ready z h)]
  exact Crochet.baste_eq ..

/-- Reduction preserves needed trim properties using zero heights. -/
lemma reserve_red {p : HPrime} (hp : z.Has p) (h : Ready z x y A) :
    z.Q.red p (z.v y) ⊓ z.Q.red p (tail z y) = ⊥ ∧
    (z.Q.red p (z.v x)).image (z.track A) ≤ z.Q.red p (z.v y) ⊔ z.Q.red p (tail z y) := by
  have v : z.Q.ht (z.v y) = 0 := Bound.height y
  have t : z.Q.ht (tail z y) = 0 :=
    le_antisymm ((z.Q.ht_image_le ..).trans (Bound.height _).le) (z.Q.ht_nonneg _)
  rw [← z.Q.red_sup v t hp,← z.Q.red_inf v t hp,(reserve z h).1,z.Q.red_bot]
  exact ⟨rfl,z.Q.red_carries _ _ _ _ (reserve z h).2⟩

/-- Same construction with reduced zones. -/
def vy₂ (p : HPrime) (x y : ℝˢ) (A : z.mat) : z.V₂ x p ⟶ₕ z.V₂ y p :=
  if h : z.Has p ∧ Ready z x y A then
    Crochet.baste _ _ _ _ (reserve_red z h.1 h.2).1 (reserve_red z h.1 h.2).2
  else 0

/-- Crop the latter. -/
def vy (p : HPrime) (x y : ℝˢ) (A : z.mat) : z.Vy x p ⟶ₕ z.Vy y p :=
  (vy₂ z p x y A).crop (z.B/2) z.B

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem legal_vy₂ : Legal (vy₂ z) := by unfold vy₂; (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1
                                                              let q6 := internalSpace Dyn
                                                              let q10 := fixed ℝ
                                                              let q19 := z.toChassis
                                                              let q20 := q19.toParams
                                                              let q21 := mat q20
                                                              have q23 := instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)))
                                                              let q24 := q20.toSettings
                                                              let q25 := q24.primes
                                                              have q32 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                              let q35 := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2
                                                              let q44 := fun (ρ : PUnit.{1}) => StationField
                                                              have q45 := instAllLegalEl (fixed (Option ((_ : (_ : Sigma q44) × Type) × Type)))
                                                              let q46 := q24.L
                                                              let q55 : (Hy ℝ) := hnatCast q24.n
                                                              let q72 := q24.G
                                                              have q83 := Settings.g_small q24
                                                              let q84 := (Chassis.Q q19).toQBar
                                                              let q99 := (Chassis.H q19).zoneSpace
                                                              have q106 := fun (q100 : HPrime) (q101 : NSA.Obj.El q10) (q102 : NSA.Obj.El q10) (q103 : NSA.Obj.El q21) (q104 : Settings.Has q24 q100 ∧ Ready z q101 q102 q103) =>
                                                                have q105 := (@reserve_red _ qi1 _ _ _ _ (@And.left _ _ q104) (@And.right _ _ q104) :); (And.left q105 :)
                                                              have q113 := fun (q107 : HPrime) (q108 : NSA.Obj.El q10) (q109 : NSA.Obj.El q10) (q110 : NSA.Obj.El q21) (q111 : Settings.Has q24 q107 ∧ Ready z q108 q109 q110) =>
                                                                have q112 := (@reserve_red _ qi1 _ _ _ _ (@And.left _ _ q111) (@And.right _ _ q111) :); (And.right q112 :)
                                                              let q134 := Space.hom q6 q99
                                                              let q137 := Space.hom q6 q134
                                                              exact fun (q1 : Probe) => have q139 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HPrime) (q5 : Plot q4) => have q136 := (fun (q7 : Probe)
                                                                (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q10) (q11 : Plot q9) => have q133 := (fun (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q7.obj))
                                                                (q14 : NSA.Obj.El q12.obj → NSA.Obj.El q10) (q15 : Plot q14) => have q131 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q12.obj))
                                                                (q18 : NSA.Obj.El q16.obj → NSA.Obj.El q21) (q22 : Plot q18) => have q26 := (@legal_auto _ _ _ q23 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                                                                (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) q25) q16 :); have q27 := (Plot.app
                                                                (@legal_ieval_const q16.obj q12.obj q17 q16) (plot_id q16) :); have q28 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q16) q27 :); have q29 := (Plot.app
                                                                (@legal_ieval_const q7.obj q2.obj q8 q16) q28 :); have q30 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q26 (Plot.app (Plot.asLegal q5 q16) q29) :);
                                                                have q31 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) q30 :); have q33 := (@legal_auto _ _ _ q32 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                ℝ) q10 Transfer.Prog.empty 0) q16 :); have q34 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q33 (Plot.app (Plot.asLegal q11 q16) q28) :); have q36 := (Plot.app (legal_and q16)
                                                                (Transfer.Prog.plot_readProp _ q35 q34) :); have q37 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q16 :);
                                                                have q38 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q37 (Plot.app (Plot.asLegal q11 q16) q28) :); have q39 := (@legal_auto _ _ _ (instAllLegalEl q10) q24.bar q16 :);
                                                                have q40 := (Transfer.Prog.plot_readProp _ q35 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q38 q39) :); have q41 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q33 (Plot.app
                                                                (Plot.asLegal q15 q16) q27) :); have q42 := (Plot.app (legal_and q16) (Transfer.Prog.plot_readProp _ q35 q41) :); have q43 := (Plot.app q42
                                                                (@Transfer.Prog.plot_readProp q16 _ q35 _ (@Transfer.Prog.plot_push q16 _ _ _ _ _ (@Transfer.Prog.plot_push q16 (PUnit.{1}) _ _ _ _ q37 (Plot.app
                                                                (Plot.asLegal q15 q16) q27)) q39)) :); have q47 := (@legal_auto _ _ _ q45 (Transfer.Prog.push ((_ : Sigma q44) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                (Transfer.Prog.push (Sigma q44) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} q44 (fixed StationField) Transfer.Prog.empty q20.k) q46) q46) q16 :);
                                                                have q48 := (Transfer.Prog.plot_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q47 q22 :); have q49 := (Transfer.Prog.plot_readProp _ (fun ρ => Integral ρ.2) q48 :);
                                                                have q50 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q16) (fun i => OK q20 (q18 i)) q49 :); have q53 := (fun (q51 : NSA.Obj.El q16.obj) => @instAddHy._proof_1 ℝ Real.instAdd (q9
                                                                (ieval q13 (ieval q17 q51))) (ht q20 (q18 q51)) :); have q57 := (fun (q54 : NSA.Obj.El q16.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht (q18 q54)) q55 :);
                                                                have q59 := (fun (q58 : NSA.Obj.El q16.obj) => @NF.ht._proof_1 q20.k q46 q46 (q18 q58) :); have q60 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => NF.ht
                                                                (q18 i)) q37 (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 q48) :); have q61 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q60 (@legal_auto _ _ _ (instAllLegalEl q10) q55 q16) :);
                                                                have q62 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => ht q20 (q18 i)) q38 (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 q61) :);
                                                                have q63 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q37 (@Transfer.Prog.plot_read _ _ _ _ _ _ q53 q62) :); have q64 := (Transfer.Prog.plot_readProp _ q35
                                                                (Transfer.Prog.plot_push _ (fun ρ => ℝ) q63 q39) :); have q65 := (Plot.app (Plot.app (legal_and q16) q43) (Plot.app q50 q64) :); have q66 := (Plot.app (Plot.app (legal_and q16)
                                                                (Plot.app q36 q40)) q65 :); have q67 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_and q16) q31) (fun i => Ready z (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i))
                                                                (q18 i)) q66 :); have q98 := (fun (q68 : Probe) (q69 : NSA.Obj.El (Arr q68.obj q16.obj)) (q70 : ∀ (j : NSA.Obj.El q68.obj), Settings.Has q24 (q4 (ieval q8 (ieval q13 (ieval q17
                                                                (ieval q69 j))))) ∧ Ready z (q9 (ieval q13 (ieval q17 (ieval q69 j)))) (q14 (ieval q17 (ieval q69 j))) (q18 (ieval q69 j))) (q71 : Plot q70) =>
                                                                have q73 := (@Crochet.legal_baste q72 (Chassis.sigX q19) (Chassis.H q19) q68 :); have q74 := (@legal_auto _ _ _ (Knobs.allWire q19.motor.sigX.toKnobs) (Chassis.w q19) q68 :);
                                                                have q75 := (Plot.app (@legal_ieval_const q68.obj q16.obj q69 q68) (plot_id q68) :); have q76 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q68) q75 :);
                                                                have q77 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q68) q76 :); have q78 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q68) q77 :); have q79 := (Plot.app
                                                                (Chassis.legal_red₂ q19 q68) (Plot.app (Plot.asLegal q5 q68) q78) :); have q80 := (Plot.app (@Sheets.legal_v true z q68) (Plot.app (Plot.asLegal q11 q68) q77) :);
                                                                have q81 := (Plot.app (Plot.app (Plot.app q73 q74) q74) (Plot.app (Plot.app q79 q74) q80) :); have q82 := (Plot.app (@Sheets.legal_v true z q68) (Plot.app
                                                                (Plot.asLegal q15 q68) q76) :); have q85 := (@QBar.legal_red q72 hPrimes q25 (2 * B q20) q19.motor.sigX q84 q68 :); have q86 := (Plot.app q85 (Plot.app
                                                                (Plot.asLegal q5 q68) q78) :); have q87 := (Plot.app (legal_tail z q68) (Plot.app (Plot.asLegal q15 q68) q76) :); have q88 := (Plot.app (Plot.app q81 (Plot.app
                                                                (Plot.app q79 q74) q82)) (Plot.app (Plot.app q86 q74) q87) :); have q89 := (Plot.app (Chassis.legal_track q19 q68) (Plot.app (Plot.asLegal q22 q68) q75) :); have q92 := (fun
                                                                (q90 : NSA.Obj.El q68.obj) => have q91 := (@reserve_red _ qi1 _ _ _ _ (And.left (q70 q90)) (@And.right _ _ (q70 q90)) :); (And.left q91 :) :);
                                                                have q93 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q88 q89) q92 (@plot_proof q68 _ q92) :); have q96 := (fun (q94 : NSA.Obj.El q68.obj) => have q95 := (@reserve_red _ qi1 _ _ _ _
                                                                (And.left (q70 q94)) (@And.right _ _ (q70 q94)) :); (And.right q95 :) :); (@Plot.app _ _ _ _ _ _ _ _ q93 q96 (@plot_proof q68 _ q96) :) :); have q114 := (@plot_fun q16
                                                                (fun i => Settings.Has q24 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) ∧ Ready z (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i)) (fun i x => Hom (Zone.obj
                                                                (Chassis.red₂ q19 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (Sheets.v z (q9 (ieval q13 (ieval q17 i)))))) (Zone.obj (Chassis.red₂ q19 (q4 (ieval q8 (ieval q13 (ieval q17 i))))
                                                                (Sheets.v z (q14 (ieval q17 i)))))) (trivialSpace Unit) q99 (fun i => instLawTrivialSpaceUnit (Settings.Has q24 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) ∧ Ready z (q9
                                                                (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i))) (fun i x => Hom.instLawZoneSpace) (fun i h => Crochet.baste (Chassis.red₂ q19 (q4 (ieval q8 (ieval q13 (ieval q17 i))))
                                                                (Sheets.v z (q9 (ieval q13 (ieval q17 i))))) (Chassis.red₂ q19 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (Sheets.v z (q14 (ieval q17 i)))) (q84.red (q4 (ieval q8 (ieval q13
                                                                (ieval q17 i)))) (tail z (q14 (ieval q17 i)))) (Chassis.track q19 (q18 i)) (q106 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i))
                                                                (q18 i) h) (q113 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i) h)) q98 :); have q128 := (fun (q115 : Probe)
                                                                (q116 : NSA.Obj.El (Arr q115.obj q16.obj)) (q117 : ∀ (j : NSA.Obj.El q115.obj), ¬(Settings.Has q24 (q4 (ieval q8 (ieval q13 (ieval q17 (ieval q116 j))))) ∧ Ready z (q9
                                                                (ieval q13 (ieval q17 (ieval q116 j)))) (q14 (ieval q17 (ieval q116 j))) (q18 (ieval q116 j)))) (q118 : Plot q117) => have q119 := (@Hom.legal_zero q72 (Chassis.sigX q19)
                                                                (Chassis.H q19) q115 :); have q120 := (Plot.app (@legal_ieval_const q115.obj q16.obj q116 q115) (plot_id q115) :); have q121 := (Plot.app
                                                                (@legal_ieval_const q16.obj q12.obj q17 q115) q120 :); have q122 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q115) q121 :); have q123 := (Plot.app
                                                                (@Sheets.legal_V₂ true z q115) (Plot.app (Plot.asLegal q11 q115) q122) :); have q124 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q115) q122 :);
                                                                have q125 := (Plot.app q123 (Plot.app (Plot.asLegal q5 q115) q124) :); have q126 := (Plot.app (@Sheets.legal_V₂ true z q115) (Plot.app (Plot.asLegal q15 q115) q121) :);
                                                                have q127 := (Plot.app q126 (Plot.app (Plot.asLegal q5 q115) q124) :); (Plot.app (Plot.app q119 q125) q127 :) :); have q129 := (@plot_fun q16 (fun i => ¬(Settings.Has q24 (q4
                                                                (ieval q8 (ieval q13 (ieval q17 i)))) ∧ Ready z (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i))) (fun i x => Hom (Sheets.V₂ z (q9 (ieval q13 (ieval q17 i))) (q4
                                                                (ieval q8 (ieval q13 (ieval q17 i))))) (Sheets.V₂ z (q14 (ieval q17 i)) (q4 (ieval q8 (ieval q13 (ieval q17 i)))))) (trivialSpace Unit) q99 (fun i =>
                                                                instLawTrivialSpaceUnit ¬(Settings.Has q24 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) ∧ Ready z (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i))) (fun i x =>
                                                                Hom.instLawZoneSpace) (fun i h => 0) q128 :); (@plot_dite _ (fun i => Hom (Sheets.V₂ z (q9 (ieval q13 (ieval q17 i))) (q4 (ieval q8 (ieval q13 (ieval q17 i))))) (Sheets.V₂ z
                                                                (q14 (ieval q17 i)) (q4 (ieval q8 (ieval q13 (ieval q17 i)))))) _ _ _ _ _ _ q67 q114 q129 :) :); (@plot_fun q12 (fun i => NSA.Obj.El q21) (fun i x => Hom (Sheets.V₂ z (q9
                                                                (ieval q13 i)) (q4 (ieval q8 (ieval q13 i)))) (Sheets.V₂ z (q14 i) (q4 (ieval q8 (ieval q13 i))))) q6 q99 (fun i => instLawElInternalSpaceDyn q21) (fun i x =>
                                                                Hom.instLawZoneSpace) (fun i A => if h : Settings.Has q24 (q4 (ieval q8 (ieval q13 i))) ∧ Ready z (q9 (ieval q13 i)) (q14 i) A then Crochet.baste (Chassis.red₂ q19 (q4
                                                                (ieval q8 (ieval q13 i))) (Sheets.v z (q9 (ieval q13 i)))) (Chassis.red₂ q19 (q4 (ieval q8 (ieval q13 i))) (Sheets.v z (q14 i))) (q84.red (q4 (ieval q8 (ieval q13 i))) (tail z
                                                                (q14 i))) (Chassis.track q19 A) (q106 (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) (q14 i) A h) (q113 (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i))
                                                                (q14 i) A h) else 0) q131 :) :); (@plot_fun q7 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q21 → Hom (Sheets.V₂ z (q9 i) (q4 (ieval q8 i))) (Sheets.V₂ z x (q4
                                                                (ieval q8 i)))) q6 q134 (fun i => instLawElInternalSpaceDyn q10) (fun i x => instLawForallHom) (fun i y A => if h : Settings.Has q24 (q4 (ieval q8 i)) ∧ Ready z
                                                                (q9 i) y A then Crochet.baste (Chassis.red₂ q19 (q4 (ieval q8 i)) (Sheets.v z (q9 i))) (Chassis.red₂ q19 (q4 (ieval q8 i)) (Sheets.v z y)) (q84.red (q4 (ieval q8 i))
                                                                (tail z y)) (Chassis.track q19 A) (q106 (q4 (ieval q8 i)) (q9 i) y A h) (q113 (q4 (ieval q8 i)) (q9 i) y A h) else 0) q133 :) :); (@plot_fun q2 (fun i => NSA.Obj.El q10)
                                                                (fun i x => (y : NSA.Obj.El q10) → NSA.Obj.El q21 → Hom (Sheets.V₂ z x (q4 i)) (Sheets.V₂ z y (q4 i))) q6 q137 (fun i => instLawElInternalSpaceDyn q10) (fun i x =>
                                                                instLawForallHom) (fun i x y A => if h : Settings.Has q24 (q4 i) ∧ Ready z x y A then Crochet.baste (Chassis.red₂ q19 (q4 i) (Sheets.v z x)) (Chassis.red₂ q19 (q4 i)
                                                                (Sheets.v z y)) (q84.red (q4 i) (tail z y)) (Chassis.track q19 A) (q106 (q4 i) x y A h) (q113 (q4 i) x y A h) else 0) q136 :) :);
                                                                (@plot_fun q1 (fun i => HPrime) (fun i x => (x_1 y : NSA.Obj.El q10) → NSA.Obj.El q21 → Hom (Sheets.V₂ z x_1 x) (Sheets.V₂ z y x)) q6 (Space.hom q6 q137) (fun i =>
                                                                   instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p x y A => if h : Settings.Has q24 p ∧ Ready z x y A then Crochet.baste (Chassis.red₂ q19 p
                                                                   (Sheets.v z x)) (Chassis.red₂ q19 p (Sheets.v z y)) (q84.red p (tail z y)) (Chassis.track q19 A) (q106 p x y A h) (q113 p x y A h) else 0) q139 :))
theorem legal_vy : Legal (vy z) := by unfold vy; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                        (Hom.legal_crop J_3) (Plot.app (Plot.app (Sheets.legal_V₂ z J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                                        (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (Plot.app
                                        (Sheets.legal_V₂ z J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                        (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (legal_auto (B z.toParams / 2) J_3)) (legal_auto (B z.toParams) J_3)) (Plot.app (Plot.app (Plot.app (Plot.app
  (legal_vy₂ z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)

lemma vy₂_map {p} (hp : z.Has p) (h : z.Pass x y A) :
    vy₂ z p x y A =
      (z.Q.red p (z.v x)).map _ _ (z.Q.red_carries _ _ _ _ (track_pass z h)) := by
  rw [vy₂,dif_pos (And.intro hp (ready z h))]
  exact Crochet.baste_eq ..

/-- Weld yields radix isomorphism (surjectivity plus dimension). -/
lemma radix {m : ℕˢ}
    (hx : z.Width x) (hy : z.Width y) (hw : z.Width w)
    (p : 0 < m) (d : x + y =ₐ[z.sharp.v] w) (e : z.logSize m =ₐ[z.sharp.v] x) :
    ((vx z x w 1).copair (vx z y w (z.natMat m))).Bijective := by
  rw [vx_map z (show z.Pass x w 1 from ⟨hx,hw,z.ok_one,by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := z.toSettings
                                                           let q3 := Scale.v q2.sharp
                                                           let q4 := x + ht z.toParams 1
                                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                           let q7 := q4 - w
                                                           let q8 := max q7 0
                                                           let q9 := Tropic.Op.sub q6 q8 q7
                                                           let q10 := Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)
                                                           let q11 := x + y - w
                                                           let q12 := Tropic.Step.one q6
                                                           let q13 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => x) (Tropic.fork q6 1 (fun h => ht z.toParams 1) fun h => q4))
                                                                                              (Tropic.fork q6 3 (fun h => q7) (Tropic.fork q6 4 (fun h => w) fun h => q9))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q8) (Tropic.fork q6 7
                                                             (fun h => q10) fun h => Tropic.Step.zero q6)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => y) fun h => x + y) (Tropic.fork q6 11 (fun h => q11) fun h => q12))) }
                                                           have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 4 w 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q4 25 rfl rfl)
                                                             (Tropic.Op.subRow q6 q4 w)
                                                           have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 5 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl)
                                                             (Tropic.Op.subRow q6 q8 q7)
                                                           have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                                           have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 0 x 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 1 _ 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q4 25 rfl rfl) rfl
                                                           have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 11 q11 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 4 w 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 10 (x + y) 25 rfl rfl)
                                                             (Tropic.Op.subRow q6 (x + y) w)
                                                           have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 x _ (Tropic.spot_intro q6 q13 0 x 25 rfl rfl) y _
                                                             (@Tropic.spot_intro q6 q13 9 y 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 10 _ 25 rfl rfl) rfl)) _ q18
                                                           have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q10 _ (@Tropic.spot_intro q6 q13 7 q10 25 rfl rfl) _ _
                                                             (@Tropic.spot_intro q6 q13 8 _ 25 rfl rfl) q8 _ (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) (@Tropic.Op.subRow q6 q8 _))) _ q19
                                                           have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q16) _ q20
                                                           have q22 := Tropic.spot_intro q6 q13 8 (Tropic.Step.zero q6) 25 rfl rfl
                                                           have q23 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                                           have q24 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q22 (Tropic.Step.of_zero _ _ false q23)
                                                           have q25 := Tropic.spot_intro q6 q13 1 (ht z.toParams 1) 25 rfl rfl
                                                           have q26 := Tropic.Step.of_zero q6 (ht z.toParams 1) true (ht_one z.toParams)
                                                           have q27 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q25 q26)
                                                           have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q21) _ q27
                                                           have q30 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q10 _ (@Tropic.spot_intro q6 q13 7 q10 25 rfl rfl) _ _ q22 q8 _
                                                             (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) (@Tropic.Op.subRow q6 q8 _)))
                                                           have q36 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                           have q37 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                           have q43 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q6 q13 9 y 25 rfl rfl) (And.left hy)
                                                           let q48 := Tropic.Step.two q6
                                                           have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q13 _ (@Tropic.Lin.rzNeg q6 q13 _ q17) _ q14) _ (@Tropic.Lin.rzPlus q6 q13 _ (@Tropic.Lin.rzNeg q6 q13 _ q15) _
                                                             (@Tropic.Lin.rzPlus q6 q13 _ (@Tropic.Lin.radd q6 q13 x _ (Tropic.spot_intro q6 q13 0 x 25 rfl rfl) y _ (Tropic.spot_intro q6 q13 9 y 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 10
                                                             (x + y) 25 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q6 q13 _ q18)))
                                                           have q50 := Tropic.Lin.ofGood _ _ false q8 false _ _ q25 (ht_one z.toParams)
                                                           have q51 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q49) (Tropic.Pack.spot (Nat.pow 25 1)) q50
                                                           have q60 := Tropic.Lin.ofGood _ _ true y false _ _ (Tropic.spot_intro q6 q13 7 q10 25 rfl rfl) (Tropic.Op.maxY q6 q7 (Tropic.Step.zero q6))
                                                           have q64 := Tropic.Lin.ofGood _ _ _ y _ _ _ q22 (Tropic.Step.of_zero _ _ false q23)
                                                           have q65 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) (@Tropic.Lin.ofGood q6 q13 _ y _ _ _ q25 q26)
                                                           have q66 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ y _ q21) _ q65
                                                           have q97 := fun (q1 : ¬AlmostLE q3 q4 w) => have q35 := (fun (q34 : ¬Tropic.Cmp q6 q3 q12 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
                                                             (Classical.byContradiction q35) q37 :); have q40 := (fun (q29 : ¬Tropic.Good q6 false false q9) => have q31 := (Tropic.Op.maxComp q6 q7 (Tropic.Step.zero q6) q29 :);
                                                             have q32 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q13 7 q10 25 rfl rfl) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8))
                                                             (Tropic.Lin.ofGood _ _ false q8 false _ _ q22 rfl) (Tropic.Pack.spot (Nat.pow 25 7)) q32 :); (Tropic.Lin.finish q6 q13 false q8 false (Tropic.Pack.spot (Nat.pow 25 6))
                                                             (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot
                                                             (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 7))))
                                                             (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) q38 :) :); have q41 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q40) :);
                                                             have q42 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q13 5 q9 25 rfl rfl) q41 :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _
                                                             (Tropic.spot_intro q6 q13 12 q12 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) (Classical.byContradiction q35) q37 (Tropic.Mag.rootMark q6 q3) :); have q54 := (fun
                                                             (q52 : Tropic.Cmp q6 q48 q8 q9) => Tropic.Step.cmp_link _ _ _ _ q52 q38 (Classical.byContradiction q40) :); have q55 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                             (Tropic.spot_intro q6 q13 5 q9 25 rfl rfl) q54 :); have q59 := (Tropic.Lin.ofGood _ _ _ y _ _ _ (Tropic.spot_intro q6 q13 5 q9 25 rfl rfl) q41 :); have q84 := (fun
                                                             (q45 : ¬Tropic.Good q6 false false q11) => have q75 := (fun (q56 : Tropic.Cmp q6 q48 q8 y) => have q57 := (Tropic.Mag.weak _ _ _ _ _ _
                                                             (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 9 y 25 rfl rfl) q56 q38 (Tropic.Mag.twoMark q6 q3) :); have q69 := (fun
                                                             (q67 : Tropic.Good q6 true true y) => Tropic.Step.cmp_link _ _ _ _ q56 q38 (Tropic.Step.sign_zero q6 y (And.left hy) q67) :); have q71 := (fun (q58 : ¬Tropic.Cmp q6 q48 y q11) =>
                                                             have q61 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 11 q11 25 rfl rfl) q58 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 7)) q60
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q59 _ q62 :);
                                                             (Tropic.Lin.finish q6 q13 true y true (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q6 q13 9 y 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))
                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))
                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 25 10))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))
                                                             (Tropic.Lin.plus _ _ _ _ _ q66 _ q63) 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) q69 :) :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 9 y 25 rfl rfl) _ _
                                                             (Tropic.spot_intro q6 q13 11 q11 25 rfl rfl) (Classical.byContradiction q71) (Tropic.Step.cmp_link _ _ _ _ q56 q38) (Tropic.Mag.twoMark q6 q3) :);
                                                             have q73 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q57 _ q72) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 11 q11 25 rfl rfl) _ _
                                                             (Tropic.spot_intro q6 q13 12 q12 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) d) q45 _ q73 (@Tropic.checked q6 q13 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :) :);
                                                             have q76 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q13 9 y 25 rfl rfl) q75 :); have q81 := (fun (q47 : ¬Tropic.Cmp q6 q48 q8 q11) =>
                                                             have q77 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q13 11 q11 25 rfl rfl) q47 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 25 9))) q76 (Tropic.Pack.spot (Nat.pow 25 11)) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 5)) q55 _ q78 :);
                                                             (Tropic.Lin.finish q6 q13 false q8 false (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))
                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 25 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 25 10)))))))) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 25 9))) (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q79) 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) q38 :) :);
                                                             have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 11 q11 25 rfl rfl) (Classical.byContradiction q81) q38
                                                             (Tropic.Mag.twoMark q6 q3) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 11 q11 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 12 q12 25 rfl rfl)
                                                             (@Iff.mp _ _ (@Iff.refl _) d) q45 _ (Tropic.Mag.plus _ _ _ _ q46 _ q82) (@Tropic.checked q6 q13 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :);
                                                             have q85 := (Tropic.Step.of_zero q6 q11 true (Classical.byContradiction q84) :); have q86 := (fun (q44 : Tropic.Promo q6 true q10 q11) =>
                                                             Tropic.Step.promo_sign _ _ _ _ q44 q85 :); have q87 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q13 11 q11 25 rfl rfl) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _
                                                             (Tropic.Pack.spot (Nat.pow 25 9)) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 25 5))) q42 _ q88 :); have q95 := (fun (q90 : Tropic.Good q6 true true q10) => have q91 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q6 q7
                                                             (Tropic.Step.zero q6)) q90 :); have q92 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q13 7 q10 25 rfl rfl) q91 :); have q93 := (Tropic.Lin.plus _ _ _ _
                                                             (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q22 rfl) (Tropic.Pack.spot (Nat.pow 25 7)) q92 :); (Tropic.Lin.finish q6 q13 false q8 false
                                                             (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                             (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot
                                                             (Nat.pow 25 7)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q93) 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) q38 :) :);
                                                             (Tropic.Lin.finish q6 q13 true q10 true (Tropic.Pack.spot (Nat.pow 25 7)) (@Tropic.spot_intro _ _ 7 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))
                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 25 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8)))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
                                                                (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11))
                                                                (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q89) 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) q95 :)
                                                           exact Classical.byContradiction q97)⟩),
    vx_map z (show z.Pass y w (z.natMat m) from ⟨hy,hw,z.ok_natMat m,by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 := z.toParams
                                                                         let q3 := q2.toSettings
                                                                         let q4 := Scale.v q3.sharp
                                                                         let q5 := y + ht q2 (natMat q2 m)
                                                                         have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                         let q9 := q5 - w
                                                                         let q10 := max q9 0
                                                                         let q11 := Tropic.Op.sub q8 q10 (Tropic.Step.zero q8)
                                                                         let q12 := Tropic.Step.one q8
                                                                         let q13 : (Tropic.Basis q8) := { base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => logSize q2 m - x) fun h => q12)
                                                                                                            (Tropic.fork q8 2 (fun h => q10) fun h => q11)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => y) fun h => ht q2 (natMat q2 m))
                                                                                                            (Tropic.fork q8 6 (fun h => q5) fun h => q9))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => w) fun h =>
                                                                           Tropic.Op.sub q8 q10 q9) (Tropic.fork q8 10 (fun h => Tropic.Step.zero q8) fun h => x)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => x + y) fun h => x + y - w)
                                                                           (Tropic.fork q8 14 (fun h => hlog (hnatCast m) / hnatCast q3.n) fun h => Tropic.Op.sub q8 (ht q2 (natMat q2 m)) (hlog (hnatCast m) / hnatCast q3.n)))) }
                                                                         have q14 := Tropic.spot_intro q8 q13 5 (ht q2 (natMat q2 m)) 31 rfl rfl
                                                                         have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q13 4 y 31 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q8 q13 6 q5 31 rfl rfl) (@Eq.refl (NSA.Obj.El
                                                                           (fixed ℝ)) q5)
                                                                         have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q13 7 q9 31 rfl rfl) _ _ (Tropic.spot_intro q8 q13 8 w 31 rfl rfl) _ _
                                                                           (Tropic.spot_intro q8 q13 6 q5 31 rfl rfl) (Tropic.Op.subRow q8 q5 w)
                                                                         have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                                         have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 9 _ 31 rfl rfl) q9 _ (Tropic.spot_intro q8 q13 7 q9 31 rfl rfl) q10 _
                                                                           (@Tropic.spot_intro q8 q13 2 q10 31 rfl rfl) (@Tropic.Op.subRow q8 q10 q9)) _ (@Tropic.Lin.rzNeg q8 q13 _ (@Tropic.Lin.radd q8 q13 q11 _
                                                                           (@Tropic.spot_intro q8 q13 3 q11 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q13 10 _ 31 rfl rfl) q10 _ (@Tropic.spot_intro q8 q13 2 q10 31 rfl rfl)
                                                                           (@Tropic.Op.subRow q8 q10 _)))
                                                                         have q19 := Tropic.spot_intro q8 q13 13 (x + y - w) 31 rfl rfl
                                                                         have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q8 q13 8 w 31 rfl rfl) _ _ (Tropic.spot_intro q8 q13 12 (x + y) 31 rfl rfl) (Tropic.Op.subRow q8
                                                                           (x + y) w)
                                                                         have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q13 _ (@Tropic.Lin.radd q8 q13 x _ (@Tropic.spot_intro q8 q13 11 x 31 rfl rfl) y _
                                                                           (Tropic.spot_intro q8 q13 4 y 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q13 12 _ 31 rfl rfl) rfl)) _ q20
                                                                         have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzPlus q8 q13 _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 0 _ 31 rfl rfl) x _
                                                                           (@Tropic.spot_intro q8 q13 11 x 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q13 14 _ 31 rfl rfl) (@Tropic.Op.subRow q8 _ x)) _ (@Tropic.Lin.radd q8 q13 _ _
                                                                           (@Tropic.spot_intro q8 q13 15 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q13 14 _ 31 rfl rfl) _ _ q14 (@Tropic.Op.subRow q8 _ _)))
                                                                         have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18) _ q22
                                                                         have q24 := Tropic.spot_intro q8 q13 10 (Tropic.Step.zero q8) 31 rfl rfl
                                                                         have q25 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q8)
                                                                         have q26 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q24 (Tropic.Step.of_zero _ _ false q25)
                                                                         have q28 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q8 q13 _ (@Tropic.Lin.radd q8 q13 q11 _ (@Tropic.spot_intro q8 q13 3 q11 31 rfl rfl) _ _ q24 q10 _
                                                                           (Tropic.spot_intro q8 q13 2 q10 31 rfl rfl) (@Tropic.Op.subRow q8 q10 _)))
                                                                         have q29 := Tropic.Lin.ofGood _ _ false q10 false _ _ q24 rfl
                                                                         have q35 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.u) q3.bar q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                         have q36 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q3.bar q12 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q35)
                                                                         let q48 := Tropic.Step.two q8
                                                                         have q63 := Tropic.spot_intro q8 q13 15 (Tropic.Op.sub q8 (ht q2 (natMat q2 m)) (hlog (hnatCast m) / hnatCast q3.n)) 31 rfl rfl
                                                                         have q64 := @Iff.mp (ht q2 (natMat q2 m) ≤ logSize q2 m) (Tropic.Good q8 true true (Tropic.Op.sub q8 (ht q2 (natMat q2 m)) (hlog (hnatCast m) / hnatCast q3.n)))
                                                                           (@Tropic.Op.leSub q8 _ _) (ht_natMat q2 m)
                                                                         have q77 := Tropic.spot_intro q8 q13 0 (logSize q2 m - x) 31 rfl rfl
                                                                         have q78 := @Iff.mp _ (¬Tropic.Cmp q8 q4 q12 (logSize q2 m - x)) (@Iff.refl _) e
                                                                         have q79 := Tropic.checked q8 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 31 2))))))) 31 rfl rfl
                                                                         have q81 := fun (q1 : ¬AlmostLE q4 q5 w) => have q34 := (fun (q33 : ¬Tropic.Cmp q8 q4 q12 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :);
                                                                           have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q36 :); have q39 := (fun (q27 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q10 q9)) =>
                                                                           have q30 := (Tropic.Op.maxComp q8 q9 (Tropic.Step.zero q8) q27 :); have q31 := (Tropic.Lin.ofGood _ _ false q10 false _ _
                                                                           (Tropic.spot_intro q8 q13 3 q11 31 rfl rfl) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q29 (Tropic.Pack.spot
                                                                           (Nat.pow 31 3)) q31 :); (Tropic.Lin.finish q8 q13 false q10 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q8 q13 2 q10 31 rfl rfl) (Tropic.Pack.plus
                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q32) 0
                                                                           (@Tropic.checked q8 q13 _ 31 rfl rfl) q37 :) :); have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :);
                                                                           have q41 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q8 q13 9 _ 31 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                           (Nat.pow 31 10)) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _
                                                                           (Tropic.Lin.ofZero _ _ true q11 _ q23) _ q42 :); have q47 := (fun (q45 : Tropic.Good q8 false false q11) => Tropic.Lin.finish q8 q13 false q10 false
                                                                           (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q8 q13 2 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (@Tropic.Lin.plus q8 q13 _ q10 _ q28 _ (@Tropic.Lin.plus q8 q13 _ q10 _ q29 _
                                                                           (@Tropic.Lin.ofGood q8 q13 _ q10 _ q11 _ (Tropic.spot_intro q8 q13 3 q11 31 rfl rfl) q45))) 0 (@Tropic.checked q8 q13 _ 31 rfl rfl) q37 :);
                                                                           have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q13 1 q12 31 rfl rfl) _ _ (Tropic.spot_intro q8 q13 2 q10 31 rfl rfl)
                                                                           (Classical.byContradiction q34) q36 (Tropic.Mag.rootMark q8 q4) :); have q57 := (fun (q52 : ¬Tropic.Cmp q8 q48 q10 q11) =>
                                                                           have q53 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q13 3 q11 31 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Lin.ofGood _ _ false q10 true _ _ q24 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q53 :);
                                                                           have q55 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q13 _ q10 _ (@Tropic.Lin.radd q8 q13 q11 _ (Tropic.spot_intro q8 q13 3 q11 31 rfl rfl) _ _ q24 q10 _
                                                                           (Tropic.spot_intro q8 q13 2 q10 31 rfl rfl) (@Tropic.Op.subRow q8 q10 _))) _ q54 :); (Tropic.Lin.finish q8 q13 false q10 true (Tropic.Pack.spot (Nat.pow 31 2))
                                                                           (Tropic.spot_intro q8 q13 2 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot
                                                                           (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 31 3))))) q55 0 (@Tropic.checked q8 q13 _ 31 rfl rfl) q37 :) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                           (Tropic.spot_intro q8 q13 2 q10 31 rfl rfl) _ _ (Tropic.spot_intro q8 q13 3 q11 31 rfl rfl) (Classical.byContradiction q57) q37 (Tropic.Mag.twoMark q8 q4) :);
                                                                           have q61 := (fun (q44 : Tropic.Promo q8 true q11 (x + y - w)) => have q49 := (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q44) q47 :);
                                                                           have q51 := (Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q8 q13 3 q11 31 rfl rfl) _ _ q19 (Tropic.Step.promo_cmp _ _ _ _ q44) q47 (Tropic.Mag.twoMark q8 q4) :);
                                                                           have q59 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q51 _ q58) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _
                                                                           (Tropic.spot_intro q8 q13 1 q12 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) d) q49 _ q59 (@Tropic.checked q8 q13 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :);
                                                                           have q72 := (fun (q67 : Tropic.Good q8 true true q11) => have q68 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q8 q9 (Tropic.Step.zero q8)) q67 :);
                                                                           have q69 := (Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q8 q13 3 q11 31 rfl rfl) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                           (Nat.pow 31 10)) q29 (Tropic.Pack.spot (Nat.pow 31 3)) q69 :); (Tropic.Lin.finish q8 q13 false q10 false (Tropic.Pack.spot (Nat.pow 31 2))
                                                                           (Tropic.spot_intro q8 q13 2 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
                                                                           (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot
                                                                           (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q70) 0 (@Tropic.checked q8 q13 _ 31 rfl rfl) q37 :) :); have q74 := (fun (q6 : ¬Tropic.Promo q8 true q11
                                                                           (logSize q2 m - x)) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q13 0 _ 31 rfl rfl) q6 :); have q65 := (Tropic.Lin.plus _ _ _ _
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q63 q64) :);
                                                                           have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q61) _ q65 :);
                                                                           (Tropic.Lin.finish q8 q13 true q11 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q8 _ 3 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5)))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot
                                                                           (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9))
                                                                           (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 31 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 31 5))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))))
                                                                           (Tropic.Lin.plus _ _ _ _ _ q43 _ q66) 0 (@Tropic.checked q8 q13 _ 31 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _
                                                                           (Classical.byContradiction q74) :); have q76 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q8 q13 q4 _ (@Tropic.Mag.weak q8 q13 q4 q48 q11 _
                                                                           (Tropic.spot_intro q8 q13 3 q11 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q13 0 _ 31 rfl rfl) q75 q47 (Tropic.Mag.twoMark q8 q4)) _ q58) :);
                                                                           have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ q77 _ _ (Tropic.spot_intro q8 q13 1 q12 31 rfl rfl) q78 (Tropic.Step.cmp_link _ q48 _ _ q75 q47) _ q76 q79 :);
                                                                           (Tropic.Mag.finish _ _ q80 :)
                                                                         exact Classical.byContradiction q81)⟩)]
  apply Hom.Surjective.bijective
  · rw [Hom.surjective_iff]
    intro c
    have h : (z.v w).val c ∈ₕ z.v x ⊔ (z.v y).image (z.track (z.natMat m)) := by
      rw [weld z (by (set_option backward.isDefEq.respectTransparency false in
                      let q2 := z.toSettings
                      let q3 := q2.bar
                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                      have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                      have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) (Tropic.Step.one q5) (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q6)
                      have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 3
                        (Tropic.Op.sub q5 x q3) 7 rfl rfl
                      have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 1 q3 7 rfl rfl
                      have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 2 x 7 rfl rfl
                      have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q5 x q3)
                      have q13 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q12)
                      have q19 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                      have q20 := @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) q19
                      have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                      have q25 := Tropic.Mag.rootMark q5 (Scale.v (Params.d z.toParams))
                      have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 0
                        (Tropic.Step.one q5) 7 rfl rfl
                      have q30 := fun (q1 : ¬(0 ≤ x ∧ x ≤ q3)) => have q16 := (fun (q14 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 x q3)) => q1 (@And.intro _ _ (@And.left _ _ hx) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 x q3)
                        (@Tropic.Step.sign_cover q5 _ q14))) :); have q17 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q9 (Classical.byContradiction q16) :); have q22 := (fun (q8 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q3 x) =>
                        have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q8) (Tropic.Pack.spot (Nat.pow 7 3)) q17 :); (Tropic.Lin.finish q5
                        ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1))
                        (@Tropic.spot_intro q5 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :);
                        have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q26 (And.right hx) q24 q25 :);
                        have q28 := (Tropic.Mag.plus _ _ _ _ q27 _ (@Tropic.Mag.weak q5 _ _ _ q3 _ q10 x _ q11 (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.twoMark q5 _)) :);
                        have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d _))) q7 _ q28
                        (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :)
                      exact Classical.byContradiction q30)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 := z.toSettings
                                                                 let q3 := q2.bar
                                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                 have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                                                 have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) (Tropic.Step.one q5) (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                 have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y) fun h =>
                                                                   Tropic.Op.sub q5 y q3) }) 3 (Tropic.Op.sub q5 y q3) 7 rfl rfl
                                                                 have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y) fun h =>
                                                                   Tropic.Op.sub q5 y q3) }) 1 q3 7 rfl rfl
                                                                 have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y) fun h =>
                                                                   Tropic.Op.sub q5 y q3) }) 2 y 7 rfl rfl
                                                                 have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q5 y q3)
                                                                 have q13 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                                 have q19 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                 have q20 := @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) q19
                                                                 have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                                 have q25 := Tropic.Mag.rootMark q5 (Scale.v (Params.d z.toParams))
                                                                 have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y) fun h =>
                                                                   Tropic.Op.sub q5 y q3) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                                                                 have q30 := fun (q1 : ¬(0 ≤ y ∧ y ≤ q3)) => have q16 := (fun (q14 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 y q3)) => q1 (@And.intro _ _ (@And.left _ _ hy) (@Iff.mpr _ _
                                                                   (@Tropic.Op.leSub q5 y q3) (@Tropic.Step.sign_cover q5 _ q14))) :); have q17 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q9 (Classical.byContradiction q16) :); have q22 := (fun
                                                                   (q8 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q3 y) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                   (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q8) (Tropic.Pack.spot (Nat.pow 7 3)) q17 :); (Tropic.Lin.finish q5
                                                                   ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y) fun h =>
                                                                   Tropic.Op.sub q5 y q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :);
                                                                   have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q26
                                                                   (And.right hy) q24 q25 :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _ (@Tropic.Mag.weak q5 _ _ _ q3 _ q10 y _ q11 (Classical.byContradiction q22)
                                                                   (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.twoMark q5 _)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                                                                   (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d _))) q7 _ q28 (@Tropic.checked q5 _ _ 7 rfl rfl) :);
                                                                   (Tropic.Mag.finish _ _ q29 :)
                                                                 exact Classical.byContradiction q30)) p e (by 
                                             (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := z.toSettings
                                              let q3 := q2.bar
                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                              have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                              have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) (Tropic.Step.one q5) (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q6)
                                              have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => w) fun h =>
                                                Tropic.Op.sub q5 w q3) }) 3 (Tropic.Op.sub q5 w q3) 7 rfl rfl
                                              have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => w) fun h =>
                                                Tropic.Op.sub q5 w q3) }) 1 q3 7 rfl rfl
                                              have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => w) fun h =>
                                                Tropic.Op.sub q5 w q3) }) 2 w 7 rfl rfl
                                              have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q5 w q3)
                                              have q13 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                              have q19 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                              have q20 := @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) q19
                                              have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                              have q25 := Tropic.Mag.rootMark q5 (Scale.v (Params.d z.toParams))
                                              have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => w) fun h =>
                                                Tropic.Op.sub q5 w q3) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                                              have q30 := fun (q1 : ¬(0 ≤ w ∧ w ≤ q3)) => have q16 := (fun (q14 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 w q3)) => q1 (@And.intro _ _ (@And.left _ _ hw) (@Iff.mpr _ _
                                                (@Tropic.Op.leSub q5 w q3) (@Tropic.Step.sign_cover q5 _ q14))) :); have q17 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q9 (Classical.byContradiction q16) :); have q22 := (fun (q8 : ¬Tropic.Cmp q5
                                                (Tropic.Step.two q5) q3 w) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q8) (Tropic.Pack.spot
                                                (Nat.pow 7 3)) q17 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => w) fun h =>
                                                Tropic.Op.sub q5 w q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _
                                                (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q26 (And.right hw) q24 q25 :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _
                                                (@Tropic.Mag.weak q5 _ _ _ q3 _ q10 w _ q11 (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.twoMark q5 _)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d _))) q7 _ q28 (@Tropic.checked q5 _ _ 7 rfl rfl) :);
                                                (Tropic.Mag.finish _ _ q29 :)
                                              exact Classical.byContradiction q30)) d]
      exact Zone.val_mem ..
    obtain ⟨a,ha,b,hb,k⟩ := Zone.mem_sup.mp h
    obtain ⟨b,bm,rfl⟩ := Zone.mem_image.mp hb
    refine ⟨.pair ((z.v x).obj.view a ha) ((z.v y).obj.view b bm),?_⟩
    rw [← (z.v w).val_inj]
    rw [Hom.copair_apply,Obj.El.fst_pair,Obj.El.snd_pair,Zone.val_add,Zone.val_map,Zone.val_map]
    simpa only [Zone.val_view,z.track_one,act_id]
  · change ((z.v x).obj ×ₕ (z.v y).obj).dim ≤ (z.v w).obj.dim
    simp only [Obj.dim_prod, Zone.dim_obj, dim_weld z (by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := z.toSettings
                                                           let q3 := q2.bar
                                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                           have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                                           have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) (Tropic.Step.one q5) (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                           have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h =>
                                                             Tropic.Op.sub q5 x q3) }) 3 (Tropic.Op.sub q5 x q3) 7 rfl rfl
                                                           have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h =>
                                                             Tropic.Op.sub q5 x q3) }) 1 q3 7 rfl rfl
                                                           have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h =>
                                                             Tropic.Op.sub q5 x q3) }) 2 x 7 rfl rfl
                                                           have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q5 x q3)
                                                           have q13 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                           have q19 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                           have q20 := @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) q19
                                                           have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                           have q25 := Tropic.Mag.rootMark q5 (Scale.v (Params.d z.toParams))
                                                           have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h =>
                                                             Tropic.Op.sub q5 x q3) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                                                           have q30 := fun (q1 : ¬(0 ≤ x ∧ x ≤ q3)) => have q16 := (fun (q14 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 x q3)) => q1 (@And.intro _ _ (@And.left _ _ hx) (@Iff.mpr _ _
                                                             (@Tropic.Op.leSub q5 x q3) (@Tropic.Step.sign_cover q5 _ q14))) :); have q17 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q9 (Classical.byContradiction q16) :); have q22 := (fun
                                                             (q8 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q3 x) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                             (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q8) (Tropic.Pack.spot (Nat.pow 7 3)) q17 :); (Tropic.Lin.finish q5
                                                             ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) true q3 true
                                                             (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                                                             (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot
                                                             (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22)
                                                             (Tropic.Step.cmp_z _ _ _ _ q23) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q26 (And.right hx) q24 q25 :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _
                                                             (@Tropic.Mag.weak q5 _ _ _ q3 _ q10 x _ q11 (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.twoMark q5 _)) :);
                                                             have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                             (@gaps_d _))) q7 _ q28 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :)
                                                           exact Classical.byContradiction q30)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                      let q2 := z.toSettings
                                                                                                      let q3 := q2.bar
                                                                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                      have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _
                                                                                                        (@Settings.on_G q2))
                                                                                                      have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) (Tropic.Step.one q5) (@And.right _ _ (@And.right _ _
                                                                                                        (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                                                      have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3)
                                                                                                                                           (Tropic.fork q5 2 (fun h => y) fun h => Tropic.Op.sub q5 y q3) }) 3 (Tropic.Op.sub q5 y q3) 7 rfl rfl
                                                                                                      have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3)
                                                                                                                                            (Tropic.fork q5 2 (fun h => y) fun h => Tropic.Op.sub q5 y q3) }) 1 q3 7 rfl rfl
                                                                                                      have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3)
                                                                                                                                            (Tropic.fork q5 2 (fun h => y) fun h => Tropic.Op.sub q5 y q3) }) 2 y 7 rfl rfl
                                                                                                      have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q5 y q3)
                                                                                                      have q13 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                                                                      have q19 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                                      have q20 := @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) q19
                                                                                                      have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                                                                      have q25 := Tropic.Mag.rootMark q5 (Scale.v (Params.d z.toParams))
                                                                                                      have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3)
                                                                                                                                            (Tropic.fork q5 2 (fun h => y) fun h => Tropic.Op.sub q5 y q3) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                                                                                                      have q30 := fun (q1 : ¬(0 ≤ y ∧ y ≤ q3)) => have q16 := (fun (q14 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 y q3)) => q1
                                                                                                        (@And.intro _ _ (@And.left _ _ hy) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 y q3) (@Tropic.Step.sign_cover q5 _ q14))) :);
                                                                                                        have q17 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q9 (Classical.byContradiction q16) :); have q22 := (fun (q8 : ¬Tropic.Cmp q5
                                                                                                        (Tropic.Step.two q5) q3 y) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q8) (Tropic.Pack.spot (Nat.pow 7 3)) q17 :); (Tropic.Lin.finish q5
                                                                                                        ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y)
                                                                                                        fun h => Tropic.Op.sub q5 y q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q3 7 rfl rfl)
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot
                                                                                                        (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :);
                                                                                                        have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :);
                                                                                                        have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q26 (And.right hy) q24 q25 :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _
                                                                                                        (@Tropic.Mag.weak q5 _ _ _ q3 _ q10 y _ q11 (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23)
                                                                                                        (@Tropic.Mag.twoMark q5 _)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                                                                                                        (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d _))) q7 _ q28
                                                                                                        (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :)
                                                                                                      exact Classical.byContradiction q30)) (by 
                                                                              (set_option backward.isDefEq.respectTransparency false in
                                                                               let q2 := z.toSettings
                                                                               let q3 := q2.bar
                                                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                               let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                               have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                                                               have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) (Tropic.Step.one q5) (@And.right _ _ (@And.right _ _ (@Settings.on_G q2)))
                                                                                 (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                               have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => w)
                                                                                 fun h => Tropic.Op.sub q5 w q3) }) 3 (Tropic.Op.sub q5 w q3) 7 rfl rfl
                                                                               have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h =>
                                                                                 w) fun h => Tropic.Op.sub q5 w q3) }) 1 q3 7 rfl rfl
                                                                               have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h =>
                                                                                 w) fun h => Tropic.Op.sub q5 w q3) }) 2 w 7 rfl rfl
                                                                               have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q5 w q3)
                                                                               have q13 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                                               have q19 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                               have q20 := @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) q19
                                                                               have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                                               have q25 := Tropic.Mag.rootMark q5 (Scale.v (Params.d z.toParams))
                                                                               have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h =>
                                                                                 w) fun h => Tropic.Op.sub q5 w q3) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                                                                               have q30 := fun (q1 : ¬(0 ≤ w ∧ w ≤ q3)) => have q16 := (fun (q14 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 w q3)) => q1 (@And.intro _ _ (@And.left _ _ hw)
                                                                                 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 w q3) (@Tropic.Step.sign_cover q5 _ q14))) :); have q17 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q9
                                                                                 (Classical.byContradiction q16) :); have q22 := (fun (q8 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q3 w) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q8) (Tropic.Pack.spot (Nat.pow 7 3)) q17 :); (Tropic.Lin.finish q5
                                                                                 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => w) fun h =>
                                                                                 Tropic.Op.sub q5 w q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))
                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0
                                                                                 (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :);
                                                                                 have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q26 (And.right hw) q24 q25 :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _
                                                                                 (@Tropic.Mag.weak q5 _ _ _ q3 _ q10 w _ q11 (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.twoMark q5 _)) :);
                                                                                 have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                                 (@And.right _ _ (@gaps_d _))) q7 _ q28 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :)
                                                                               exact Classical.byContradiction q30)) d,le_refl]
