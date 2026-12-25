-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Still
public import OAI.NumberTheory.EllipticRank.Low.SplitFacet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square
open Obj Cable

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

abbrev double (x : ℝˢ) (p : HPrime) := a.b.bake p (a.high x)

abbrev doubleLow (x : ℝˢ) (p : HPrime) : Band a.b.H a.tinwire :=
  ⟨a.sheets.red₂ p (a.sheets.v x), ⊥, bot_le⟩

theorem ruby (x p) : (a.b.ruby p).Lit (a.double x p) (a.doubleLow x p) :=
  ⟨a.b.hit_red p (a.hit_v x), by
    have e := a.b.hit_red p a.hit_den
    have k : a.b.red p (⊥ : a.b.C.Zone a.tinwire) = ⊥ := a.sheets.Q.red_bot p
    rw [k] at e
    exact e⟩

abbrev Chart (p) (X : z.H.Obj) := a.b.Facet p a.tinwire X

abbrev glaze (x : ℝˢ) (p : HPrime) : a.Chart p (z.V₂ x p) :=
  Booth.Facet.blank (a.ruby x p)

abbrev gateD (x p) : Portal a.b.tune (z.V₂ x p) (a.sheets.V₂ x p) :=
  (a.glaze x p).gate

theorem film_lit (x p) :
    (a.ruby x p).gate.Matches (z.film x p) (a.sheets.film x p) :=
  a.b.gate_roll _ (Portal.top _) a.fix_B.half

theorem gateD_eq (x p) : a.gateD x p = (a.ruby x p).gate :=
  Booth.Facet.gate_blank _

theorem film (x p) :
    (a.gateD x p).Matches (z.film x p) (a.sheets.film x p) := by
  rw [gateD_eq]; exact a.film_lit x p

abbrev middle (x p) : a.Chart p (z.Vy x p) :=
  let i := (a.ruby x p).sub (a.film_lit x p)
  Booth.Facet.blank (i.quo (a.b.gate_roll i (Portal.top _) a.fix_B))

theorem slice (x p) :
    (a.film x p).obj.Maps (a.middle x p).gate (z.slice x p) (a.sheets.slice x p) := by
  have eq : (a.film x p).obj = (a.film_lit x p).obj := by
    congr 2
    exact Booth.Facet.gate_blank _
  let i := (a.ruby x p).sub (a.film_lit x p)
  rw [eq,← (a.ruby x p).gate_sub]
  have e := a.b.gate_roll i (Portal.top _) a.fix_B
  change i.gate.Maps (Booth.Facet.blank (i.quo e)).gate _ _
  rw [Booth.Facet.gate_blank,i.gate_quo]
  exact e.proj

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_glaze : Legal a.glaze := by
  unfold glaze double high Booth.bake doubleLow; (set_option backward.isDefEq.respectTransparency false in
                                                  let q10 := Booth.reel (b a)
                                                  let q11 := tinwire a
                                                  have q14 := Booth.high (b a)
                                                  let q15 := (b a).Q.toQBar
                                                  let q21 := z.toSheets
                                                  let q24 := Sheets.den q21
                                                  have q41 := @zoneAll q10.L (Reel.sig q10) (Booth.H (b a)) q11
                                                  have q50 := @high._proof_1 z
                                                  have q51 := Booth.bake._proof_1 (b a)
                                                  have q55 := fun (q52 : NSA.Obj.El (fixed ℝ)) (q53 : HPrime) => @bot_le ((Booth.H (b a)).Zone q11) Zone.instPartialOrder.toLE Zone.instOrderBot (Chassis.red₂ (sheets a).toChassis q53
                                                    (Sheets.v (sheets a) q52))
                                                  have q56 := @ruby z r a
                                                  have q63 := fun (q59 : NSA.Obj.El (fixed ℝ)) (q60 : HPrime) => have q61 := (@high._proof_1 z q59 :);
                                                    (@Booth.bake._proof_1 (b a) q60 (core q11) ({ n := Sheets.v q21 q59, d := q24, le := q61 }) :)
                                                  exact fun (q1 : Probe) => have q58 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℝ)) (q5 : Plot q4) => have q49 := (fun (q6 : Probe)
                                                    (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → HPrime) (q9 : Plot q8) => have q12 := (@legal_auto _ _ _ (@Cable.instAllLegal q10) q11 q6 :); have q13 := (Plot.app
                                                    (Plot.app (@Booth.Facet.legal_blank (b a) q6) q12) q9 :); have q16 := (@legal_auto _ _ _ (Knobs.allWire q10.K.toKnobs) (core q11) q6 :); have q17 := (Plot.app (@Band.legal_mk ((b a).G)
                                                    ((b a).K) q15.H q6) q16 :); have q18 := (@QBar.legal_red ((b a).G) ((b a).P) ((b a).labels) ((b a).D) ((b a).K) q15 q6 :); have q19 := (Plot.app (@Band.legal_n ((b a).G)
                                                    ((b a).K) q15.C q6) q16 :); have q20 := (@Band.legal_mk q10.G q10.K (Lamp.H (Booth.pale (b a))) q6 :); have q22 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q6) (plot_id q6) :);
                                                    have q23 := (Plot.app (@Sheets.legal_v false q21 q6) (Plot.app (Plot.asLegal q5 q6) q22) :); have q25 := (Plot.app (Plot.app (Plot.app q20 q16) q23) (@legal_auto _ _ _
                                                    (@zoneAll _ _ _ _) q24 q6) :); have q27 := (fun (q26 : NSA.Obj.El q6.obj) => @high._proof_1 z (q4 (ieval q7 q26)) :); have q28 := (@Plot.app _ _ _ _ _ _ _ _ q25 q27
                                                    (@plot_proof q6 _ q27) :); have q29 := (Plot.app (Plot.app (Plot.app q18 q9) q16) (Plot.app q19 q28) :); have q30 := (Plot.app (@Band.legal_d ((b a).G) ((b a).K) q15.C q6) q16 :);
                                                    have q31 := (Plot.app (Plot.app (Plot.app q18 q9) q16) (Plot.app q30 q28) :); have q35 := (fun (q32 : NSA.Obj.El q6.obj) => have q33 := (@high._proof_1 z (q4 (ieval q7 q32)) :);
                                                    (@Booth.bake._proof_1 (b a) (q8 q32) (core q11) ({ n := Sheets.v q21 (q4 (ieval q7 q32)), d := q24, le := q33 }) :) :); have q36 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                    (Plot.app q17 q29) q31) q35 (@plot_proof q6 _ q35) :); have q37 := (@Band.legal_mk q10.L (Reel.sig q10) (Booth.H (b a)) q6 :); have q38 := (Plot.app (Chassis.legal_red₂
                                                    ((sheets a).toChassis) q6) q9 :); have q39 := (Plot.app (@Sheets.legal_v true (sheets a) q6) (Plot.app (Plot.asLegal q5 q6) q22) :); have q40 := (Plot.app (Plot.app q37 q12) (Plot.app
                                                    (Plot.app q38 q12) q39) :); have q44 := (fun (q42 : NSA.Obj.El q6.obj) => @bot_le ((Booth.H (b a)).Zone q11) Zone.instPartialOrder.toLE Zone.instOrderBot (Chassis.red₂ (sheets a).toChassis
                                                    (q8 q42) (Sheets.v (sheets a) (q4 (ieval q7 q42)))) :); have q45 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q40 (@legal_auto _ _ _ q41 ⊥ q6)) q44 (@plot_proof q6 _ q44) :); have q47 := (fun
                                                    (q46 : NSA.Obj.El q6.obj) => @ruby z r a (q4 (ieval q7 q46)) (q8 q46) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q13 q36) q45) q47 (@plot_proof q6 _ q47) :) :); (@plot_fun q2
                                                    (fun i => HPrime) (fun (i : NSA.Obj.El q2.obj) (x : HPrime) => Booth.Facet (b a) x q11
                                                    (Band.obj { n := q15.red x { n := Sheets.v q21 (q4 i), d := q24, le := q50 (q4 i) : Band (Lamp.H (Booth.pale (b a)))
                                                                                   (core q11) }.n, d := q15.red x { n := Sheets.v q21 (q4 i), d := q24, le := q50 (q4 i) : Band (Lamp.H (Booth.pale (b a)))
                                                                                                                      (core q11) }.d, le := q51 x { n := Sheets.v q21 (q4 i), d := q24, le := q50 (q4 i) : Band (Lamp.H (Booth.pale (b a)))
                                                                                                                                                      (core q11) } : Band q15.H (core q11) })) (internalSpace Dyn) (Booth.Facet.space (b a))
                                                    (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => Booth.Facet.instLawSpace) (fun i p => Booth.Facet.blank (q56 (q4 i) p)) q49 :) :);
                                                    (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℝ)) (fun (i : NSA.Obj.El q1.obj) (x : NSA.Obj.El (fixed ℝ)) => (p : HPrime) → Booth.Facet (b a) p q11
                                                       (Band.obj { n := q15.red p { n := Sheets.v q21 x, d := q24, le := q50 x : Band (Lamp.H (Booth.pale (b a)))
                                                                                      (core q11) }.n, d := q15.red p { n := Sheets.v q21 x, d := q24, le := q50 x : Band (Lamp.H (Booth.pale (b a)))
                                                                                                                         (core q11) }.d, le := q51 p { n := Sheets.v q21 x, d := q24, le := q50 x : Band (Lamp.H (Booth.pale (b a))) (core q11) } : Band q15.H
                                                                     (core q11) })) (internalSpace Dyn) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Booth.Facet.space (@b z r a))) (fun i => instLawElInternalSpaceDyn (fixed ℝ)) (fun i x =>
                                                       instLawForallHom) (fun i x p => Booth.Facet.blank (q56 x p)) q58 :))

theorem legal_middle : Legal a.middle := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → NSA.Obj.El (fixed ℝ)), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → NSA.Obj.El (b a).P), Plot x_1 → Plot fun i => middle a (x i) (x_1 i) from fun I => plot_fun fun J r_1 x a_1 => plot_fun
    fun J_1 r_2 x_1 a => h J_1 (fun j => x (ieval r_2 j)) (Plot.reindex a_1 r_2) x_1 a
  refine fun P x hx p hp => (?_ : Plot fun i => middle a (x i) (p i))
  have h : Plot (fun i => z.Vy (x i) (p i)) := by exact Plot.app (Plot.app (Sheets.legal_Vy z.toSheets P) hx) hp
  have k : Plot (fun i => a.sheets.Vy (x i) (p i)) := by exact Plot.app (Plot.app (Sheets.legal_Vy (sheets a) P) hx) hp
  exact ⟨⟨h.2,k.2⟩, (show Plot (fun i => Iso.refl (z.Vy (x i) (p i))) from by exact Plot.app (Iso.legal_refl P) h)⟩

end Ask
