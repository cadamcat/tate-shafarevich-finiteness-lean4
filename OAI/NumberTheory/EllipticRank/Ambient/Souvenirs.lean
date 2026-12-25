-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Ambient.Showpiece
public import OAI.NumberTheory.EllipticRank.Arrow.Hall

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA HX Growth ScaleSeq
open scoped OAI.NumberTheory.EllipticRank.FQ
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

/-- Shared mask selectors. -/
structure Souvenirs (z : Playhouse) where
  cube : (fixed ℝ) ⟶ᵢ (z.showing .high).U
  cart : Quotes ⟶ᵢ (z.raw .high).Cart ⟶ᵢ (z.showing .high).U
  out : (z.input .high).knobs.Arr (z.showing .high).pairWire
    (Knobs.prod (Knobs.pi fun _ : Quota => z.wire .high .solo) (z.wire .high .solo))
  card : (fixed Stamp) ⟶ᵢ (fixed ℝ) ⟶ᵢ (z.raw .high).branch ⟶ᵢ (z.showing .high).U

namespace Playhouse

variable (z : Playhouse) (v : View)

abbrev traceMask (k : (z.showing v).U) :=
  (z.showing v).inscription (z.fuel v).toMill ((z.showing v).mask k)

abbrev pins (k : (z.showing v).U) :
    (z.gauge v).C.Zone (Knobs.prod (z.rawWire v) (z.rawWire v)) :=
  (z.traceMask v k).image (((z.showing v).pick 0).prod ((z.showing v).pick 0))

abbrev pin (k : (z.showing v).U) : (z.gauge v).C.Zone (z.rawWire v) :=
  (z.pins v k).image (Knobs.fst ..)

abbrev ear (j : Chorus) :
    (z.input v).knobs.Arr (z.wire v .big) (z.rawWire v) :=
  @Knobs.eval (z.input v).knobs Chorus (fun _ => z.rawWire v) j

theorem legal_traceMask : Legal (z.traceMask v) := by unfold traceMask; exact fun I => plot_fun fun J r x a => Plot.app (Performance.legal_inscription (showing z v) (fuel z v).toMill J) (Transfer.Prog.plot_read
  ((ρ : (_ : PUnit.{1}) × Production) × ρ.2.U) (fun ρ => Gate.Script.Mark (Program.script ρ.1.2.toProgram)) (fun ρ => Gate.Script.Mark.mask (some ρ.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Production) (fun ρ => ρ.2.U) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (showing z v).1) J) ‹Plot x›))
set_option maxHeartbeats 4000000 in
theorem legal_pins : Legal (z.pins v) := by unfold pins; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J) (legal_auto (Performance.pairWire (showing z v)) J)) (legal_auto (Knobs.prod
                                              (rawWire z v) (rawWire z v)) J)) (Plot.app (legal_traceMask z v J) ‹Plot x›)) (legal_auto (Knobs.Arr.prod (Performance.pick (showing z v) 0) (Performance.pick (showing z v) 0)) J)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem legal_pin : Legal (z.pin v) := by unfold pin; (set_option backward.isDefEq.respectTransparency false in
                                                                let q5 := Performance.U (showing z v)
                                                                have q7 := primes_light z v
                                                                let q8 := (gauge z v).C
                                                                have q10 := @instAllLegalSubtype _ _ _ (instAllLegalEl (FQ.Input.shapes (input z v))) (fun a => FQ.Input.Active (input z v) a)
                                                                let q11 := rawWire z v
                                                                have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                exact fun (q1 : Probe) => have q16 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) =>
                                                                  have q9 := (@Zone.legal_image ((raw z v).G) (FQ.Input.sig (input z v)) q8 q2 :); have q12 := (@legal_auto ((FQ.Input.sig (input z v)).Wire) (internalSpace Dyn) _ q10
                                                                  (Knobs.prod q11 q11) q2 :); have q13 := (@legal_auto _ _ _ (@instAllLegalSubtype _ _ _ (@instAllLegalEl _) _) q11 q2 :); have q14 := (Plot.app (Plot.app
                                                                  (Plot.app q9 q12) q13) (Plot.app (legal_pins z v q2) q6) :); have q15 := (@legal_auto _ _ _ (@instAllLegalEl _) (@Knobs.fst ((FQ.Input.sig
                                                                  (input z v)).toKnobs) q11 q11) q2 :); (Plot.app q14 q15 :) :); (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => q8.Zone q11) (internalSpace Dyn) ((gauge z v).C.zoneSpace)
                                                                                                                                    (fun i => instLawElInternalSpaceDyn q5) (fun i x => q8.zoneLaw q11) (fun (i : NSA.Obj.El q1.obj) => fun
                                                                                                                                    (k : NSA.Obj.El q5) => @Zone.image ((raw z v).G) (FQ.Input.sig (input z v)) q8 (Knobs.prod q11 q11) q11
                                                                                                                                    (pins z v k) (@Knobs.fst ((FQ.Input.sig (input z v)).toKnobs) q11 q11)) q16 :))
theorem legal_ear : Legal (z.ear v) := by unfold ear; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (FQ.Input.legal_eval (input z v) J) (legal_auto Chorus J)) (plot_proof fun i => instSmallLevelChorus v))
                                            (plot_fun fun J_1 r x a => legal_auto (rawWire z v) J_1)) ‹Plot x›

end Playhouse

namespace Showpiece
variable {z : Playhouse} (b : Showpiece z)

/-- Realize a graph by one mask (solo); compatible projection from chorus. -/
structure Imprint (z : Playhouse) (v : View) (k : (z.showing v).U)
    (graph : ∀ r, (z.gauge v).C.Zone (Knobs.prod (z.wire v r) (z.wire v r))) : Prop where
  sharp : (z.showing v).Sharp k
  solo : graph .solo = z.pins v k
  ear (j) : (graph .big).image ((z.ear v j).prod (z.ear v j)) ≤ graph .solo

/-- Common mask selectors signing the sections, evaluation graphs,
branch actions, and (high solo) cart mask. -/
structure Signed (t : Souvenirs z) : Prop where
  sharp v {x} : (z.raw v).Width x → (z.showing v).Sharp (t.cube x)
  solo v {x} : (z.raw v).Width x →
    (b.plates v .solo).v x = z.pin v (t.cube x)
  chorus v {x} : (z.raw v).Width x →
    (b.plates v .big).v x = Zone.pi (fun _ : Chorus => (b.plates v .solo).v x)
  ev v {s x} : ((z.raw v).Live s ∨ (z.raw v).Extra s) → (z.raw v).Width x →
    Imprint z v (t.card s x 1) (fun r => ((b.plates v r).ev s x).graph.zone)
  br v {s A} : (z.raw v).Live s → (z.raw v).CheapB A →
    Imprint z v (t.card s s.mu A) (fun r => ((b.plates v r).br s A).graph.zone)
  mask {c f} : (z.raw .high).Client c → (z.raw .high).Filled c f →
    ((b.plates .high .solo).maskCols c.s c.x c.y f ⊥).zone =
      (z.traceMask .high (t.cart c f)).image t.out

end Showpiece
end OAI.NumberTheory.EllipticRank.Casting
