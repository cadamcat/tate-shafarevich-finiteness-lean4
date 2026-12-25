-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Boxcar
public import OAI.NumberTheory.EllipticRank.Arrow.Score

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096

namespace Advert
variable {z : Playhouse} (f : Advert z)

/-- Receipt in a view, using the prices on actual output masks. -/
structure Keeps (v : View) (k : z.Ticket) (e h : ℝˢ) : Prop where
  stamp : f.Print k
  rate : e ≤ₐ[v.level.v] (z.showing v).rate ((z.showing v).mask k)
  cost : (z.showing v).cost ((z.showing v).mask k) ≤ₐ[v.level.v] h

variable [PrismAPI] [z.OffBook]

def look (e h : ℝˢ) : z.Ticket := f.index e h z.opened

theorem Stock.keeps {f : Advert z} {e h} (s : f.Stock e h) (v : View) :
    f.Keeps v (f.look e h) e h := by
  let k := f.look e h
  have a : z.rate k ≤ (z.showing v).rate ((z.showing v).mask k) + z.fader⁻¹ := by
    (suffices q0 : ∀ (P : Production), ∀ (capture : Nonempty P.U), ∀ {x12 : Flyer P.toScenery}, ∀ {x13 : ℝ}, ∀ {x14 : ℝ}, @LE.le ℝ _ (@Gate.Theater.Item.e (Scenery.theater P.toScenery) (@Program.item P.toProgram (@Program.index P.toProgram
       (index._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, P⟩, capture⟩, x12⟩, x13⟩, x14⟩) x12 x13 x14))) (@HAdd.hAdd ℝ ℝ ℝ _ (@Inv.Palette.rate ((Production.frame P).toPalette) (@Gems.Catalog.Slot.key ((Production.frame P).g) ((Production.frame P).C)
       (@Gate.Script.Key.mark (Program.script P.toProgram) (@Gate.Script.Mark.mask (Program.script P.toProgram) (@some ((Program.script P.toProgram).U) (@Program.index P.toProgram (index._proof_1
       ⟨⟨⟨⟨⟨PUnit.unit, P⟩, capture⟩, x12⟩, x13⟩, x14⟩) x12 x13 x14)))))) ((Nat.cast (Scenery.N P.toScenery))⁻¹)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q4 := fixed Production
        have q19 := index._proof_2 f e h (@Playhouse.opened _ qi1 qi2)
        let q29 := Playhouse.showing z v
        let q30 := Performance.mask q29 k
        let q31 := Performance.rate q29 q30
        have q32 := @instAddHy._proof_1 ℝ Real.instAdd q31 ((Playhouse.fader z)⁻¹)
        have q38 := @instInvHy._proof_1 ℝ Real.instInv (Playhouse.fader z)
        have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q56 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q54 := (fun (q7 : Reidx q5.stage) (q8 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run (q7.run i))).U) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run i)))
          (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ q9 :); have q52 := (fun (q11 : Reidx q7.stage)
          (q12 : (i : ShelfModel.Sample) → Flyer (q2 (q5.run (q7.run (q11.run i)))).toScenery) (q13 : Rep q11.stage f q12) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run
          (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) :); have q21 := (fun (q20 : ShelfModel.Sample) => q8 (q11.run q20) :);
          have q22 := (@Transfer.Prog.models_assumeProof q11.stage ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (@Playhouse.opened _ qi1 qi2)
          (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run (q11.run i)))⟩) q21 q18 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.1.2.toScenery) (Playhouse.Adverts z) _ f _ q12 q22 q13 :); have q33 := (Transfer.Prog.models_push _
          (fun ρ => Production) q4 _ q29.p _ (fun i => q2 (q5.run (q7.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
          (Playhouse.fader._proof_1 z) _ q18 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Playhouse.fader z) _ (fun i => Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run i)))).toScenery))
          (@Transfer.Prog.models_empty q11.stage) q39 :); have q50 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q11.stage e q14) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ q14 q23 q15 :); have q48 := (fun
          (q16 : ShelfModel.Sample → ℝ) (q17 : Rep q11.stage h q16) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ h _ q16 q24 q17 :); have q26 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Production)
          (fun ρ => ρ.2.U) (Playhouse.Tickets z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) k (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run (q11.run i)))⟩) (fun i => Program.index (q2 (q5.run (q7.run
          (q11.run i)))).toProgram (q12 i) (q14 i) (q16 i)) q18 (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q25) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.rate._proof_1 z k) _ q26 :); have q28 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (Playhouse.rate z k) _ (fun i => ((q2 (q5.run (q7.run (q11.run i)))).item (Program.index (q2 (q5.run (q7.run (q11.run i)))).toProgram (q12 i) (q14 i) (q16 i))).e)
          (@Transfer.Prog.models_empty q11.stage) q27 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Performance.mask._proof_1 q29 k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ q33 (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q25)) :);
          have q35 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Script.Mark (Program.script ρ.2.toProgram)) (Performance.Mark q29) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Production) q4 Transfer.Prog.empty q29.p) q30 (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run (q11.run i)))⟩) (fun i => Gate.Script.Mark.mask (some (Program.index (q2 (q5.run (q7.run (q11.run i)))).toProgram (q12 i) (q14 i)
          (q16 i)))) q33 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Performance.rate._proof_1 q29 q30) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q31 _ (fun i => (Production.frame (q2 (q5.run
          (q7.run (q11.run i))))).rate (Gems.Catalog.Slot.key (Gate.Script.Key.mark (Gate.Script.Mark.mask (some (Program.index (q2 (q5.run (q7.run (q11.run i)))).toProgram (q12 i) (q14 i) (q16 i)))))))
          (@Transfer.Prog.models_empty q11.stage) q36 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((Playhouse.fader z)⁻¹) _ (fun i => (Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run i)))).toScenery))⁻¹) q37
          (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q40) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q31 + (Playhouse.fader z)⁻¹) _ (fun i => (Production.frame (q2 (q5.run (q7.run (q11.run i))))).rate
          (Gems.Catalog.Slot.key (Gate.Script.Key.mark (Gate.Script.Mark.mask (some (Program.index (q2 (q5.run (q7.run (q11.run i)))).toProgram (q12 i) (q14 i) (q16 i)))))) + (Nat.cast (Scenery.N (q2 (q5.run (q7.run
          (q11.run i)))).toScenery))⁻¹) q28 (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q41) :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q42 :); have q46 := (fun (q44 : ShelfModel.Sample) => @q0 _ (q8 (q11.run q44))
          (q12 q44) (q14 q44) (q16 q44) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q43 q46) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℝ) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q11.stage Type ℝ) q50 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ q10 q52 :) :); (Transfer.dischargeProof _ _ _ (id (@Playhouse.opened _ qi1 qi2)) _ (@Transfer.Prog.tr_readProp _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) q54 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q56 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q58 :)
        exact Transfer.doneClose _ _ q60); clear f e h s k; intro P capture f e h); exact P.cast.quality.mask_rate _
  have b : (z.showing v).cost ((z.showing v).mask k) ≤ z.fee k + z.fader⁻¹ := by
    (suffices q0 : ∀ (P : Production), ∀ (capture : Nonempty P.U), ∀ {x13 : Flyer P.toScenery}, ∀ {x14 : ℝ}, ∀ {x15 : ℝ}, @LE.le ℝ _ (@Inv.Palette.cost ((Production.frame P).toPalette) (@Gems.Catalog.Slot.key ((Production.frame P).g)
       ((Production.frame P).C) (@Gate.Script.Key.mark (Program.script P.toProgram) (@Gate.Script.Mark.mask (Program.script P.toProgram) (@some ((Program.script P.toProgram).U) (@Program.index P.toProgram (index._proof_1
       ⟨⟨⟨⟨⟨PUnit.unit, P⟩, capture⟩, x13⟩, x14⟩, x15⟩) x13 x14 x15)))))) (@HAdd.hAdd ℝ ℝ ℝ _ (@Gate.Theater.Item.h (Scenery.theater P.toScenery) (@Program.item P.toProgram (@Program.index P.toProgram (index._proof_1
       ⟨⟨⟨⟨⟨PUnit.unit, P⟩, capture⟩, x13⟩, x14⟩, x15⟩) x13 x14 x15))) ((Nat.cast (Scenery.N P.toScenery))⁻¹)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q4 := fixed Production
        let q18 := Playhouse.showing z v
        let q19 := Performance.mask q18 k
        have q21 := index._proof_2 f e h (@Playhouse.opened _ qi1 qi2)
        have q34 := @instAddHy._proof_1 ℝ Real.instAdd (Playhouse.fee z k) ((Playhouse.fader z)⁻¹)
        have q37 := @instInvHy._proof_1 ℝ Real.instInv (Playhouse.fader z)
        have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q55 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q53 := (fun (q7 : Reidx q5.stage) (q8 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run (q7.run i))).U) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run i)))
          (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ q9 :); have q51 := (fun (q11 : Reidx q7.stage)
          (q12 : (i : ShelfModel.Sample) → Flyer (q2 (q5.run (q7.run (q11.run i)))).toScenery) (q13 : Rep q11.stage f q12) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q18.p _ (fun i => q2 (q5.run (q7.run
          (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) :); have q23 := (fun (q22 : ShelfModel.Sample) => q8 (q11.run q22) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) :); have q25 := (@Transfer.Prog.models_assumeProof q11.stage
          ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (@Playhouse.opened _ qi1 qi2) (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run
          (q11.run i)))⟩) q23 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.1.2.toScenery) (Playhouse.Adverts z) _ f _ q12 q25 q13 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fader._proof_1 z) _ q24 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Playhouse.fader z) _ (fun i => Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run i)))).toScenery)) (@Transfer.Prog.models_empty q11.stage) q38 :); have q49 := (fun
          (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q11.stage e q14) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ q14 q26 q15 :); have q47 := (fun (q16 : ShelfModel.Sample → ℝ) (q17 : Rep q11.stage h q16) =>
          have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ h _ q16 q27 q17 :); have q29 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Production) (fun ρ => ρ.2.U) (Performance.U q18)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q18.p) k (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run (q11.run i)))⟩) (fun i => Program.index (q2 (q5.run (q7.run (q11.run i)))).toProgram (q12 i) (q14 i)
          (q16 i)) q20 (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q28) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Performance.mask._proof_1 q18 k) _ q29 :); have q31 := (@Transfer.Prog.models_push q11.stage
          ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Script.Mark (Program.script ρ.2.toProgram)) (Performance.Mark q18) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q18.p) q19 (fun i => ⟨PUnit.unit, q2
          (q5.run (q7.run (q11.run i)))⟩) (fun i => Gate.Script.Mark.mask (some (Program.index (q2 (q5.run (q7.run (q11.run i)))).toProgram (q12 i) (q14 i) (q16 i)))) q20 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
          (Performance.cost._proof_1 q18 q19) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Performance.cost q18 q19) _ (fun i => (Production.frame (q2 (q5.run (q7.run (q11.run i))))).cost
          (Gems.Catalog.Slot.key (Gate.Script.Key.mark (Gate.Script.Mark.mask (some (Program.index (q2 (q5.run (q7.run (q11.run i)))).toProgram (q12 i) (q14 i) (q16 i))))))) (@Transfer.Prog.models_empty q11.stage) q32 :);
          have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fee._proof_1 z k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ q24 (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q28)) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (Playhouse.fee z k) _ (fun i => ((q2 (q5.run (q7.run (q11.run i)))).item (Program.index (q2 (q5.run (q7.run (q11.run i)))).toProgram (q12 i) (q14 i) (q16 i))).h) (@Transfer.Prog.models_empty q11.stage) q35 :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((Playhouse.fader z)⁻¹) _ (fun i => (Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run i)))).toScenery))⁻¹) q36 (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q39) :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Playhouse.fee z k + (Playhouse.fader z)⁻¹) _ (fun i => ((q2 (q5.run (q7.run (q11.run i)))).item (Program.index (q2 (q5.run (q7.run (q11.run i)))).toProgram (q12 i)
          (q14 i) (q16 i))).h + (Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run i)))).toScenery))⁻¹) q33 (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q40) :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q41 :);
          have q45 := (fun (q43 : ShelfModel.Sample) => @q0 _ (q8 (q11.run q43)) (q12 q43) (q14 q43) (q16 q43) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q42 q45) :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q11.stage Type ℝ) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℝ) q49 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ q10 q51 :) :); (Transfer.dischargeProof _ _ _ (id
          (@Playhouse.opened _ qi1 qi2)) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) q53 :) :);
          (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q57 :)
        exact Transfer.doneClose _ _ q59); clear f e h s k a; intro P capture f e h); exact P.cast.quality.mask_cost _
  obtain ⟨_,p,l,r⟩ := s
  change e ≤ₐ[Ceiling.v] z.rate k at l
  change z.fee k ≤ₐ[Ceiling.v] h at r
  change f.Keeps v k _ _
  refine ⟨p, ?_, ?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := Performance.rate (Playhouse.showing z v) (Performance.mask (Playhouse.showing z v) k)
     have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Ej 50
     let q7 := Tropic.Step.one q5
     have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 17) q6 q7) (@Iff.refl _) q3
     let q9 := Scale.v (EjS 50)
     have q10 := Tropic.Step.cmp_link q5 q9 q6 q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
     let q11 := Ej 75
     let q12 := Q 510000000
     let q13 := Tropic.Op.sub q5 (Ej 0) q11
     let q14 := Tropic.Step.cost q5 (Scale.v (View.level v))
     let q15 := e - q2
     let q16 := max q15 0
     let q17 := Tropic.Step.zero q5
     let q18 := Tropic.Op.sub q5 q16 q17
     let q19 := Tropic.Step.cost q5 q9
     have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q21 := Scale.v Ceiling
     let q22 := Tropic.Op.sub q5 2 q21
     let q23 : (Tropic.Basis q5) := { base := 29, env := Tropic.fork q5 18 (Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q11) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q6) fun h => q6))
                                        (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q12) fun h => q13) (Tropic.fork q5 6 (fun h => Ej 0) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Ej 0) q12) fun h => Tropic.Op.sub q5
                                        (Playhouse.fader z) q11)))) (Tropic.fork q5 13 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Playhouse.fader z) fun h => q14) (Tropic.fork q5 11 (fun h => q16) (Tropic.fork q5 12 (fun h =>
                                        (Playhouse.fader z)⁻¹) fun h => q18))) (Tropic.fork q5 15 (Tropic.fork q5 14 (fun h => q15) fun h => q2) (Tropic.fork q5 16 (fun h => e) (Tropic.fork q5 17 (fun h => Tropic.Op.sub q5 q16 q15) fun h =>
                                        q17))))) (Tropic.fork q5 27 (Tropic.fork q5 22 (Tropic.fork q5 20 (Tropic.fork q5 19 (fun h => e - Playhouse.rate z k) fun h => Playhouse.rate z k) (Tropic.fork q5 21 (fun h => Tropic.Op.sub q5 (max
       (e - Playhouse.rate z k) 0) (e - Playhouse.rate z k)) fun h => max (e - Playhouse.rate z k) 0)) (Tropic.fork q5 24 (Tropic.fork q5 23 (fun h => q2 + (Playhouse.fader z)⁻¹) fun h => Tropic.Op.sub q5 (Playhouse.rate z k)
       (q2 + (Playhouse.fader z)⁻¹)) (Tropic.fork q5 25 (fun h => q19) (Tropic.fork q5 26 (fun h => Scale.v (View.level v)) fun h => 2)))) (Tropic.fork q5 32 (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => Tropic.Op.sub q5 2 (Scale.v
       (View.level v))) fun h => q9) (Tropic.fork q5 30 (fun h => Tropic.Op.sub q5 2 q9) (Tropic.fork q5 31 (fun h => q22) fun h => q21))) (Tropic.fork q5 34 (Tropic.fork q5 33 (fun h => Tropic.Op.sub q5 q21 q9) fun h =>
       Tropic.Step.cost q5 q21) (Tropic.fork q5 35 (fun h => Tropic.Step.cost q5 (Ej 17)) (Tropic.fork q5 36 (fun h => Ej 17) fun h => Tropic.Op.sub q5 (Ej 0) (Ej 17)))))) }
     have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl)
     have q25 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q23 2 _ 29 rfl rfl) (Tropic.Mag.rootMark q5 q6)
     have q26 := Tropic.Mag.ofUnit q5 q23 q6 (Tropic.Pack.spot (Nat.pow 29 0)) q24
     let q28 := Tropic.Step.two q5
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 q13 _ (@Tropic.spot_intro q5 q23 5 q13 29 rfl rfl) q11 _ (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) _ _
       (@Tropic.spot_intro q5 q23 6 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ q11))) _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 7 _ 29 rfl rfl) q12 _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) _ _
       (@Tropic.spot_intro q5 q23 6 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ q12))
     have q33 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q24)
     have q34 := Tropic.spot_intro q5 q23 26 (Scale.v (View.level v)) 29 rfl rfl
     have q38 := fun (q36 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q36)
     have q42 := Tropic.spot_intro q5 q23 9 (Playhouse.fader z) 29 rfl rfl
     have q43 := Tropic.spot_intro q5 q23 12 ((Playhouse.fader z)⁻¹) 29 rfl rfl
     have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 17 _ 29 rfl rfl) q15 _ (@Tropic.spot_intro q5 q23 14 q15 29 rfl rfl) q16 _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl)
       (@Tropic.Op.subRow q5 q16 q15)) _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 q18 _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) q17 _ (@Tropic.spot_intro q5 q23 18 q17 29 rfl rfl) q16 _
       (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (@Tropic.Op.subRow q5 q16 q17)))
     have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 q15 _ (@Tropic.spot_intro q5 q23 14 q15 29 rfl rfl) q2 _ (@Tropic.spot_intro q5 q23 15 q2 29 rfl rfl) e _
       (@Tropic.spot_intro q5 q23 16 e 29 rfl rfl) (@Tropic.Op.subRow q5 e q2))) _ q46
     have q48 := Tropic.spot_intro q5 q23 19 (e - Playhouse.rate z k) 29 rfl rfl
     have q49 := Tropic.spot_intro q5 q23 20 (Playhouse.rate z k) 29 rfl rfl
     have q50 := Tropic.Lin.radd _ _ _ _ q48 _ _ q49 _ _ (Tropic.spot_intro q5 q23 16 e 29 rfl rfl) (Tropic.Op.subRow q5 e (Playhouse.rate z k))
     have q51 := Tropic.Lin.rzPlus _ _ _ q50 _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 21 _ 29 rfl rfl) _ _ q48 _ _ (@Tropic.spot_intro q5 q23 22 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q52 := Tropic.Lin.rzPlus _ _ _ q51 _ (@Tropic.Lin.rzPlus q5 q23 _ (@Tropic.Lin.radd q5 q23 q2 _ (@Tropic.spot_intro q5 q23 15 q2 29 rfl rfl) _ _ q43 _ _ (@Tropic.spot_intro q5 q23 23 _ 29 rfl rfl) rfl) _
       (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 24 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 23 _ 29 rfl rfl) _ _ q49 (@Tropic.Op.subRow q5 _ _)))
     have q53 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q47 _ q52)
     have q54 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q17)
     have q55 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q5 q23 18 q17 29 rfl rfl) q54
     have q57 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 q18 _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) q17 _ (Tropic.spot_intro q5 q23 18 q17 29 rfl rfl) q16 _
       (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (@Tropic.Op.subRow q5 q16 q17)))
     have q58 := Tropic.Lin.ofGood _ _ false q16 false _ _ (Tropic.spot_intro q5 q23 18 q17 29 rfl rfl) rfl
     have q67 := Tropic.spot_intro q5 q23 22 (max (e - Playhouse.rate z k) 0) 29 rfl rfl
     have q74 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q24)
     have q83 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 q23 _ (@Tropic.Lin.rscale q5 q23 _ _ (@Tropic.spot_intro q5 q23 27 _ 29 rfl rfl) q7 _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
       (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 28 _ 29 rfl rfl) _ _ q34 _ _ (@Tropic.spot_intro q5 q23 27 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q84 := Tropic.spot_intro q5 q23 28 (Tropic.Op.sub q5 2 (Scale.v (View.level v))) 29 rfl rfl
     have q85 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v (View.level v)))) (Tropic.Op.leSub q5 2 (Scale.v (View.level v))) (Scale.two_le (View.level v))
     have q88 := fun (q82 : ¬Tropic.Promo q5 true q7 (Scale.v (View.level v))) => have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 26))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q34 q82) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 28))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q84 q85) :); (Tropic.Lin.finish q5 q23 true q7 true (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 29 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 28)) (Tropic.Pack.spot (Nat.pow 29 26))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 29 27))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 26))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 29 28))))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q86) 1 (@Tropic.checked q5 q23 _ 29 rfl rfl) (Tropic.Step.pos_one q5) :)
     have q89 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88)
     have q90 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q23 34 _ 29 rfl rfl) (Tropic.Mag.rootMark q5 q21)
     have q92 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q23 27 2 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
     have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 33 _ 29 rfl rfl) q9 _ (@Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) q21 _
       (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) (@Tropic.Op.subRow q5 q21 q9))) _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 30 _ 29 rfl rfl) q9 _ (@Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 27 2 29 rfl rfl) (@Tropic.Op.subRow q5 _ q9))
     have q94 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q92 _ q93)
     have q97 := Tropic.spot_intro q5 q23 33 (Tropic.Op.sub q5 q21 q9) 29 rfl rfl
     have q98 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q21 q9) rfl)
     have q99 := Tropic.spot_intro q5 q23 30 (Tropic.Op.sub q5 2 q9) 29 rfl rfl
     have q100 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q9)) (Tropic.Op.leSub q5 2 q9) (Scale.two_le (EjS 50))
     have q101 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 33)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q97 q98) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 30))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q99 q100)
     have q103 := fun (q91 : ¬Tropic.Promo q5 true q7 q21) => have q95 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) q91 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ q94 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 32))) q95 :); (Tropic.Lin.finish q5 q23 true q7 true (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                    (Tropic.Pack.spot (Nat.pow 29 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 29 33)) (Tropic.Pack.spot (Nat.pow 29 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 30)) (Tropic.Pack.spot
                                    (Nat.pow 29 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 27)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 32)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 33)) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 29 30))))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q101) 1 (@Tropic.checked q5 q23 _ 29 rfl rfl) (Tropic.Step.pos_one q5) :)
     have q104 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q103)
     have q105 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 34 _ 29 rfl rfl) (Tropic.Step.cost_lb q5 q21) (Tropic.Step.cmp_link _ q28 _ _ q104 q10) (Tropic.Mag.twoMark q5 q21)
     have q107 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q24)
     have q111 := fun (q109 : Tropic.Good q5 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q109)
     have q123 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 q22 _ (Tropic.spot_intro q5 q23 31 q22 29 rfl rfl) q21 _ (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 27 2 29 rfl rfl) (@Tropic.Op.subRow q5 _ q21))) _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ q97 q9 _ (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) q21 _
       (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) (@Tropic.Op.subRow q5 q21 q9)))
     have q124 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q23 _ q92) _ q123
     have q127 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 q23 _ q92 _ (@Tropic.Lin.radd q5 q23 _ _ q99 q9 _ (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 27 2 29 rfl rfl)
       (@Tropic.Op.subRow q5 _ q9)))
     have q131 := fun (q126 : ¬Tropic.Promo q5 true q7 q9) => have q128 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) q126 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 29))) q128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 30))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q99 q100) :);
       (Tropic.Lin.finish q5 q23 true q7 true (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 27)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 30)) (Tropic.Pack.spot (Nat.pow 29 29))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 29 27))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 30))))) (Tropic.Lin.plus _ _ _ _ _ q127 _ q129) 1 (@Tropic.checked q5 q23 _ 29 rfl rfl)
          (Tropic.Step.pos_one q5) :)
     have q132 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q131)
     have q147 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q131)
     have q152 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzPlus q5 q23 _ q92 _ (@Tropic.Lin.radd q5 q23 q22 _ (Tropic.spot_intro q5 q23 31 q22 29 rfl rfl) q21 _ (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 27 2 29 rfl rfl) (@Tropic.Op.subRow q5 _ q21)))
     have q155 := fun (q153 : ¬Tropic.Good q5 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q153)
     have q156 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (Classical.byContradiction q155)
     have q157 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 0)) q156 2
     have q181 := Tropic.checked q5 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 11)) 1))) 29 rfl rfl
     have q187 := Tropic.Lin.ofGood _ _ true q18 false _ _ (@Tropic.spot_intro q5 q23 21 _ 29 rfl rfl) (Tropic.Op.maxX q5 (e - Playhouse.rate z k) q17)
     have q189 := Tropic.spot_intro q5 q23 24 (Tropic.Op.sub q5 (Playhouse.rate z k) (q2 + (Playhouse.fader z)⁻¹)) 29 rfl rfl
     have q190 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Playhouse.rate z k) (q2 + (Playhouse.fader z)⁻¹))) (@Tropic.Op.leSub q5 _ _) a
     have q201 := Tropic.Step.inv_good q5 (Playhouse.fader z) ((Playhouse.fader z)⁻¹) rfl false false
     have q207 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 75 rfl)
     have q208 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q11 q7) (@Iff.refl _) q207
     have q211 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q23 5 q13 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 6 (Ej 0) 29 rfl rfl) (Tropic.Op.subRow q5 (Ej 0) q11)
     have q212 := Tropic.Lin.rzPlus _ _ _ q211 _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 7 _ 29 rfl rfl) q12 _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 6
       (Ej 0) 29 rfl rfl) (@Tropic.Op.subRow q5 _ q12)))
     have q213 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 8 _ 29 rfl rfl) q11 _ (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) _ _ q42 (@Tropic.Op.subRow q5 _ q11))) _ q212
     have q215 := Tropic.spot_intro q5 q23 8 (Tropic.Op.sub q5 (Playhouse.fader z) q11) 29 rfl rfl
     have q216 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q11) (@Playhouse.fader_eq z qi1))
     have q219 := fun (q217 : ¬Tropic.Good q5 true false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q17 q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q217)
     have q220 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) (Classical.byContradiction q219)
     have q221 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q12)) (Tropic.Op.eqSub q5 (Ej 0) q12) (And.left (And.right (Ej_trigger 17)))
     have q222 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q5 q23 7 _ 29 rfl rfl) (Tropic.Step.of_zero _ _ false q221)
     have q223 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 4)) q220 (Tropic.Pack.spot (Nat.pow 29 7)) q222
     have q224 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q215 q216) _ q223
     have q235 := Tropic.checked q5 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 29 0)) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot
       (Nat.pow 29 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 11)))))))) 29 rfl rfl
     have q249 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q28 _ _ q132 q10) (Tropic.Mag.rootMark q5 q6)
     have q262 := Tropic.spot_intro q5 q23 7 (Tropic.Op.sub q5 (Ej 0) q12) 29 rfl rfl
     have q263 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q262 (Tropic.Step.of_zero _ _ true q221)
     have q266 := @Iff.mp _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 (Ej 0) q11) (@And.left _ _ (@Ej_trigger _))
     have q267 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q23 5 q13 29 rfl rfl) q266
     have q268 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q267 (Tropic.Pack.spot (Nat.pow 29 7)) (@Tropic.Lin.ofGood q5 q23 _ q12 _ _ _ q262 (Tropic.Step.of_zero _ _ false q221))
     have q272 := fun (q265 : ¬Tropic.Promo q5 true q12 q11) => have q269 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) q265 :); have q270 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q5 q23 _ q12 _ q212) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))) q269 :);
       (Tropic.Lin.finish q5 q23 true q12 true (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.spot (Nat.pow 29 7))))
          (Tropic.Lin.plus _ _ _ _ _ q270 _ q268) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q17 q12) (@And.left _ _ (@Q_large _))) :)
     have q273 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q272)
     have q278 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q23 35 _ 29 rfl rfl) (Tropic.Mag.rootMark q5 (Ej 17))
     have q279 := Tropic.Mag.ofUnit _ _ (Ej 17) _ q24
     have q280 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
     have q281 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 17) q7) (@Iff.refl _) q280
     have q282 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 36 (Ej 17) 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 35 _ 29 rfl rfl) (Tropic.Step.cost_lb q5 (Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q281) (Tropic.Mag.twoMark q5
       (Ej 17))
     have q284 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ q262 q12 _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 6 (Ej 0) 29 rfl rfl) (@Tropic.Op.subRow q5 _ q12))) _
       (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 37 _ 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 36 (Ej 17) 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 6 (Ej 0) 29 rfl rfl) (@Tropic.Op.subRow q5 _ _))
     have q285 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q284) (Tropic.Pack.spot (Nat.pow 29 7)) (@Tropic.Lin.ofGood q5 q23 _ q12 _ _ _ q262 (Tropic.Step.of_zero _ _ false q221))
     have q287 := Tropic.spot_intro q5 q23 37 (Tropic.Op.sub q5 (Ej 0) (Ej 17)) 29 rfl rfl
     have q288 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) (Ej 17))) (Tropic.Op.leSub q5 (Ej 0) (Ej 17)) (@And.left _ _ (Ej_trigger 17))
     have q291 := fun (q283 : ¬Tropic.Promo q5 true q12 (Ej 17)) => have q286 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q23 36 (Ej 17) 29 rfl rfl) q283 :); have q289 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 36))) q286 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 37))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q287 q288) :);
       (Tropic.Lin.finish q5 q23 true q12 true (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 37)) (Tropic.Pack.spot (Nat.pow 29 36)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 37)))))
          (Tropic.Lin.plus _ _ _ _ _ q285 _ q289) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q17 q12) (@And.left _ _ (@Q_large _))) :)
     have q292 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q291)
     have q295 := fun (q293 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q17 q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q12 true q293)
     have q296 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 36 (Ej 17) 29 rfl rfl) q292 q295 (Tropic.Mag.twoMark q5 (Ej 17))
     have q301 := fun (q277 : Tropic.Cmp q5 q28 q6 q12) => have q297 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 3 q6 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) q277 (Tropic.Step.cmp_z _ _ _ _ q8)
       (Tropic.Mag.twoMark q5 (Ej 17)) :); have q298 := (Tropic.Mag.plus _ _ _ _ q282 _ (Tropic.Mag.plus _ _ _ _ q296 _ q297) :); have q299 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q279 _ q278) _ q298 :);
       have q300 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 3 q6 29 rfl rfl) q8 q10 _ q299 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q300 :)
     have q302 := Tropic.Mag.strong _ _ q6 _ _ _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 3 q6 29 rfl rfl) q301 q295
     have q305 := Tropic.checked q5 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))))) 29 rfl rfl
     have q307 := fun (q1 : ¬AlmostLE (Scale.v (View.level v)) e q2) => have q32 := (fun (q31 : ¬Tropic.Cmp q5 (Scale.v (View.level v)) q7 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q61 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q32) q10 :); have q63 := (fun (q56 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q16 q15)) => have q59 := (Tropic.Lin.ofGood _ _ false q16 false _ _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl)
       (Tropic.Op.maxComp q5 q15 q17 q56) :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 18)) q58 (Tropic.Pack.spot (Nat.pow 29 13)) q59 :); (Tropic.Lin.finish q5 q23 false q16 false (Tropic.Pack.spot
       (Nat.pow 29 11)) (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q60) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) q61 :) :);
       have q64 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q63) :); have q65 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q5 q23 17 _ 29 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 29 18)) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))) q65 :); have q72 := (fun (q70 : Tropic.Good q5 false false q18) => Tropic.Lin.finish q5 q23 false q16 false (Tropic.Pack.spot (Nat.pow 29 11))
       (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 13)))) (@Tropic.Lin.plus q5 q23 _ q16 _ q57 _ (@Tropic.Lin.plus q5 q23 _ q16 _ q58 _ (@Tropic.Lin.ofGood q5 q23 _ q16 _ q18 _
       (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) q70))) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) q61 :); have q183 := (fun (q178 : ¬Tropic.Cmp q5 q28 q16 q18) => have q179 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) q178 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 18)) q58 (Tropic.Pack.spot (Nat.pow 29 13)) q179 :); (Tropic.Lin.finish q5 q23 false q16 false
       (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 18)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q180) 0 q181 q61 :) :);
       have q184 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) (Classical.byContradiction q183) q61 (Tropic.Mag.rootMark q5 q28) :); have q186 := (fun
       (q68 : Tropic.Promo q5 true q18 (max (e - Playhouse.rate z k) 0)) => have q73 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q68) q72 :); have q176 := (fun (q69 : Tropic.Cmp q5 q28 q16 (max
       (e - Playhouse.rate z k) 0)) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) _ _ q67 q69 q61 (Tropic.Mag.twoMark q5 q21) :); have q80 := (fun (q75 : Tropic.Cmp q5 q28 q14 q7) =>
       have q76 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ (@Tropic.Mag.plus q5 q23 q21 _ q74 _ (@Tropic.Mag.weak q5 q23 q21 q28 q14 _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) q7 _
       (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) q75 q38 (@Tropic.Mag.twoMark q5 q21))) (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (Classical.byContradiction q32) q10 q76 :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q73 _
       (Tropic.Mag.plus _ _ _ _ q77 _ q78) (@Tropic.checked q5 q23 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ _ q34
       (Tropic.Step.cost_ub _ _ q80) q38 (Tropic.Mag.twoMark q5 q21) :); have q108 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ _ q34 (Tropic.Step.cost_ub _ _ q80) q38 (Tropic.Mag.rootMark q5 q28) :);
       have q120 := (fun (q106 : Tropic.Cmp q5 q28 q19 q7) => have q112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) q106 q111 (Tropic.Mag.rootMark q5 q28) :);
       have q113 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q107 _ q112) (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _
       (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (And.right (View.range v)) (Tropic.Step.cmp_link _ q28 _ _ q89 q10) q113 :); have q115 := (Tropic.Mag.plus _ _ _ _ q107 _ (Tropic.Mag.plus _ _ _ _ q108 _ q114) :);
       have q116 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ q115 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q117 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) q116 :); have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q24) _ q117 :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) q80 q10 _ q118 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :); have q121 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) (Tropic.Step.cost_ub _ _ q120) q111 (Tropic.Mag.twoMark q5 q21) :); have q141 := (fun (q125 : Tropic.Cmp q5 q28 q9 q7) => have q133 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) q125 (Tropic.Step.cmp_link _ q28 _ _ q132 q10) (Tropic.Mag.twoMark q5 q21) :); have q134 := (Tropic.Mag.plus _ _ _ _ q74 _
       (Tropic.Mag.plus _ _ _ _ q121 _ q133) :); have q135 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ q134 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _
       (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (And.right (View.range v)) (Tropic.Step.cmp_link _ q28 _ _ q89 q10) q135 :); have q137 := (Tropic.Mag.plus _ _ _ _ q74 _ (Tropic.Mag.plus _ _ _ _ q81 _ q136) :);
       have q138 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ q137 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q139 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (Classical.byContradiction q32) q10 q138 :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q73 _
       (Tropic.Mag.plus _ _ _ _ q139 _ q78) (@Tropic.checked q5 q23 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q140 :) :); have q142 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) q141 :);
       have q143 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q142 2 :); have q144 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q124) _ q143 :); have q149 := (fun
       (q122 : ¬Tropic.Cmp q5 q28 q9 q22) => have q145 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q23 31 q22 29 rfl rfl) q122 :); have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 31)) q145
       (Tropic.Pack.spot (Nat.pow 29 33)) (@Tropic.Lin.ofGood q5 q23 _ q9 _ _ _ q97 q98) :); (Tropic.Lin.finish q5 q23 true q9 true (Tropic.Pack.spot (Nat.pow 29 29)) (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 2)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 31)) (Tropic.Pack.spot (Nat.pow 29 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 27))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 33)) (Tropic.Pack.spot (Nat.pow 29 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 32))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) 2))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 31)) (Tropic.Pack.spot (Nat.pow 29 33)))) (Tropic.Lin.plus _ _ _ _ _ q144 _ q146) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) q147 :) :); have q150 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 31 q22 29 rfl rfl) (Classical.byContradiction q149) (Tropic.Step.cmp_link _ q28 _ _ q132 q10) (Tropic.Mag.twoMark q5 q21) :); have q163 := (fun
       (q160 : Tropic.Good q5 true false q22) => have q161 := (Tropic.Step.sign_zero _ _ q160 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q21) (@Scale.two_le _)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149)
       (Tropic.Step.cmp_link _ q28 _ _ q132 q10) q161 :) :); have q165 := (fun (q151 : ¬Tropic.Cmp q5 q28 q22 q21) => have q158 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) q151 :);
       have q159 := (Tropic.Lin.plus _ _ _ _ _ q157 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 32))) q158 :); (Tropic.Lin.finish q5 q23 true q22 false (Tropic.Pack.spot (Nat.pow 29 31)) (Tropic.spot_intro q5 q23 31 q22 29 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 29 31)) (Tropic.Pack.spot (Nat.pow 29 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 27))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 2) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 32))))) (Tropic.Lin.plus _ _ _ _ _ q152 _ q159) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) q163 :) :); have q166 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149)
       (Tropic.Step.cmp_link _ q28 _ _ q132 q10) :); have q167 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 31 q22 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) (Classical.byContradiction q165) q166
       (Tropic.Mag.twoMark q5 q21) :); have q168 := (Tropic.Mag.plus _ _ _ _ q121 _ (Tropic.Mag.plus _ _ _ _ q150 _ q167) :); have q169 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q90 _ q105) _ q168 :);
       have q170 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ q169 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q171 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl)
       (And.right (View.range v)) (Tropic.Step.cmp_link _ q28 _ _ q89 q10) q170 :); have q172 := (Tropic.Mag.plus _ _ _ _ q74 _ (Tropic.Mag.plus _ _ _ _ q81 _ q171) :); have q173 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ q172 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q174 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl)
       (Classical.byContradiction q32) q10 q173 :); have q175 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q73 _ (Tropic.Mag.plus _ _ _ _ q174 _ q78)
       (@Tropic.checked q5 q23 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q175 :) :); have q177 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) _ _ q67 (Tropic.Step.promo_cmp _ _ _ _ q68) q72
       (Tropic.Mag.rootMark q5 q28) :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) q176 q73 _ (Tropic.Mag.plus _ _ _ _ q177 _ q184) (@Tropic.checked q5 q23 _ 29 rfl rfl) :);
       (Tropic.Mag.finish _ _ q185 :) :); have q188 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q67 q186) (Tropic.Pack.spot (Nat.pow 29 21)) q187 :); have q198 := (fun
       (q193 : Tropic.Good q5 true true q18) => have q194 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxY q5 q15 q17) q193 :); have q195 := (Tropic.Lin.ofGood _ _ false q16 false _ _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) q194 :);
       have q196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 18)) q58 (Tropic.Pack.spot (Nat.pow 29 13)) q195 :); (Tropic.Lin.finish q5 q23 false q16 false (Tropic.Pack.spot (Nat.pow 29 11))
       (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q196) 0 q181 q61 :) :); have q200 := (fun (q45 : ¬Tropic.Cmp q5 q28 q18
       (Playhouse.fader z)⁻¹) => have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q43 q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24)))
       (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q189 q190) :); have q192 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q53 _ q66) _ (Tropic.Lin.plus _ _ _ _ _ q188 _ q191) :); (Tropic.Lin.finish q5 q23 true q18 true (Tropic.Pack.spot
       (Nat.pow 29 13)) (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14))
       (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot (Nat.pow 29 14)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.Pack.spot (Nat.pow 29 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 21)) (Tropic.Pack.spot (Nat.pow 29 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.Pack.spot
       (Nat.pow 29 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22))) (Tropic.Pack.spot (Nat.pow 29 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24)))))) q192 0
       (@Tropic.checked q5 q23 _ 29 rfl rfl) q198 :) :); have q203 := (fun (q44 : Tropic.Good q5 false false (Playhouse.fader z)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q200) q72 (Iff.mpr q201 q44) :);
       have q204 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q42 _ _ q43 rfl q203) :); have q205 := (Tropic.Mag.ofUnit _ _ q6 _ q204 :); have q258 := (fun (q30 : Tropic.Cmp q5 q28 q11 q13) =>
       have q209 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 5 q13 29 rfl rfl) q30 (Tropic.Step.cmp_z _ _ _ _ q208) (Tropic.Mag.twoMark q5 q6) :); have q228 := (fun
       (q225 : Tropic.Good q5 true false q13) => have q226 := (Tropic.Step.sign_zero _ _ q225 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q11) (@And.left _ _ (@Ej_trigger _))) :); (Tropic.Step.cmp_link _ _ _ _ q30
       (Tropic.Step.cmp_z _ _ _ _ q208) q226 :) :); have q230 := (fun (q210 : ¬Tropic.Promo q5 true q13 (Playhouse.fader z)) => have q214 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q213) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q42 q210) :); (Tropic.Lin.finish q5 q23 true q13 false (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q5 q23 5 q13 29 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Lin.plus _ _ _ _ _ q214 _ q224) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) q228 :) :); have q231 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q230) :); have q232 := (Tropic.Step.cmp_link _ _ _ _ q30 (Tropic.Step.cmp_z _ _ _ _ q208) :); have q233 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 5 q13 29 rfl rfl) _ _ q42 q231 q232
       (Tropic.Mag.twoMark q5 q6) :); have q234 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q209 _ q233) _ (@Tropic.Mag.plus q5 q23 q6 _ (@Tropic.Mag.weak q5 q23 q6 q28 q18 _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) _ _ q43
       (Classical.byContradiction q200) q72 (Tropic.Mag.twoMark q5 q6)) _ (@Tropic.Mag.weak q5 q23 q6 q28 q16 _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) q18 _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl)
       (Classical.byContradiction q183) q61 (Tropic.Mag.twoMark q5 q6))) :); have q237 := (fun (q35 : Tropic.Cmp q5 q28 q14 q7) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) q35 q38 (Tropic.Mag.twoMark q5 q6) :); have q40 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q33 _ q39)
       (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (Classical.byContradiction q32) q10 q40 :);
       have q206 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q26 2) _ (Tropic.Mag.plus _ _ _ _ q41 _ q205) :); have q236 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) q208 q10 _ (Tropic.Mag.plus _ _ _ _ q206 _ q234) q235 :); (Tropic.Mag.finish _ _ q236 :) :); have q238 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ _ q34
       (Tropic.Step.cost_ub _ _ q237) q38 (Tropic.Mag.twoMark q5 q6) :); have q240 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ _ q34 (Tropic.Step.cost_ub _ _ q237) q38 (Tropic.Mag.rootMark q5 q28) :);
       have q247 := (fun (q239 : Tropic.Cmp q5 q28 q19 q7) => have q241 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (And.right (View.range v)) (Tropic.Step.cmp_link _ q28 _ _ q89 q10)
       (@Tropic.Mag.forceMark q5 q23 q28 q9 _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ (@Tropic.Mag.plus q5 q23 q28 _ q107 _ (@Tropic.Mag.weak q5 q23 q28 q28 q19 _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) q7 _
       (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) q239 q111 (Tropic.Mag.rootMark q5 q28))) (@Tropic.checked q5 q23 _ 29 rfl rfl)) :); have q242 := (Tropic.Mag.plus _ _ _ _ q107 _ (Tropic.Mag.plus _ _ _ _ q240 _ q241) :);
       have q243 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ q242 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q244 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) q243 :); have q245 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q24) _ q244 :); have q246 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) q237 q10 _ q245 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q246 :) :); have q248 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) (Tropic.Step.cost_ub _ _ q247) q111 (Tropic.Mag.twoMark q5 q6) :); have q250 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q248 _ q249) :);
       have q251 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ q250 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q252 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl)
       (And.right (View.range v)) (Tropic.Step.cmp_link _ q28 _ _ q89 q10) q251 :); have q253 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q238 _ q252) :); have q254 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ q253 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q255 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl)
       (Classical.byContradiction q32) q10 q254 :); have q256 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q26 2) _ (Tropic.Mag.plus _ _ _ _ q255 _ q205) :); have q257 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) q208 q10 _ (Tropic.Mag.plus _ _ _ _ q256 _ q234) q235 :); (Tropic.Mag.finish _ _ q257 :) :);
       have q259 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q23 5 q13 29 rfl rfl) q258 :); have q260 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q29) (Tropic.Pack.spot (Nat.pow 29 5)) q259 :);
       have q275 := (fun (q27 : ¬Tropic.Cmp q5 q28 q11 q12) => have q261 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) q27 :); have q264 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 4))) q261 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) q263 :); (Tropic.Lin.finish q5 q23 true q11 true (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Lin.plus _ _ _ _ _ q260 _ q264) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) q273 :) :); have q276 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) (Classical.byContradiction q275) (Tropic.Step.cmp_z _ _ _ _ q208) (Tropic.Mag.twoMark q5 q6) :); have q303 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q5 q23 q6 _ q6 _ (@Tropic.spot_intro q5 q23 3 q6 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 2 _ 29 rfl rfl) (@Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.twoMark q5 q6)) _
       (Tropic.Mag.plus _ _ _ _ q276 _ q302) :); have q304 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q26 _ q25) _ q303 :); have q306 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) q208 q10 _ q304 q305 :); (Tropic.Mag.finish _ _ q306 :)
     exact Classical.byContradiction q307)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := Performance.cost (Playhouse.showing z v) (Performance.mask (Playhouse.showing z v) k)
     have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Ej 50
     let q7 := Tropic.Step.one q5
     have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 17) q6 q7) (@Iff.refl _) q3
     let q9 := Scale.v (EjS 50)
     have q10 := Tropic.Step.cmp_link q5 q9 q6 q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
     let q11 := Ej 75
     let q12 := Q 510000000
     let q13 := Tropic.Op.sub q5 (Ej 0) q11
     let q14 := Tropic.Step.cost q5 (Scale.v (View.level v))
     let q15 := q2 - h
     let q16 := max q15 0
     let q17 := Tropic.Step.zero q5
     let q18 := Tropic.Op.sub q5 q16 q17
     let q19 := Tropic.Step.cost q5 q9
     have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q21 := Scale.v Ceiling
     let q22 := Tropic.Op.sub q5 2 q21
     let q23 : (Tropic.Basis q5) := { base := 29, env := Tropic.fork q5 18 (Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q11) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q6) fun h => q6))
                                        (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q12) fun h => q13) (Tropic.fork q5 6 (fun h => Ej 0) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Ej 0) q12) fun h => Tropic.Op.sub q5
                                        (Playhouse.fader z) q11)))) (Tropic.fork q5 13 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Playhouse.fader z) fun h => q14) (Tropic.fork q5 11 (fun h => q16) (Tropic.fork q5 12 (fun h =>
                                        (Playhouse.fader z)⁻¹) fun h => q18))) (Tropic.fork q5 15 (Tropic.fork q5 14 (fun h => q15) fun h_1 => h) (Tropic.fork q5 16 (fun h => q2) (Tropic.fork q5 17 (fun h => Tropic.Op.sub q5 q16 q15)
                                        fun h => q17))))) (Tropic.fork q5 27 (Tropic.fork q5 22 (Tropic.fork q5 20 (Tropic.fork q5 19 (fun h_1 => Playhouse.fee z k - h) fun h => Playhouse.fee z k) (Tropic.fork q5 21 (fun h_1 =>
       Tropic.Op.sub q5 (max (Playhouse.fee z k - h) 0) (Playhouse.fee z k - h)) fun h_1 => max (Playhouse.fee z k - h) 0)) (Tropic.fork q5 24 (Tropic.fork q5 23 (fun h => Playhouse.fee z k + (Playhouse.fader z)⁻¹) fun h =>
       Tropic.Op.sub q5 q2 (Playhouse.fee z k + (Playhouse.fader z)⁻¹)) (Tropic.fork q5 25 (fun h => q19) (Tropic.fork q5 26 (fun h => Scale.v (View.level v)) fun h => 2)))) (Tropic.fork q5 32 (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h =>
       Tropic.Op.sub q5 2 (Scale.v (View.level v))) fun h => q9) (Tropic.fork q5 30 (fun h => Tropic.Op.sub q5 2 q9) (Tropic.fork q5 31 (fun h => q22) fun h => q21))) (Tropic.fork q5 34 (Tropic.fork q5 33 (fun h => Tropic.Op.sub q5 q21 q9)
       fun h => Tropic.Step.cost q5 q21) (Tropic.fork q5 35 (fun h => Tropic.Step.cost q5 (Ej 17)) (Tropic.fork q5 36 (fun h => Ej 17) fun h => Tropic.Op.sub q5 (Ej 0) (Ej 17)))))) }
     have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl)
     have q25 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q23 2 _ 29 rfl rfl) (Tropic.Mag.rootMark q5 q6)
     have q26 := Tropic.Mag.ofUnit q5 q23 q6 (Tropic.Pack.spot (Nat.pow 29 0)) q24
     let q28 := Tropic.Step.two q5
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 q13 _ (@Tropic.spot_intro q5 q23 5 q13 29 rfl rfl) q11 _ (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) _ _
       (@Tropic.spot_intro q5 q23 6 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ q11))) _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 7 _ 29 rfl rfl) q12 _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) _ _
       (@Tropic.spot_intro q5 q23 6 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ q12))
     have q33 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q24)
     have q34 := Tropic.spot_intro q5 q23 26 (Scale.v (View.level v)) 29 rfl rfl
     have q38 := fun (q36 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q36)
     have q42 := Tropic.spot_intro q5 q23 9 (Playhouse.fader z) 29 rfl rfl
     have q43 := Tropic.spot_intro q5 q23 12 ((Playhouse.fader z)⁻¹) 29 rfl rfl
     have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 17 _ 29 rfl rfl) q15 _ (@Tropic.spot_intro q5 q23 14 q15 29 rfl rfl) q16 _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl)
       (@Tropic.Op.subRow q5 q16 q15)) _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 q18 _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) q17 _ (@Tropic.spot_intro q5 q23 18 q17 29 rfl rfl) q16 _
       (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (@Tropic.Op.subRow q5 q16 q17)))
     have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 q15 _ (@Tropic.spot_intro q5 q23 14 q15 29 rfl rfl) h _ (@Tropic.spot_intro q5 q23 15 h 29 rfl rfl) q2 _
       (@Tropic.spot_intro q5 q23 16 q2 29 rfl rfl) (@Tropic.Op.subRow q5 q2 h))) _ q46
     have q48 := Tropic.spot_intro q5 q23 19 (Playhouse.fee z k - h) 29 rfl rfl
     have q49 := Tropic.spot_intro q5 q23 20 (Playhouse.fee z k) 29 rfl rfl
     have q50 := Tropic.Lin.radd _ _ _ _ q48 _ _ (Tropic.spot_intro q5 q23 15 h 29 rfl rfl) _ _ q49 (Tropic.Op.subRow q5 (Playhouse.fee z k) h)
     have q51 := Tropic.Lin.rzPlus _ _ _ q50 _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 21 _ 29 rfl rfl) _ _ q48 _ _ (@Tropic.spot_intro q5 q23 22 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q52 := Tropic.Lin.rzPlus _ _ _ q51 _ (@Tropic.Lin.rzPlus q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ q49 _ _ q43 _ _ (@Tropic.spot_intro q5 q23 23 _ 29 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q23 _ _
       (@Tropic.spot_intro q5 q23 24 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 23 _ 29 rfl rfl) q2 _ (@Tropic.spot_intro q5 q23 16 q2 29 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
     have q53 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q47 _ q52)
     have q54 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q17)
     have q55 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q5 q23 18 q17 29 rfl rfl) q54
     have q57 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 q18 _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) q17 _ (Tropic.spot_intro q5 q23 18 q17 29 rfl rfl) q16 _
       (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (@Tropic.Op.subRow q5 q16 q17)))
     have q58 := Tropic.Lin.ofGood _ _ false q16 false _ _ (Tropic.spot_intro q5 q23 18 q17 29 rfl rfl) rfl
     have q67 := Tropic.spot_intro q5 q23 22 (max (Playhouse.fee z k - h) 0) 29 rfl rfl
     have q74 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q24)
     have q83 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 q23 _ (@Tropic.Lin.rscale q5 q23 _ _ (@Tropic.spot_intro q5 q23 27 _ 29 rfl rfl) q7 _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
       (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 28 _ 29 rfl rfl) _ _ q34 _ _ (@Tropic.spot_intro q5 q23 27 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q84 := Tropic.spot_intro q5 q23 28 (Tropic.Op.sub q5 2 (Scale.v (View.level v))) 29 rfl rfl
     have q85 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v (View.level v)))) (Tropic.Op.leSub q5 2 (Scale.v (View.level v))) (Scale.two_le (View.level v))
     have q88 := fun (q82 : ¬Tropic.Promo q5 true q7 (Scale.v (View.level v))) => have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 26))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q34 q82) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 28))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q84 q85) :); (Tropic.Lin.finish q5 q23 true q7 true (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 29 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 28)) (Tropic.Pack.spot (Nat.pow 29 26))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 29 27))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 26))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 29 28))))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q86) 1 (@Tropic.checked q5 q23 _ 29 rfl rfl) (Tropic.Step.pos_one q5) :)
     have q89 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88)
     have q90 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q23 34 _ 29 rfl rfl) (Tropic.Mag.rootMark q5 q21)
     have q92 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q23 27 2 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
     have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 33 _ 29 rfl rfl) q9 _ (@Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) q21 _
       (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) (@Tropic.Op.subRow q5 q21 q9))) _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 30 _ 29 rfl rfl) q9 _ (@Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 27 2 29 rfl rfl) (@Tropic.Op.subRow q5 _ q9))
     have q94 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q92 _ q93)
     have q97 := Tropic.spot_intro q5 q23 33 (Tropic.Op.sub q5 q21 q9) 29 rfl rfl
     have q98 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q21 q9) rfl)
     have q99 := Tropic.spot_intro q5 q23 30 (Tropic.Op.sub q5 2 q9) 29 rfl rfl
     have q100 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q9)) (Tropic.Op.leSub q5 2 q9) (Scale.two_le (EjS 50))
     have q101 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 33)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q97 q98) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 30))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q99 q100)
     have q103 := fun (q91 : ¬Tropic.Promo q5 true q7 q21) => have q95 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) q91 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ q94 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 32))) q95 :); (Tropic.Lin.finish q5 q23 true q7 true (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                    (Tropic.Pack.spot (Nat.pow 29 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 29 33)) (Tropic.Pack.spot (Nat.pow 29 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 30)) (Tropic.Pack.spot
                                    (Nat.pow 29 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 27)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 32)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 33)) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 29 30))))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q101) 1 (@Tropic.checked q5 q23 _ 29 rfl rfl) (Tropic.Step.pos_one q5) :)
     have q104 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q103)
     have q105 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 34 _ 29 rfl rfl) (Tropic.Step.cost_lb q5 q21) (Tropic.Step.cmp_link _ q28 _ _ q104 q10) (Tropic.Mag.twoMark q5 q21)
     have q107 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q24)
     have q111 := fun (q109 : Tropic.Good q5 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q109)
     have q123 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 q22 _ (Tropic.spot_intro q5 q23 31 q22 29 rfl rfl) q21 _ (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 27 2 29 rfl rfl) (@Tropic.Op.subRow q5 _ q21))) _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ q97 q9 _ (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) q21 _
       (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) (@Tropic.Op.subRow q5 q21 q9)))
     have q124 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q23 _ q92) _ q123
     have q127 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 q23 _ q92 _ (@Tropic.Lin.radd q5 q23 _ _ q99 q9 _ (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 27 2 29 rfl rfl)
       (@Tropic.Op.subRow q5 _ q9)))
     have q131 := fun (q126 : ¬Tropic.Promo q5 true q7 q9) => have q128 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) q126 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 29))) q128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 30))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q99 q100) :);
       (Tropic.Lin.finish q5 q23 true q7 true (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 27)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 30)) (Tropic.Pack.spot (Nat.pow 29 29))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 29 27))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 30))))) (Tropic.Lin.plus _ _ _ _ _ q127 _ q129) 1 (@Tropic.checked q5 q23 _ 29 rfl rfl)
          (Tropic.Step.pos_one q5) :)
     have q132 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q131)
     have q147 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q131)
     have q152 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzPlus q5 q23 _ q92 _ (@Tropic.Lin.radd q5 q23 q22 _ (Tropic.spot_intro q5 q23 31 q22 29 rfl rfl) q21 _ (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 27 2 29 rfl rfl) (@Tropic.Op.subRow q5 _ q21)))
     have q155 := fun (q153 : ¬Tropic.Good q5 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q153)
     have q156 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (Classical.byContradiction q155)
     have q157 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 0)) q156 2
     have q181 := Tropic.checked q5 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 11)) 1))) 29 rfl rfl
     have q187 := Tropic.Lin.ofGood _ _ true q18 false _ _ (@Tropic.spot_intro q5 q23 21 _ 29 rfl rfl) (Tropic.Op.maxX q5 (Playhouse.fee z k - h) q17)
     have q189 := Tropic.spot_intro q5 q23 24 (Tropic.Op.sub q5 q2 (Playhouse.fee z k + (Playhouse.fader z)⁻¹)) 29 rfl rfl
     have q190 := Tropic.Op.leSub q5 q2 (Playhouse.fee z k + (Playhouse.fader z)⁻¹)
     have q191 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (Playhouse.fee z k + (Playhouse.fader z)⁻¹))) q190 b
     have q202 := Tropic.Step.inv_good q5 (Playhouse.fader z) ((Playhouse.fader z)⁻¹) rfl false false
     have q208 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 75 rfl)
     have q209 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q11 q7) (@Iff.refl _) q208
     have q212 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q23 5 q13 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 6 (Ej 0) 29 rfl rfl) (Tropic.Op.subRow q5 (Ej 0) q11)
     have q213 := Tropic.Lin.rzPlus _ _ _ q212 _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 7 _ 29 rfl rfl) q12 _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 6
       (Ej 0) 29 rfl rfl) (@Tropic.Op.subRow q5 _ q12)))
     have q214 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 8 _ 29 rfl rfl) q11 _ (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) _ _ q42 (@Tropic.Op.subRow q5 _ q11))) _ q213
     have q216 := Tropic.spot_intro q5 q23 8 (Tropic.Op.sub q5 (Playhouse.fader z) q11) 29 rfl rfl
     have q217 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q11) (@Playhouse.fader_eq z qi1))
     have q220 := fun (q218 : ¬Tropic.Good q5 true false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q17 q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q218)
     have q221 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) (Classical.byContradiction q220)
     have q222 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q12)) (Tropic.Op.eqSub q5 (Ej 0) q12) (And.left (And.right (Ej_trigger 17)))
     have q223 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q5 q23 7 _ 29 rfl rfl) (Tropic.Step.of_zero _ _ false q222)
     have q224 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 4)) q221 (Tropic.Pack.spot (Nat.pow 29 7)) q223
     have q225 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q216 q217) _ q224
     have q236 := Tropic.checked q5 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 29 0)) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot
       (Nat.pow 29 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 11)))))))) 29 rfl rfl
     have q250 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q28 _ _ q132 q10) (Tropic.Mag.rootMark q5 q6)
     have q263 := Tropic.spot_intro q5 q23 7 (Tropic.Op.sub q5 (Ej 0) q12) 29 rfl rfl
     have q264 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q263 (Tropic.Step.of_zero _ _ true q222)
     have q267 := @Iff.mp _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 (Ej 0) q11) (@And.left _ _ (@Ej_trigger _))
     have q268 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q23 5 q13 29 rfl rfl) q267
     have q269 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q268 (Tropic.Pack.spot (Nat.pow 29 7)) (@Tropic.Lin.ofGood q5 q23 _ q12 _ _ _ q263 (Tropic.Step.of_zero _ _ false q222))
     have q273 := fun (q266 : ¬Tropic.Promo q5 true q12 q11) => have q270 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) q266 :); have q271 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q5 q23 _ q12 _ q213) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))) q270 :);
       (Tropic.Lin.finish q5 q23 true q12 true (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.spot (Nat.pow 29 7))))
          (Tropic.Lin.plus _ _ _ _ _ q271 _ q269) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q17 q12) (@And.left _ _ (@Q_large _))) :)
     have q274 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q273)
     have q279 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q23 35 _ 29 rfl rfl) (Tropic.Mag.rootMark q5 (Ej 17))
     have q280 := Tropic.Mag.ofUnit _ _ (Ej 17) _ q24
     have q281 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
     have q282 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 17) q7) (@Iff.refl _) q281
     have q283 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 36 (Ej 17) 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 35 _ 29 rfl rfl) (Tropic.Step.cost_lb q5 (Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q282) (Tropic.Mag.twoMark q5
       (Ej 17))
     have q285 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ q263 q12 _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 6 (Ej 0) 29 rfl rfl) (@Tropic.Op.subRow q5 _ q12))) _
       (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 37 _ 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 36 (Ej 17) 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 6 (Ej 0) 29 rfl rfl) (@Tropic.Op.subRow q5 _ _))
     have q286 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q285) (Tropic.Pack.spot (Nat.pow 29 7)) (@Tropic.Lin.ofGood q5 q23 _ q12 _ _ _ q263 (Tropic.Step.of_zero _ _ false q222))
     have q288 := Tropic.spot_intro q5 q23 37 (Tropic.Op.sub q5 (Ej 0) (Ej 17)) 29 rfl rfl
     have q289 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) (Ej 17))) (Tropic.Op.leSub q5 (Ej 0) (Ej 17)) (@And.left _ _ (Ej_trigger 17))
     have q292 := fun (q284 : ¬Tropic.Promo q5 true q12 (Ej 17)) => have q287 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q23 36 (Ej 17) 29 rfl rfl) q284 :); have q290 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 36))) q287 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 37))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q288 q289) :);
       (Tropic.Lin.finish q5 q23 true q12 true (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 37)) (Tropic.Pack.spot (Nat.pow 29 36)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 37)))))
          (Tropic.Lin.plus _ _ _ _ _ q286 _ q290) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q17 q12) (@And.left _ _ (@Q_large _))) :)
     have q293 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q292)
     have q296 := fun (q294 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q17 q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q12 true q294)
     have q297 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 36 (Ej 17) 29 rfl rfl) q293 q296 (Tropic.Mag.twoMark q5 (Ej 17))
     have q302 := fun (q278 : Tropic.Cmp q5 q28 q6 q12) => have q298 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 3 q6 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) q278 (Tropic.Step.cmp_z _ _ _ _ q8)
       (Tropic.Mag.twoMark q5 (Ej 17)) :); have q299 := (Tropic.Mag.plus _ _ _ _ q283 _ (Tropic.Mag.plus _ _ _ _ q297 _ q298) :); have q300 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q280 _ q279) _ q299 :);
       have q301 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 3 q6 29 rfl rfl) q8 q10 _ q300 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q301 :)
     have q303 := Tropic.Mag.strong _ _ q6 _ _ _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 3 q6 29 rfl rfl) q302 q296
     have q306 := Tropic.checked q5 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))))) 29 rfl rfl
     have q308 := fun (q1 : ¬AlmostLE (Scale.v (View.level v)) q2 h) => have q32 := (fun (q31 : ¬Tropic.Cmp q5 (Scale.v (View.level v)) q7 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q61 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q32) q10 :); have q63 := (fun (q56 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q16 q15)) => have q59 := (Tropic.Lin.ofGood _ _ false q16 false _ _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl)
       (Tropic.Op.maxComp q5 q15 q17 q56) :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 18)) q58 (Tropic.Pack.spot (Nat.pow 29 13)) q59 :); (Tropic.Lin.finish q5 q23 false q16 false (Tropic.Pack.spot
       (Nat.pow 29 11)) (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q60) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) q61 :) :);
       have q64 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q63) :); have q65 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q5 q23 17 _ 29 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 29 18)) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))) q65 :); have q72 := (fun (q70 : Tropic.Good q5 false false q18) => Tropic.Lin.finish q5 q23 false q16 false (Tropic.Pack.spot (Nat.pow 29 11))
       (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 13)))) (@Tropic.Lin.plus q5 q23 _ q16 _ q57 _ (@Tropic.Lin.plus q5 q23 _ q16 _ q58 _ (@Tropic.Lin.ofGood q5 q23 _ q16 _ q18 _
       (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) q70))) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) q61 :); have q183 := (fun (q178 : ¬Tropic.Cmp q5 q28 q16 q18) => have q179 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) q178 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 18)) q58 (Tropic.Pack.spot (Nat.pow 29 13)) q179 :); (Tropic.Lin.finish q5 q23 false q16 false
       (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 18)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q180) 0 q181 q61 :) :);
       have q184 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) (Classical.byContradiction q183) q61 (Tropic.Mag.rootMark q5 q28) :); have q186 := (fun
       (q68 : Tropic.Promo q5 true q18 (max (Playhouse.fee z k - h) 0)) => have q73 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q68) q72 :); have q176 := (fun (q69 : Tropic.Cmp q5 q28 q16 (max
       (Playhouse.fee z k - h) 0)) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) _ _ q67 q69 q61 (Tropic.Mag.twoMark q5 q21) :); have q80 := (fun (q75 : Tropic.Cmp q5 q28 q14 q7) =>
       have q76 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ (@Tropic.Mag.plus q5 q23 q21 _ q74 _ (@Tropic.Mag.weak q5 q23 q21 q28 q14 _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) q7 _
       (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) q75 q38 (@Tropic.Mag.twoMark q5 q21))) (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (Classical.byContradiction q32) q10 q76 :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) r) q73 _
       (Tropic.Mag.plus _ _ _ _ q77 _ q78) (@Tropic.checked q5 q23 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ _ q34
       (Tropic.Step.cost_ub _ _ q80) q38 (Tropic.Mag.twoMark q5 q21) :); have q108 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ _ q34 (Tropic.Step.cost_ub _ _ q80) q38 (Tropic.Mag.rootMark q5 q28) :);
       have q120 := (fun (q106 : Tropic.Cmp q5 q28 q19 q7) => have q112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) q106 q111 (Tropic.Mag.rootMark q5 q28) :);
       have q113 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q107 _ q112) (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _
       (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (And.right (View.range v)) (Tropic.Step.cmp_link _ q28 _ _ q89 q10) q113 :); have q115 := (Tropic.Mag.plus _ _ _ _ q107 _ (Tropic.Mag.plus _ _ _ _ q108 _ q114) :);
       have q116 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ q115 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q117 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) q116 :); have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q24) _ q117 :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) q80 q10 _ q118 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :); have q121 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) (Tropic.Step.cost_ub _ _ q120) q111 (Tropic.Mag.twoMark q5 q21) :); have q141 := (fun (q125 : Tropic.Cmp q5 q28 q9 q7) => have q133 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) q125 (Tropic.Step.cmp_link _ q28 _ _ q132 q10) (Tropic.Mag.twoMark q5 q21) :); have q134 := (Tropic.Mag.plus _ _ _ _ q74 _
       (Tropic.Mag.plus _ _ _ _ q121 _ q133) :); have q135 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ q134 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _
       (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (And.right (View.range v)) (Tropic.Step.cmp_link _ q28 _ _ q89 q10) q135 :); have q137 := (Tropic.Mag.plus _ _ _ _ q74 _ (Tropic.Mag.plus _ _ _ _ q81 _ q136) :);
       have q138 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ q137 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q139 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (Classical.byContradiction q32) q10 q138 :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) r) q73 _
       (Tropic.Mag.plus _ _ _ _ q139 _ q78) (@Tropic.checked q5 q23 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q140 :) :); have q142 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) q141 :);
       have q143 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q142 2 :); have q144 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q124) _ q143 :); have q149 := (fun
       (q122 : ¬Tropic.Cmp q5 q28 q9 q22) => have q145 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q23 31 q22 29 rfl rfl) q122 :); have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 31)) q145
       (Tropic.Pack.spot (Nat.pow 29 33)) (@Tropic.Lin.ofGood q5 q23 _ q9 _ _ _ q97 q98) :); (Tropic.Lin.finish q5 q23 true q9 true (Tropic.Pack.spot (Nat.pow 29 29)) (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 2)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 31)) (Tropic.Pack.spot (Nat.pow 29 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 27))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 33)) (Tropic.Pack.spot (Nat.pow 29 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 32))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) 2))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 31)) (Tropic.Pack.spot (Nat.pow 29 33)))) (Tropic.Lin.plus _ _ _ _ _ q144 _ q146) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) q147 :) :); have q150 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 31 q22 29 rfl rfl) (Classical.byContradiction q149) (Tropic.Step.cmp_link _ q28 _ _ q132 q10) (Tropic.Mag.twoMark q5 q21) :); have q163 := (fun
       (q160 : Tropic.Good q5 true false q22) => have q161 := (Tropic.Step.sign_zero _ _ q160 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q21) (@Scale.two_le _)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149)
       (Tropic.Step.cmp_link _ q28 _ _ q132 q10) q161 :) :); have q165 := (fun (q151 : ¬Tropic.Cmp q5 q28 q22 q21) => have q158 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) q151 :);
       have q159 := (Tropic.Lin.plus _ _ _ _ _ q157 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 32))) q158 :); (Tropic.Lin.finish q5 q23 true q22 false (Tropic.Pack.spot (Nat.pow 29 31)) (Tropic.spot_intro q5 q23 31 q22 29 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 29 31)) (Tropic.Pack.spot (Nat.pow 29 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 27))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 2) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 32))))) (Tropic.Lin.plus _ _ _ _ _ q152 _ q159) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) q163 :) :); have q166 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149)
       (Tropic.Step.cmp_link _ q28 _ _ q132 q10) :); have q167 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 31 q22 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 32 q21 29 rfl rfl) (Classical.byContradiction q165) q166
       (Tropic.Mag.twoMark q5 q21) :); have q168 := (Tropic.Mag.plus _ _ _ _ q121 _ (Tropic.Mag.plus _ _ _ _ q150 _ q167) :); have q169 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q90 _ q105) _ q168 :);
       have q170 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ q169 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q171 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl)
       (And.right (View.range v)) (Tropic.Step.cmp_link _ q28 _ _ q89 q10) q170 :); have q172 := (Tropic.Mag.plus _ _ _ _ q74 _ (Tropic.Mag.plus _ _ _ _ q81 _ q171) :); have q173 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ q172 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q174 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl)
       (Classical.byContradiction q32) q10 q173 :); have q175 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) r) q73 _ (Tropic.Mag.plus _ _ _ _ q174 _ q78)
       (@Tropic.checked q5 q23 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q175 :) :); have q177 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) _ _ q67 (Tropic.Step.promo_cmp _ _ _ _ q68) q72
       (Tropic.Mag.rootMark q5 q28) :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) q176 q73 _ (Tropic.Mag.plus _ _ _ _ q177 _ q184) (@Tropic.checked q5 q23 _ 29 rfl rfl) :);
       (Tropic.Mag.finish _ _ q185 :) :); have q188 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q67 q186) (Tropic.Pack.spot (Nat.pow 29 21)) q187 :); have q199 := (fun
       (q194 : Tropic.Good q5 true true q18) => have q195 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxY q5 q15 q17) q194 :); have q196 := (Tropic.Lin.ofGood _ _ false q16 false _ _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) q195 :);
       have q197 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 18)) q58 (Tropic.Pack.spot (Nat.pow 29 13)) q196 :); (Tropic.Lin.finish q5 q23 false q16 false (Tropic.Pack.spot (Nat.pow 29 11))
       (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q197) 0 q181 q61 :) :); have q201 := (fun (q45 : ¬Tropic.Cmp q5 q28 q18
       (Playhouse.fader z)⁻¹) => have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q43 q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24)))
       (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q189 q191) :); have q193 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q53 _ q66) _ (Tropic.Lin.plus _ _ _ _ _ q188 _ q192) :); (Tropic.Lin.finish q5 q23 true q18 true (Tropic.Pack.spot
       (Nat.pow 29 13)) (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14))
       (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot (Nat.pow 29 14)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 21)) (Tropic.Pack.spot (Nat.pow 29 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 20)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.Pack.spot
       (Nat.pow 29 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22))) (Tropic.Pack.spot (Nat.pow 29 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24)))))) q193 0
       (@Tropic.checked q5 q23 _ 29 rfl rfl) q199 :) :); have q204 := (fun (q44 : Tropic.Good q5 false false (Playhouse.fader z)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q201) q72 (Iff.mpr q202 q44) :);
       have q205 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q42 _ _ q43 rfl q204) :); have q206 := (Tropic.Mag.ofUnit _ _ q6 _ q205 :); have q259 := (fun (q30 : Tropic.Cmp q5 q28 q11 q13) =>
       have q210 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 5 q13 29 rfl rfl) q30 (Tropic.Step.cmp_z _ _ _ _ q209) (Tropic.Mag.twoMark q5 q6) :); have q229 := (fun
       (q226 : Tropic.Good q5 true false q13) => have q227 := (Tropic.Step.sign_zero _ _ q226 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q11) (@And.left _ _ (@Ej_trigger _))) :); (Tropic.Step.cmp_link _ _ _ _ q30
       (Tropic.Step.cmp_z _ _ _ _ q209) q227 :) :); have q231 := (fun (q211 : ¬Tropic.Promo q5 true q13 (Playhouse.fader z)) => have q215 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q214) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q42 q211) :); (Tropic.Lin.finish q5 q23 true q13 false (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q5 q23 5 q13 29 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Lin.plus _ _ _ _ _ q215 _ q225) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) q229 :) :); have q232 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q231) :); have q233 := (Tropic.Step.cmp_link _ _ _ _ q30 (Tropic.Step.cmp_z _ _ _ _ q209) :); have q234 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 5 q13 29 rfl rfl) _ _ q42 q232 q233
       (Tropic.Mag.twoMark q5 q6) :); have q235 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q210 _ q234) _ (@Tropic.Mag.plus q5 q23 q6 _ (@Tropic.Mag.weak q5 q23 q6 q28 q18 _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl) _ _ q43
       (Classical.byContradiction q201) q72 (Tropic.Mag.twoMark q5 q6)) _ (@Tropic.Mag.weak q5 q23 q6 q28 q16 _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) q18 _ (Tropic.spot_intro q5 q23 13 q18 29 rfl rfl)
       (Classical.byContradiction q183) q61 (Tropic.Mag.twoMark q5 q6))) :); have q238 := (fun (q35 : Tropic.Cmp q5 q28 q14 q7) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) q35 q38 (Tropic.Mag.twoMark q5 q6) :); have q40 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q33 _ q39)
       (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl) (Classical.byContradiction q32) q10 q40 :);
       have q207 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q26 2) _ (Tropic.Mag.plus _ _ _ _ q41 _ q206) :); have q237 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) q209 q10 _ (Tropic.Mag.plus _ _ _ _ q207 _ q235) q236 :); (Tropic.Mag.finish _ _ q237 :) :); have q239 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ _ q34
       (Tropic.Step.cost_ub _ _ q238) q38 (Tropic.Mag.twoMark q5 q6) :); have q241 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ _ q34 (Tropic.Step.cost_ub _ _ q238) q38 (Tropic.Mag.rootMark q5 q28) :);
       have q248 := (fun (q240 : Tropic.Cmp q5 q28 q19 q7) => have q242 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) (And.right (View.range v)) (Tropic.Step.cmp_link _ q28 _ _ q89 q10)
       (@Tropic.Mag.forceMark q5 q23 q28 q9 _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ (@Tropic.Mag.plus q5 q23 q28 _ q107 _ (@Tropic.Mag.weak q5 q23 q28 q28 q19 _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) q7 _
       (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) q240 q111 (Tropic.Mag.rootMark q5 q28))) (@Tropic.checked q5 q23 _ 29 rfl rfl)) :); have q243 := (Tropic.Mag.plus _ _ _ _ q107 _ (Tropic.Mag.plus _ _ _ _ q241 _ q242) :);
       have q244 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ q243 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q245 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) q244 :); have q246 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q24) _ q245 :); have q247 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) q238 q10 _ q246 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q247 :) :); have q249 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 29 q9 29 rfl rfl) (Tropic.Step.cost_ub _ _ q248) q111 (Tropic.Mag.twoMark q5 q6) :); have q251 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q249 _ q250) :);
       have q252 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q23 25 q19 29 rfl rfl) _ q251 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q253 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl)
       (And.right (View.range v)) (Tropic.Step.cmp_link _ q28 _ _ q89 q10) q252 :); have q254 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q239 _ q253) :); have q255 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q5 q23 10 q14 29 rfl rfl) _ q254 (@Tropic.checked q5 q23 _ 29 rfl rfl) :); have q256 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 11 q16 29 rfl rfl)
       (Classical.byContradiction q32) q10 q255 :); have q257 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q26 2) _ (Tropic.Mag.plus _ _ _ _ q256 _ q206) :); have q258 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) q209 q10 _ (Tropic.Mag.plus _ _ _ _ q257 _ q235) q236 :); (Tropic.Mag.finish _ _ q258 :) :);
       have q260 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q23 5 q13 29 rfl rfl) q259 :); have q261 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q29) (Tropic.Pack.spot (Nat.pow 29 5)) q260 :);
       have q276 := (fun (q27 : ¬Tropic.Cmp q5 q28 q11 q12) => have q262 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) q27 :); have q265 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 4))) q262 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) q264 :); (Tropic.Lin.finish q5 q23 true q11 true (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Lin.plus _ _ _ _ _ q261 _ q265) 0 (@Tropic.checked q5 q23 _ 29 rfl rfl) q274 :) :); have q277 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) _ _ (Tropic.spot_intro q5 q23 4 q12 29 rfl rfl) (Classical.byContradiction q276) (Tropic.Step.cmp_z _ _ _ _ q209) (Tropic.Mag.twoMark q5 q6) :); have q304 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q5 q23 q6 _ q6 _ (@Tropic.spot_intro q5 q23 3 q6 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 2 _ 29 rfl rfl) (@Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.twoMark q5 q6)) _
       (Tropic.Mag.plus _ _ _ _ q277 _ q303) :); have q305 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q26 _ q25) _ q304 :); have q307 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q7 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q23 1 q11 29 rfl rfl) q209 q10 _ q305 q306 :); (Tropic.Mag.finish _ _ q307 :)
     exact Classical.byContradiction q308)

end Advert

namespace Playhouse
variable (z : Playhouse) [PrismAPI] [z.OffBook]

def cubeKey (x : ℝˢ) : z.Ticket :=
  (z.cube x).look x 0

def cardKey (s : Slot) (x y : ℝˢ) (A : z.Col) : z.Ticket :=
  let f := z.card s x y A
  f.look (x+y-s.mu) (f.fare z.tab)

def cartKey (c : Quote) (a : z.high.Cart) : z.Ticket :=
  (z.cart c a).look (z.cart c a).earn (z.high.cashBound c)

theorem legal_cubeKey : Legal z.cubeKey := by exact fun I => plot_fun (α := fun i => Obj.El (fixed ℝ)) (β := fun i x => Ticket z) fun J r x a => Transfer.Prog.plot_read
                                                ((_ : (_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty (Production.toProgram ρ.2).U }) × Flyer (Production.toProgram ρ.1.2).toScenery) × ℝ) × ℝ) (fun ρ =>
                                                (Production.toProgram ρ.1.1.1.1.2).U) (fun ρ => @Program.index (Production.toProgram ρ.1.1.1.1.2) (Advert.index._proof_1 ρ) ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty (Production.toProgram ρ.2).U }) × Flyer (Production.toProgram ρ.1.2).toScenery) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push
  ((ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty (Production.toProgram ρ.2).U }) × Flyer (Production.toProgram ρ.1.2).toScenery) (fun ρ => ℝ)
  (Transfer.Prog.plot_push { ρ : (_ : PUnit.{1}) × Production // Nonempty (Production.toProgram ρ.2).U } (fun ρ => Flyer (Production.toProgram ρ.1.2).toScenery) (legal_auto (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Production) (fun ρ =>
  Nonempty (Production.toProgram ρ.2).U) (Open z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.1) (@opened z ‹PrismAPI› ‹OffBook z›)) J) (Transfer.Prog.plot_read
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) × (Gal((Production.toProgram ρ.1.1.1.2).K/ℚ) → Matrix (Production.toProgram ρ.1.1.1.2).L (Production.toProgram ρ.1.1.1.2).L (Production.toProgram ρ.1.1.1.2).K))
  (fun ρ => Flyer (Production.toProgram ρ.1.1.1.1.2).toScenery) (fun ρ => Flyer.single (Production.toProgram ρ.1.1.1.1.2).toScenery ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) (fun ρ => Gal((Production.toProgram ρ.1.1.1.2).K/ℚ) → Matrix (Production.toProgram ρ.1.1.1.2).L (Production.toProgram ρ.1.1.1.2).L (Production.toProgram ρ.1.1.1.2).K)
  (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Production) × Stamp) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Production)
  (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.1) default) J) ‹Plot (α := fun i => Obj.El (fixed ℝ)) (S := internalSpace Dyn) x›) (legal_auto 0 J))
  (legal_auto 0 J)))) ‹Plot (α := fun i => Obj.El (fixed ℝ)) (S := internalSpace Dyn) x›) (legal_auto 0 J))
set_option maxRecDepth 100000 in
theorem legal_cardKey : Legal z.cardKey := by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1 qi2
                                                        let q6 := internalSpace Dyn
                                                        let q10 := fixed ℝ
                                                        let q19 := Col z
                                                        let q24 := tab z
                                                        let q26 := fun (ρ : PUnit.{1}) => Production
                                                        let q27 := fun (ρ : { ρ : Sigma q26 // Nonempty ρ.2.U }) => Flyer ρ.1.2.toScenery
                                                        let q28 := Transfer.Prog.push PUnit.{1} q26 (fixed Production) Transfer.Prog.empty z.p
                                                        have q29 := @opened _ qi1 qi2
                                                        let q74 := NF.rd (k z) / 2
                                                        have q84 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                        have q133 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q178 := Space.hom q6 (Space.hom q6 q6)
                                                        exact fun (q1 : Probe) => have q180 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Slot) (q5 : Plot q4) => have q177 := (fun (q7 : Probe) (q8 : Obj.El
                                                          (Arr q7.obj q2.obj)) (q9 : Obj.El q7.obj → Obj.El q10) (q11 : Plot q9) => have q175 := (fun (q12 : Probe) (q13 : Obj.El (Arr q12.obj q7.obj)) (q14 : Obj.El q12.obj → Obj.El q10)
                                                          (q15 : Plot q14) => have q173 := (fun (q16 : Probe) (q17 : Obj.El (Arr q16.obj q12.obj)) (q18 : Obj.El q16.obj → Obj.El q19) (q20 : Plot q18) =>
                                                          have q30 : (∀ (q21 : Obj.El q16.obj), @Transfer.Prog.Fits ((_ : (_ : Sigma q27) × ℝ) × ℝ) (fun ρ => ρ.1.1.1.1.2.U) (fun (ρ : (_ : (_ : Sigma q27) × ℝ) × ℝ) =>
                                                            @Program.index ρ.1.1.1.1.2.toProgram (Advert.index._proof_1 ρ) ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : Sigma q27) × ℝ) (fun (ρ : (_ : Sigma q27) × ℝ) => ℝ) q10
                                                            (Transfer.Prog.push (Sigma q27) (fun (ρ : Sigma q27) => ℝ) q10 (Transfer.Prog.push { ρ : Sigma q26 // Nonempty ρ.2.U } q27 (Adverts z) (Transfer.Prog.assumeProof (Sigma q26) (fun
                                                            (ρ : Sigma q26) => Nonempty ρ.2.U) (Open z) q28 q29) (card z (q4 (ieval q8 (ieval q13 (ieval q17 q21)))) (q9 (ieval q13 (ieval q17 q21))) (q14 (ieval q17 q21)) (q18 q21))) (q9
                                                            (ieval q13 (ieval q17 q21)) + q14 (ieval q17 q21) - Slot.mu (q4 (ieval q8 (ieval q13 (ieval q17 q21)))))) (Advert.fare (card z (q4 (ieval q8 (ieval q13 (ieval q17 q21)))) (q9
                                                            (ieval q13 (ieval q17 q21))) (q14 (ieval q17 q21)) (q18 q21)) q24)) (Tickets z)) := (fun (q21 : Obj.El q16.obj) => let q22 := (ieval q13 (ieval q17 q21) :); let q23 := (card z (q4
                                                          (ieval q8 q22)) (q9 q22) (q14 (ieval q17 q21)) (q18 q21) :); (Advert.index._proof_2 q23 (q9 q22 + q14 (ieval q17 q21) - Slot.mu (q4 (ieval q8 q22))) (Advert.fare q23 q24)
                                                          (@opened _ qi1 qi2) :) :); have q31 := (@legal_auto _ _ _ (@instAllLegalEl _) (Transfer.Prog.assumeProof (Sigma q26) (fun ρ => Nonempty ρ.2.U) (Open z) q28 q29) q16 :);
                                                          have q34 := (fun (q32 : Obj.El q16.obj) => card._proof_1 z (q4 (ieval q8 (ieval q13 (ieval q17 q32)))) (q9 (ieval q13 (ieval q17 q32))) (q14 (ieval q17 q32)) (q18 q32) :);
                                                          have q35 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q26)))) q28 q16 :); have q36 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q16) (plot_id q16) :);
                                                          have q37 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q16) q36 :); have q38 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q16) q37 :);
                                                          have q39 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q35 (Plot.app (Plot.asLegal q5 q16) q38) :); have q40 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q39 (Plot.app
                                                          (Plot.asLegal q11 q16) q37) :); have q41 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q40 (Plot.app (Plot.asLegal q15 q16) q36) :); have q42 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                          Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q41 q20 :); have q43 := (@Transfer.Prog.plot_push _ _ q27 _ _ (fun i => card z (q4 (ieval q8 (ieval q13
                                                          (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i)) q31 (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q42) :); have q46 := (fun (q44 : Obj.El q16.obj) =>
                                                          @instSubHy._proof_1 ℝ Real.instSub (q9 (ieval q13 (ieval q17 q44)) + q14 (ieval q17 q44)) (Slot.mu (q4 (ieval q8 (ieval q13 (ieval q17 q44))))) :); have q47 := (@legal_auto _ _ _
                                                          (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q16 :); have q50 := (fun (q48 : Obj.El q16.obj) => @instAddHy._proof_1 ℝ Real.instAdd (q9 (ieval q13 (ieval q17 q48))) (q14
                                                          (ieval q17 q48)) :); have q51 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q50 (@Transfer.Prog.plot_push q16 _ _ _ _ _ (@Transfer.Prog.plot_push q16 (PUnit.{1}) _ _ _ _ q47 (Plot.app
                                                          (Plot.asLegal q11 q16) q37)) (Plot.app (Plot.asLegal q15 q16) q36)) :); have q54 := (fun (q52 : Obj.El q16.obj) => @instMulHy._proof_1 ℝ Real.instMul (Slot.t (q4 (ieval q8 (ieval q13
                                                          (ieval q17 q52))))) (Slot.ell (q4 (ieval q8 (ieval q13 (ieval q17 q52))))) :); have q57 := (fun (q55 : Obj.El q16.obj) => Slot.t._proof_1 (q4 (ieval q8 (ieval q13
                                                          (ieval q17 q55)))) :); have q58 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q47 (Plot.app (Plot.asLegal q5 q16) q38) :); have q59 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _
                                                          (fun i => Slot.t (q4 (ieval q8 (ieval q13 (ieval q17 i))))) q47 (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 q58) :); have q62 := (fun (q60 : Obj.El q16.obj) => HB.ell._proof_1 (Slot.I
                                                          (q4 (ieval q8 (ieval q13 (ieval q17 q60))))) :); have q65 := (fun (q63 : Obj.El q16.obj) => Slot.I._proof_1 (q4 (ieval q8 (ieval q13 (ieval q17 q63)))) :);
                                                          have q66 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4 (ieval q8 (ieval q13 (ieval q17 i))))) q47 (@Transfer.Prog.plot_read _ _ _ _ _ _ q65 q58) :);
                                                          have q67 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.ell (q4 (ieval q8 (ieval q13 (ieval q17 i))))) q59 (@Transfer.Prog.plot_read _ _ _ _ _ _ q62 q66) :);
                                                          have q68 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.mu (q4 (ieval q8 (ieval q13 (ieval q17 i))))) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q47 q51)
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q54 q67) :); have q69 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q43 (@Transfer.Prog.plot_read _ _ _ _ _ _ q46 q68) :);
                                                          have q76 : (∀ (q70 : Obj.El q16.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
                                                            ℝ) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q10 Transfer.Prog.empty (q24 * Slot.nu (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q70)))) (q9 (ieval q13
                                                            (ieval q17 q70))) (q14 (ieval q17 q70)) (q18 q70))) + coeff z * Slot.self (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q70)))) (q9 (ieval q13 (ieval q17 q70))) (q14
                                                            (ieval q17 q70)) (q18 q70))))) (Slot.t (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q70)))) (q9 (ieval q13 (ieval q17 q70))) (q14 (ieval q17 q70)) (q18 q70))) * Slot.nu
                                                            (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q70)))) (q9 (ieval q13 (ieval q17 q70))) (q14 (ieval q17 q70)) (q18 q70))) * (Advert.factor (card z (q4 (ieval q8 (ieval q13
                                                            (ieval q17 q70)))) (q9 (ieval q13 (ieval q17 q70))) (q14 (ieval q17 q70)) (q18 q70)) * q74))) q10) := (fun (q70 : Obj.El q16.obj) => let q71 := (card z (q4 (ieval q8 (ieval q13
                                                          (ieval q17 q70)))) (q9 (ieval q13 (ieval q17 q70))) (q14 (ieval q17 q70)) (q18 q70) :); let q72 := (Advert.s q71 :); let q73 := (Slot.nu q72 :); (@instAddHy._proof_1 ℝ Real.instAdd
                                                          (q24 * q73 + coeff z * Slot.self q72) (Slot.t q72 * q73 * (Advert.factor q71 * q74)) :) :);
                                                          have q80 : (∀ (q77 : Obj.El q16.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
                                                            ℝ) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q10 Transfer.Prog.empty (q24 * Slot.nu (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q77)))) (q9 (ieval q13
                                                            (ieval q17 q77))) (q14 (ieval q17 q77)) (q18 q77))))) (coeff z * Slot.self (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q77)))) (q9 (ieval q13 (ieval q17 q77))) (q14
                                                            (ieval q17 q77)) (q18 q77))))) q10) := (fun (q77 : Obj.El q16.obj) => let q78 := (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q77)))) (q9 (ieval q13 (ieval q17 q77))) (q14
                                                          (ieval q17 q77)) (q18 q77)) :); (@instAddHy._proof_1 ℝ Real.instAdd (q24 * Slot.nu q78) (coeff z * Slot.self q78) :) :); have q83 := (fun (q81 : Obj.El q16.obj) =>
                                                          @instMulHy._proof_1 ℝ Real.instMul q24 (Slot.nu (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q81)))) (q9 (ieval q13 (ieval q17 q81))) (q14 (ieval q17 q81)) (q18 q81)))) :);
                                                          have q85 := (@legal_auto _ _ _ q84 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q10 Transfer.Prog.empty q24) q16 :);
                                                          have q89 : (∀ (q86 : Obj.El q16.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
                                                            ℝ) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q10 Transfer.Prog.empty (Slot.t (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q86)))) (q9 (ieval q13 (ieval q17 q86)))
                                                            (q14 (ieval q17 q86)) (q18 q86))))) ((Slot.a (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q86)))) (q9 (ieval q13 (ieval q17 q86))) (q14 (ieval q17 q86))
                                                            (q18 q86))))⁻¹ - (Slot.b (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q86)))) (q9 (ieval q13 (ieval q17 q86))) (q14 (ieval q17 q86)) (q18 q86))))⁻¹)) q10) := (fun
                                                          (q86 : Obj.El q16.obj) => let q87 := (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q86)))) (q9 (ieval q13 (ieval q17 q86))) (q14 (ieval q17 q86)) (q18 q86)) :);
                                                          (@instMulHy._proof_1 ℝ Real.instMul (Slot.t q87) ((Slot.a q87)⁻¹ - (Slot.b q87)⁻¹) :) :); have q92 := (fun (q90 : Obj.El q16.obj) => Slot.t._proof_1 (Advert.s (card z (q4 (ieval q8
                                                          (ieval q13 (ieval q17 q90)))) (q9 (ieval q13 (ieval q17 q90))) (q14 (ieval q17 q90)) (q18 q90))) :); have q95 := (fun (q93 : Obj.El q16.obj) => @Advert.s._proof_1 z (card z (q4
                                                          (ieval q8 (ieval q13 (ieval q17 q93)))) (q9 (ieval q13 (ieval q17 q93))) (q14 (ieval q17 q93)) (q18 q93)) :); have q96 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q95
                                                          (@Transfer.Prog.plot_push q16 _ _ _ _ _ q35 (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q42)) :); have q97 := (@Transfer.Prog.plot_push _ _ (fun ρ => Stamp) _ _ (fun i => Advert.s
                                                          (card z (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i))) q47 q96 :); have q98 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _
                                                          (fun i => Slot.t (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i)))) q47
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q92 q97) :); have q102 : (∀ (q99 : Obj.El q16.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2)
                                                                                                               (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q10 Transfer.Prog.empty
                                                                                                               (Slot.a (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q99)))) (q9 (ieval q13 (ieval q17 q99))) (q14 (ieval q17 q99))
                                                                                                               (q18 q99))))⁻¹) (Slot.b (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q99)))) (q9 (ieval q13 (ieval q17 q99))) (q14
                                                                                                               (ieval q17 q99)) (q18 q99))))⁻¹) q10) := (fun (q99 : Obj.El q16.obj) => let q100 := (Advert.s (card z (q4 (ieval q8 (ieval q13
                                                          (ieval q17 q99)))) (q9 (ieval q13 (ieval q17 q99))) (q14 (ieval q17 q99)) (q18 q99)) :); (@instSubHy._proof_1 ℝ Real.instSub ((Slot.a q100)⁻¹) ((Slot.b q100)⁻¹) :) :);
                                                          have q105 := (fun (q103 : Obj.El q16.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.a (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q103)))) (q9 (ieval q13
                                                          (ieval q17 q103))) (q14 (ieval q17 q103)) (q18 q103)))) :); have q108 := (fun (q106 : Obj.El q16.obj) => HB.a._proof_1 (Slot.I (Advert.s (card z (q4 (ieval q8 (ieval q13
                                                          (ieval q17 q106)))) (q9 (ieval q13 (ieval q17 q106))) (q14 (ieval q17 q106)) (q18 q106)))) :); have q111 := (fun (q109 : Obj.El q16.obj) => Slot.I._proof_1 (Advert.s (card z (q4
                                                          (ieval q8 (ieval q13 (ieval q17 q109)))) (q9 (ieval q13 (ieval q17 q109))) (q14 (ieval q17 q109)) (q18 q109))) :); have q112 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _
                                                          (fun i => Slot.I (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i)))) q47
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q111 q97) :); have q113 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a (Advert.s (card z (q4 (ieval q8 (ieval q13
                                                          (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i)))) q47 (@Transfer.Prog.plot_read _ _ _ _ _ _ q108 q112) :); have q114 := (Transfer.Prog.plot_push _
                                                          (fun ρ => ℝ) q47 (@Transfer.Prog.plot_read _ _ _ _ _ _ q105 q113) :); have q117 := (fun (q115 : Obj.El q16.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.b (Advert.s (card z (q4
                                                          (ieval q8 (ieval q13 (ieval q17 q115)))) (q9 (ieval q13 (ieval q17 q115))) (q14 (ieval q17 q115)) (q18 q115)))) :); have q120 := (fun (q118 : Obj.El q16.obj) => HB.b._proof_1 (Slot.I
                                                          (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q118)))) (q9 (ieval q13 (ieval q17 q118))) (q14 (ieval q17 q118)) (q18 q118)))) :); have q121 := (@Transfer.Prog.plot_push _ _
                                                          (fun ρ => ℝ) _ _ (fun i => Slot.b (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i)))) q47
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q120 q112) :); have q122 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q114 (@Transfer.Prog.plot_read _ _ _ _ _ _ q117 q121) :);
                                                          have q123 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q98 (@Transfer.Prog.plot_read _ _ _ _ _ _ q102 q122) :); have q124 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i =>
                                                          Slot.nu (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i)))) q85
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q89 q123) :); have q125 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q47 (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 q124) :); have q128 := (fun
                                                          (q126 : Obj.El q16.obj) => @instMulHy._proof_1 ℝ Real.instMul (coeff z) (Slot.self (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q126)))) (q9 (ieval q13 (ieval q17 q126)))
                                                          (q14 (ieval q17 q126)) (q18 q126)))) :); have q129 := (@legal_auto _ _ _ q84 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q10 Transfer.Prog.empty (coeff z)) q16 :);
                                                          have q134 : (∀ (q130 : Obj.El q16.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
                                                            ℝ) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q10 Transfer.Prog.empty (Slot.t (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q130)))) (q9 (ieval q13 (ieval q17 q130)))
                                                            (q14 (ieval q17 q130)) (q18 q130))) * Slot.nu (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q130)))) (q9 (ieval q13 (ieval q17 q130))) (q14 (ieval q17 q130)) (q18 q130)))))
                                                            (hlog (2 / Slot.ell (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q130)))) (q9 (ieval q13 (ieval q17 q130))) (q14 (ieval q17 q130)) (q18 q130)))))) q10) := (fun
                                                          (q130 : Obj.El q16.obj) => let q131 := (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q130)))) (q9 (ieval q13 (ieval q17 q130))) (q14 (ieval q17 q130)) (q18 q130)) :);
                                                          (@instMulHy._proof_1 ℝ Real.instMul (Slot.t q131 * Slot.nu q131) (hlog (2 / Slot.ell q131)) :) :);
                                                          have q138 : (∀ (q135 : Obj.El q16.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
                                                            ℝ) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q10 Transfer.Prog.empty (Slot.t (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q135)))) (q9 (ieval q13 (ieval q17 q135)))
                                                            (q14 (ieval q17 q135)) (q18 q135))))) (Slot.nu (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q135)))) (q9 (ieval q13 (ieval q17 q135))) (q14 (ieval q17 q135))
                                                            (q18 q135))))) q10) := (fun (q135 : Obj.El q16.obj) => let q136 := (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q135)))) (q9 (ieval q13 (ieval q17 q135))) (q14
                                                          (ieval q17 q135)) (q18 q135)) :); (@instMulHy._proof_1 ℝ Real.instMul (Slot.t q136) (Slot.nu q136) :) :); have q139 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q138
                                                          (@Transfer.Prog.plot_push q16 _ _ _ _ _ q98 (@Transfer.Prog.plot_read _ _ _ _ _ _ q89 q123)) :); have q142 := (fun (q140 : Obj.El q16.obj) => hlog._proof_1 (2 / Slot.ell (Advert.s
                                                          (card z (q4 (ieval q8 (ieval q13 (ieval q17 q140)))) (q9 (ieval q13 (ieval q17 q140))) (q14 (ieval q17 q140)) (q18 q140)))) :); have q145 := (fun (q143 : Obj.El q16.obj) =>
                                                          @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 2 (Slot.ell (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q143)))) (q9 (ieval q13 (ieval q17 q143))) (q14 (ieval q17 q143))
                                                          (q18 q143)))) :); have q146 := (@legal_auto _ _ _ q84 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q10 Transfer.Prog.empty 2) q16 :); have q149 := (fun (q147 : Obj.El q16.obj) =>
                                                          HB.ell._proof_1 (Slot.I (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q147)))) (q9 (ieval q13 (ieval q17 q147))) (q14 (ieval q17 q147)) (q18 q147)))) :);
                                                          have q150 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.ell (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i))) (q14
                                                          (ieval q17 i)) (q18 i)))) q146 (@Transfer.Prog.plot_read _ _ _ _ _ _ q149 q112) :); have q151 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q47
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q145 q150) :); have q152 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hlog (2 / Slot.ell (Advert.s (card z (q4 (ieval q8
                                                          (ieval q13 (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i))))) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q47 q139)
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q142 q151) :); have q153 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.self (Advert.s (card z (q4 (ieval q8 (ieval q13
                                                          (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i)))) q129 (@Transfer.Prog.plot_read _ _ _ _ _ _ q134 q152) :); have q154 := (Transfer.Prog.plot_push _
                                                          (fun ρ => ℝ) q125 (@Transfer.Prog.plot_read _ _ _ _ _ _ q128 q153) :); have q155 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q47 (@Transfer.Prog.plot_read _ _ _ _ _ _ q80 q154) :);
                                                          have q160 : (∀ (q156 : Obj.El q16.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
                                                            ℝ) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q10 Transfer.Prog.empty (Slot.t (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q156)))) (q9 (ieval q13 (ieval q17 q156)))
                                                            (q14 (ieval q17 q156)) (q18 q156))) * Slot.nu (Advert.s (card z (q4 (ieval q8 (ieval q13 (ieval q17 q156)))) (q9 (ieval q13 (ieval q17 q156))) (q14 (ieval q17 q156)) (q18 q156)))))
                                                            (Advert.factor (card z (q4 (ieval q8 (ieval q13 (ieval q17 q156)))) (q9 (ieval q13 (ieval q17 q156))) (q14 (ieval q17 q156)) (q18 q156)) * q74)) q10) := (fun
                                                          (q156 : Obj.El q16.obj) => let q157 := (card z (q4 (ieval q8 (ieval q13 (ieval q17 q156)))) (q9 (ieval q13 (ieval q17 q156))) (q14 (ieval q17 q156)) (q18 q156) :);
                                                          let q158 := (Advert.s q157 :); (@instMulHy._proof_1 ℝ Real.instMul (Slot.t q158 * Slot.nu q158) (Advert.factor q157 * q74) :) :); have q163 := (fun (q161 : Obj.El q16.obj) =>
                                                          @instMulHy._proof_1 ℝ Real.instMul (Advert.factor (card z (q4 (ieval q8 (ieval q13 (ieval q17 q161)))) (q9 (ieval q13 (ieval q17 q161))) (q14 (ieval q17 q161)) (q18 q161))) q74 :);
                                                          have q166 := (fun (q164 : Obj.El q16.obj) => @Advert.factor._proof_1 z (card z (q4 (ieval q8 (ieval q13 (ieval q17 q164)))) (q9 (ieval q13 (ieval q17 q164))) (q14 (ieval q17 q164))
                                                          (q18 q164)) :); have q167 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q166 (@Transfer.Prog.plot_push q16 _ _ _ _ _ q35 (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q42)) :);
                                                          have q168 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Advert.factor (card z (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i))) (q14
                                                          (ieval q17 i)) (q18 i))) q47 q167 :); have q169 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q168 (@legal_auto _ _ _ (instAllLegalEl q10) q74 q16) :);
                                                          have q170 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q47 q139) (@Transfer.Prog.plot_read _ _ _ _ _ _ q163 q169) :);
                                                          have q171 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q155 (@Transfer.Prog.plot_read _ _ _ _ _ _ q160 q170) :); have q172 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i =>
                                                          Advert.fare (card z (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i)) q24) q69 (@Transfer.Prog.plot_read _ _ _ _ _ _ q76 q171) :);
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q172 :) :); (@plot_fun q12 (fun i => Obj.El q19) (fun i x => Ticket z) q6 q6 (fun i => instLawElInternalSpaceDyn q19) (fun i x =>
                                                          instLawElInternalSpaceDyn (Tickets z)) (fun i A => have f := card z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) (q14 i) A; Advert.look f (q9 (ieval q13 i) + q14 i - Slot.mu (q4
                                                          (ieval q8 (ieval q13 i)))) (Advert.fare f q24)) q173 :) :); (@plot_fun q7 (fun i => Obj.El q10) (fun i x => Obj.El q19 → Ticket z) q6 (Space.hom q6 q6) (fun i =>
                                                          instLawElInternalSpaceDyn q10) (fun i x => instLawForallHom) (fun i y A => have f := card z (q4 (ieval q8 i)) (q9 i) y A; Advert.look f (q9 i + y - Slot.mu (q4 (ieval q8 i)))
                                                          (Advert.fare f q24)) q175 :) :); (@plot_fun q2 (fun i => Obj.El q10) (fun i x => Obj.El q10 → Obj.El q19 → Ticket z) q6 q178 (fun i => instLawElInternalSpaceDyn q10) (fun i x =>
                                                          instLawForallHom) (fun i x y A => have f := card z (q4 i) x y A; Advert.look f (x + y - Slot.mu (q4 i)) (Advert.fare f q24)) q177 :) :);
                                                          (@plot_fun q1 (fun i => Slot) (fun i x => Obj.El q10 → Obj.El q10 → Obj.El q19 → Ticket z) q6 (Space.hom q6 q178) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x =>
                                                             instLawForallHom) (fun i s x y A => have f := card z s x y A; Advert.look f (x + y - Slot.mu s) (Advert.fare f q24)) q180 :))
set_option maxRecDepth 100000 in
theorem legal_cartKey : Legal z.cartKey := by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1 qi2
                                                        let q6 := internalSpace Dyn
                                                        let q10 := high z
                                                        let q11 := Params.Cart q10
                                                        let q16 := fun (ρ : PUnit.{1}) => Production
                                                        let q17 := Transfer.Prog.push PUnit.{1} q16 (fixed Production) Transfer.Prog.empty z.p
                                                        have q18 := @opened _ qi1 qi2
                                                        let q27 := fun (ρ : (_ : (_ : Sigma q16) × QuoteData) × ℕ) => Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K
                                                        let q30 := fun (ρ : { ρ : Sigma q16 // Nonempty ρ.2.U }) => Flyer ρ.1.2.toScenery
                                                        let q74 := q10.K0 / 100000000
                                                        have q121 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                        exact fun (q1 : Probe) => have q148 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Quote) (q5 : Plot q4) => have q146 := (fun (q7 : Probe) (q8 : Obj.El
                                                          (Arr q7.obj q2.obj)) (q9 : Obj.El q7.obj → Obj.El q11) (q12 : Plot q9) => have q15 := (fun (q13 : Obj.El q7.obj) => Advert.index._proof_2 (cart z (q4 (ieval q8 q13)) (q9 q13))
                                                          (Advert.earn (cart z (q4 (ieval q8 q13)) (q9 q13))) (Params.cashBound q10 (q4 (ieval q8 q13))) (@opened _ qi1 qi2) :); have q19 := (@legal_auto _ _ _ (@instAllLegalEl _)
                                                          (Transfer.Prog.assumeProof (Sigma q16) (fun ρ => Nonempty ρ.2.U) (Open z) q17 q18) q7 :); have q21 := (fun (q20 : Obj.El q7.obj) => cart._proof_2 z (q4 (ieval q8 q20)) (q9 q20) :);
                                                          have q23 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q16)))) q17 q7 :); have q24 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :);
                                                          have q25 := (Transfer.Prog.plot_push _ (fun ρ => QuoteData) q23 (Plot.app (Plot.asLegal q5 q7) q24) :); have q26 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) (EjN 14) q7 :);
                                                          have q28 := (Transfer.Prog.plot_push _ q27 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q25 q26) q12 :); have q29 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ =>
                                                          ρ.1.1.1.2.pad = ρ.1.2) _ _ (fun (q22 : Obj.El q7.obj) => OAI.NumberTheory.EllipticRank.Casting.Playhouse.ticketNo._proof_3 z) q28 :);
                                                          have q31 := (@Transfer.Prog.plot_push _ _ q30 _ _ (fun i => cart z (q4 (ieval q8 i)) (q9 i)) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q29) :);
                                                          have q35 : (∀ (q32 : Obj.El q7.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                                            (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (Advert.total (cart z (q4 (ieval q8 q32)) (q9 q32)) + Advert.y (cart z (q4 (ieval q8 q32))
                                                            (q9 q32)))) (Slot.mu (Advert.s (cart z (q4 (ieval q8 q32)) (q9 q32))))) (fixed ℝ)) := (fun (q32 : Obj.El q7.obj) => let q33 := (cart z (q4 (ieval q8 q32)) (q9 q32) :);
                                                          (@instSubHy._proof_1 ℝ Real.instSub (Advert.total q33 + Advert.y q33) (Slot.mu (Advert.s q33)) :) :); have q36 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                          (Option Unit))) Transfer.Prog.empty q7 :); have q39 := (fun (q37 : Obj.El q7.obj) => @instAddHy._proof_1 ℝ Real.instAdd (Advert.total (cart z (q4 (ieval q8 q37)) (q9 q37))) (Advert.y
                                                          (cart z (q4 (ieval q8 q37)) (q9 q37))) :); have q42 := (fun (q40 : Obj.El q7.obj) => @Advert.total._proof_1 z (cart z (q4 (ieval q8 q40)) (q9 q40)) :);
                                                          have q43 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 (@Transfer.Prog.plot_push q7 _ _ _ _ _ q23 (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q29)) :);
                                                          have q44 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Advert.total (cart z (q4 (ieval q8 i)) (q9 i))) q36 q43 :); have q47 := (fun (q45 : Obj.El q7.obj) =>
                                                          @Advert.y._proof_1 z (cart z (q4 (ieval q8 q45)) (q9 q45)) :); have q48 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 (@Transfer.Prog.plot_push q7 _ _ _ _ _ q23
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q29)) :); have q49 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Advert.y (cart z (q4 (ieval q8 i)) (q9 i))) q44 q48 :);
                                                          have q50 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q49) :); have q53 := (fun (q51 : Obj.El q7.obj) =>
                                                          @instMulHy._proof_1 ℝ Real.instMul (Slot.t (Advert.s (cart z (q4 (ieval q8 q51)) (q9 q51)))) (Slot.ell (Advert.s (cart z (q4 (ieval q8 q51)) (q9 q51)))) :); have q56 := (fun
                                                          (q54 : Obj.El q7.obj) => Slot.t._proof_1 (Advert.s (cart z (q4 (ieval q8 q54)) (q9 q54))) :); have q59 := (fun (q57 : Obj.El q7.obj) => @Advert.s._proof_1 z (cart z (q4
                                                          (ieval q8 q57)) (q9 q57)) :); have q60 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 (@Transfer.Prog.plot_push q7 _ _ _ _ _ q23 (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q29)) :);
                                                          have q61 := (@Transfer.Prog.plot_push _ _ (fun ρ => Stamp) _ _ (fun i => Advert.s (cart z (q4 (ieval q8 i)) (q9 i))) q36 q60 :); have q62 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                          ℝ) _ _ (fun i => Slot.t (Advert.s (cart z (q4 (ieval q8 i)) (q9 i)))) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q61) :); have q65 := (fun (q63 : Obj.El q7.obj) => HB.ell._proof_1
                                                          (Slot.I (Advert.s (cart z (q4 (ieval q8 q63)) (q9 q63)))) :); have q68 := (fun (q66 : Obj.El q7.obj) => Slot.I._proof_1 (Advert.s (cart z (q4 (ieval q8 q66)) (q9 q66))) :);
                                                          have q69 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (Advert.s (cart z (q4 (ieval q8 i)) (q9 i)))) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q68 q61) :);
                                                          have q70 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.ell (Advert.s (cart z (q4 (ieval q8 i)) (q9 i)))) q62 (@Transfer.Prog.plot_read _ _ _ _ _ _ q65 q69) :);
                                                          have q71 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.mu (Advert.s (cart z (q4 (ieval q8 i)) (q9 i)))) q50 (@Transfer.Prog.plot_read _ _ _ _ _ _ q53 q70) :);
                                                          have q72 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Advert.earn (cart z (q4 (ieval q8 i)) (q9 i))) q31 (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q71) :);
                                                          have q76 := (fun (q73 : Obj.El q7.obj) => @instAddHy._proof_1 ℝ Real.instAdd (Quote.y (q4 (ieval q8 q73)) * Slot.nu (Quote.s (q4 (ieval q8 q73)))) (q74 * Slot.self (Quote.s (q4
                                                          (ieval q8 q73)))) :); have q79 := (fun (q77 : Obj.El q7.obj) => @instMulHy._proof_1 ℝ Real.instMul (Quote.y (q4 (ieval q8 q77))) (Slot.nu (Quote.s (q4 (ieval q8 q77)))) :);
                                                          have q81 := (fun (q80 : Obj.El q7.obj) => Quote.y._proof_1 (q4 (ieval q8 q80)) :); have q82 := (Transfer.Prog.plot_push _ (fun ρ => QuoteData) q36 (Plot.app
                                                          (Plot.asLegal q5 q7) q24) :); have q83 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Quote.y (q4 (ieval q8 i))) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q81 q82) :);
                                                          have q86 := (fun (q84 : Obj.El q7.obj) => @instMulHy._proof_1 ℝ Real.instMul (Slot.t (Quote.s (q4 (ieval q8 q84)))) ((Slot.a (Quote.s (q4 (ieval q8 q84))))⁻¹ - (Slot.b (Quote.s (q4
                                                          (ieval q8 q84))))⁻¹) :); have q88 := (fun (q87 : Obj.El q7.obj) => Slot.t._proof_1 (Quote.s (q4 (ieval q8 q87))) :); have q90 := (fun (q89 : Obj.El q7.obj) => Quote.s._proof_1 (q4
                                                          (ieval q8 q89)) :); have q91 := (@Transfer.Prog.plot_push _ _ (fun ρ => Stamp) _ _ (fun i => Quote.s (q4 (ieval q8 i))) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q90 q82) :);
                                                          have q92 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (Quote.s (q4 (ieval q8 i)))) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q88 q91) :); have q95 := (fun
                                                          (q93 : Obj.El q7.obj) => @instSubHy._proof_1 ℝ Real.instSub ((Slot.a (Quote.s (q4 (ieval q8 q93))))⁻¹) ((Slot.b (Quote.s (q4 (ieval q8 q93))))⁻¹) :); have q98 := (fun
                                                          (q96 : Obj.El q7.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.a (Quote.s (q4 (ieval q8 q96)))) :); have q101 := (fun (q99 : Obj.El q7.obj) => HB.a._proof_1 (Slot.I (Quote.s (q4
                                                          (ieval q8 q99)))) :); have q103 := (fun (q102 : Obj.El q7.obj) => Slot.I._proof_1 (Quote.s (q4 (ieval q8 q102))) :); have q104 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _
                                                          (fun i => Slot.I (Quote.s (q4 (ieval q8 i)))) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q103 q91) :); have q105 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a
                                                          (Quote.s (q4 (ieval q8 i)))) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q101 q104) :); have q106 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q36
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q98 q105) :); have q109 := (fun (q107 : Obj.El q7.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.b (Quote.s (q4 (ieval q8 q107)))) :);
                                                          have q112 := (fun (q110 : Obj.El q7.obj) => HB.b._proof_1 (Slot.I (Quote.s (q4 (ieval q8 q110)))) :); have q113 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b
                                                          (Quote.s (q4 (ieval q8 i)))) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q112 q104) :); have q114 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q106
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q109 q113) :); have q115 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q92 (@Transfer.Prog.plot_read _ _ _ _ _ _ q95 q114) :);
                                                          have q116 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.nu (Quote.s (q4 (ieval q8 i)))) q83 (@Transfer.Prog.plot_read _ _ _ _ _ _ q86 q115) :);
                                                          have q117 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q116) :); have q120 := (fun (q118 : Obj.El q7.obj) =>
                                                          @instMulHy._proof_1 ℝ Real.instMul q74 (Slot.self (Quote.s (q4 (ieval q8 q118)))) :); have q122 := (@legal_auto _ _ _ q121 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ)
                                                          (fixed ℝ) Transfer.Prog.empty q74) q7 :); have q125 := (fun (q123 : Obj.El q7.obj) => @instMulHy._proof_1 ℝ Real.instMul (Slot.t (Quote.s (q4 (ieval q8 q123))) * Slot.nu (Quote.s (q4
                                                          (ieval q8 q123)))) (hlog (2 / Slot.ell (Quote.s (q4 (ieval q8 q123))))) :); have q128 := (fun (q126 : Obj.El q7.obj) => @instMulHy._proof_1 ℝ Real.instMul (Slot.t (Quote.s (q4
                                                          (ieval q8 q126)))) (Slot.nu (Quote.s (q4 (ieval q8 q126)))) :); have q129 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q128 (@Transfer.Prog.plot_push q7 _ _ _ _ _ q92
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q86 q115)) :); have q132 := (fun (q130 : Obj.El q7.obj) => hlog._proof_1 (2 / Slot.ell (Quote.s (q4 (ieval q8 q130)))) :); have q135 := (fun
                                                          (q133 : Obj.El q7.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 2 (Slot.ell (Quote.s (q4 (ieval q8 q133)))) :); have q136 := (@legal_auto _ _ _ q121
                                                          (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty 2) q7 :); have q139 := (fun (q137 : Obj.El q7.obj) => HB.ell._proof_1 (Slot.I (Quote.s (q4
                                                          (ieval q8 q137)))) :); have q140 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.ell (Quote.s (q4 (ieval q8 i)))) q136
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q139 q104) :); have q141 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q135 q140) :);
                                                          have q142 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hlog (2 / Slot.ell (Quote.s (q4 (ieval q8 i))))) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q36 q129)
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q132 q141) :); have q143 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.self (Quote.s (q4 (ieval q8 i)))) q122
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q125 q142) :); have q144 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q117 (@Transfer.Prog.plot_read _ _ _ _ _ _ q120 q143) :);
                                                          have q145 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Params.cashBound q10 (q4 (ieval q8 i))) q72 (@Transfer.Prog.plot_read _ _ _ _ _ _ q76 q144) :);
                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q145 :) :); (@plot_fun q2 (fun i => Obj.El q11) (fun i x => Ticket z) q6 q6 (fun i => instLawElInternalSpaceDyn q11) (fun i x =>
                                                          instLawElInternalSpaceDyn (Tickets z)) (fun i a => Advert.look (cart z (q4 i) a) (Advert.earn (cart z (q4 i) a)) (Params.cashBound q10 (q4 i))) q146 :) :);
                                                          (@plot_fun q1 (fun i => Quote) (fun i x => Obj.El q11 → Ticket z) q6 (Space.hom q6 q6) (fun i => instLawElInternalSpaceDyn (fixed QuoteData)) (fun i x => instLawForallHom)
                                                             (fun i c a => Advert.look (cart z c a) (Advert.earn (cart z c a)) (Params.cashBound q10 c)) q148 :))

theorem cube_keeps (v : View) {x} (hx : z.Size x) :
    (z.cube x).Keeps v (z.cubeKey x) x 0 :=
  (z.cube_stock hx).keeps v

theorem card_keeps (v : View) {s x y A} (hs : z.Spot s) (hx : z.Size x) (hy : z.Size y)
    (hA : z.Handy A) :
    (z.card s x y A).Keeps v (z.cardKey s x y A)
      (x+y-s.mu) ((z.card s x y A).fare z.tab) :=
  (z.card_stock hs hx hy hA).keeps v

theorem cart_keeps (sale : z.NilSale) (v : View)
    {c a} (hc : (z.raw v).Client c) (ha : (z.raw v).Filled c a) :
    (z.cart c a).Keeps v (z.cartKey c a) (z.cart c a).earn (z.high.cashBound c) :=
  (cart_stock sale hc ha).keeps v

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
