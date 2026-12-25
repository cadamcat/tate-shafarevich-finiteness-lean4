-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.FrontDesk
public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Listing

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Playhouse
variable (z : Playhouse)

/-- The menu is nonempty. -/
def Open := Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty (delta% ρ.2).U) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))

/-- Ticket indices: each specifies a mask key. -/
def Tickets : Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => (delta% ρ.2).U) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))

abbrev Ticket := z.Tickets.El

def rate (k : z.Ticket) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × (delta% ρ.2).U) (fun ρ => ℝ) (fun ρ => ((delta% (delta% ρ.1).2).item (delta% ρ.2)).e) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
  (delta% ρ.2).U) (Tickets z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) k) (fixed ℝ) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                       (q4.run i)).U) (q6 : Rep q4.stage k q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                       (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.U) (Tickets z) _ k _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (ρ.1.2.item ρ.2).e) _
                                       (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (Tickets z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                       (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q12 :)
                                     exact Transfer.doneClose _ _ q14))
def fee (k : z.Ticket) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × (delta% ρ.2).U) (fun ρ => ℝ) (fun ρ => ((delta% (delta% ρ.1).2).item (delta% ρ.2)).h) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
  (delta% ρ.2).U) (Tickets z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) k) (fixed ℝ) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                      (q4.run i)).U) (q6 : Rep q4.stage k q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                      (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.U) (Tickets z) _ k _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (ρ.1.2.item ρ.2).h) _ (fixed ℝ) _ q8
                                      (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (Tickets z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                      (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q12 :)
                                    exact Transfer.doneClose _ _ q14))
def rods : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => Scenery.rods (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))
  (fixed ℝ) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Scenery.rods ρ.2.toScenery) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                      exact Transfer.doneClose _ _ q8))
def rent : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => Scenery.rent (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))
  (fixed ℝ) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Scenery.rent ρ.2.toScenery) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                      exact Transfer.doneClose _ _ q8))
def par : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => Scenery.par (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) (fixed ℝ)
  (by
                    (set_option backward.isDefEq.respectTransparency false in
                     have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Scenery.par ρ.2.toScenery) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                     exact Transfer.doneClose _ _ q8))
def coeff : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => Scenery.coeff (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))
  (fixed ℝ) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Scenery.coeff ρ.2.toScenery) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                       exact Transfer.doneClose _ _ q8))

end Playhouse

namespace Advert
variable {z : Playhouse} (f : Advert z)

/-- Sticker guarantee. -/
def Print (k : z.Ticket) :=
  Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) × (delta% (delta% ρ.1).2).U) (fun ρ => Flyer.Print (delta% (delta% ρ.1).2) ((delta% (delta% (delta% ρ.1).1).2).item (delta% ρ.2)).sku
    (Scenery.tix (delta% (delta% (delta% ρ.1).1).2).toScenery)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => (delta% (delta% ρ.1).2).U) (Playhouse.Tickets z) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) k)

def index (e h : ℝˢ) (start : z.Open) : z.Ticket :=
  @Transfer.Prog.read ((_ : (_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty (delta% ρ.2).U }) × Flyer (delta% (delta% ρ.1).2).toScenery) × ℝ) × ℝ) (fun ρ => (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).U) (fun
    (ρ : (_ : (_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty (delta% ρ.2).U }) × Flyer (delta% (delta% ρ.1).2).toScenery) × ℝ) × ℝ) => @Program.index (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).toProgram
    (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : PUnit.{1}) × Production) (fun ρ =>
         Nonempty ρ.2.U) hpb0.fst.fst.fst))) : ∀ (ρ : (_ : (_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty (delta% ρ.2).U }) × Flyer (delta% (delta% ρ.1).2).toScenery) × ℝ) × ℝ), Nonempty (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).U) ρ) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty (delta% ρ.2).U }) × Flyer (delta% (delta% ρ.1).2).toScenery) × ℝ) (fun (ρ : (_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty (delta% ρ.2).U }) × Flyer (delta% (delta% ρ.1).2).toScenery) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty (delta% ρ.2).U }) × Flyer (delta% (delta% ρ.1).2).toScenery) (fun (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty (delta% ρ.2).U }) × Flyer (delta% (delta% ρ.1).2).toScenery) => ℝ) (fixed ℝ) (Transfer.Prog.push { ρ : (_ : PUnit.{1}) × Production // Nonempty (delta% ρ.2).U } (fun (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty (delta% ρ.2).U }) => Flyer (delta% (delta% ρ.1).2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Nonempty (delta% ρ.2).U) (Playhouse.Open z) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) start) f) e) h) (Playhouse.Tickets z) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q27 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i)).U) =>
         have q25 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run (q6.run i))).toScenery) (q8 : Rep q6.stage f q7) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _
         (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q15 := (@Transfer.Prog.models_assumeProof q6.stage ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) _
         (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) start (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run i))⟩) (fun (q13 : ShelfModel.Sample) => q5 (q6.run q13)) q14 :);
         have q16 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.1.2.toScenery) (Playhouse.Adverts z) _ f _ q7 q15 q8 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.U) _ _ q14 :); have q23 := (fun
         (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q6.stage e q9) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ q9 q16 q10 :); have q21 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q6.stage h q11) =>
         have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ h _ q11 q17 q12 :); have q20 := (@Transfer.Prog.fits q6.stage
         ((_ : (_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) × ℝ) × ℝ) (fun ρ => ρ.1.1.1.1.2.U) (fun
         (ρ : (_ : (_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) × ℝ) × ℝ) => @Program.index ρ.1.1.1.1.2.toProgram ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
         ((_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) × ℝ) (fun (ρ : (_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) × ℝ) => ℝ) (fixed ℝ)
         (Transfer.Prog.push ((ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) (fun (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) => ℝ) (fixed ℝ)
         (Transfer.Prog.push { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U } (fun (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) => Flyer ρ.1.2.toScenery) (Playhouse.Adverts z) (Transfer.Prog.assumeProof
         ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Nonempty ρ.2.U) (Playhouse.Open z) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
         (fixed Production) Transfer.Prog.empty z.p) start) f) e) h) (Playhouse.Tickets z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run i))⟩, q5 (q6.run i)⟩, q7 i⟩, q9 i⟩, q11 i⟩) q18 q19 :); (Transfer.doneBase q6.stage _ q20 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℝ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℝ) q23 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.p q2 q3 q4))) q25 :) :); (Transfer.dischargeProof _ _ _ start _
         (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q29 :)
       exact Transfer.doneClose _ _ q31))

/-- In stock at requested benchmarks, by minimax regret indexing. -/
def Stock (e h : ℝˢ) :=
  ∃ start,
    f.Print (f.index e h start) ∧
    e ≤ₐ[Ceiling.v] z.rate (f.index e h start) ∧
    z.fee (f.index e h start) ≤ₐ[Ceiling.v] h

def Backed (r p : ℝˢ) :=
  Transfer.Prog.readProp ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) × ℝ) × ℝ) (fun ρ => Flyer.Backed (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((_ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) r) p)

variable [z.OffBook] {f}

set_option maxHeartbeats 4000000 in
/-- Sufficient to show an actual supply attaining the benchmarks
(after unit conversion and negligible errors). -/
theorem stock (fit : f.Fit) {e h r p : ℝˢ} (s : f.Backed r p)
    (me : Ceiling.Mod e) (mh : Ceiling.Mod h)
    (er : e ≤ₐ[Ceiling.v] r / z.par) (ph : p / z.rent ≤ₐ[Ceiling.v] h) :
    f.Stock e h := by
  let a := max (min e (r / z.par)) 0
  let b := max (p / z.rent) h
  have ea : a ≤ max (r / z.par) 0 := max_le_max (min_le_right ..) le_rfl
  have pb : p / z.rent ≤ b := le_max_left ..
  have mm : 0 ≤ a ∧ Ceiling.Mod a ∧ Ceiling.Mod b := by
    unfold a b
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := min e (r / Playhouse.par z)
     let q3 := max q2 0
     let q4 := max (p / Playhouse.rent z) h
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Op.sub q6 q4 (p / Playhouse.rent z)
     let q8 := Tropic.Op.sub q6 q4 h
     let q9 := p / Playhouse.rent z - h
     let q10 := max q9 0
     let q11 := Tropic.Step.zero q6
     let q12 := Tropic.Step.one q6
     let q13 : (Tropic.Basis q6) := { base := 21, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => p / Playhouse.rent z) (Tropic.fork q6 2 (fun h => q4) fun h => q8)) (Tropic.fork q6 5
                                        (Tropic.fork q6 4 (fun h_1 => h) fun h => q9) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q10 q9) fun h => q10))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h =>
       Tropic.Op.sub q6 q10 q11) fun h => q11) (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 q3 q11) fun h => q3)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q12) fun h => e) (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 e q2)
       (Tropic.fork q6 15 (fun h => q2) fun h => Tropic.Op.sub q6 q3 q2)))) }
     have q14 := Tropic.spot_intro q6 q13 1 (p / Playhouse.rent z) 21 rfl rfl
     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 0 q7 21 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q6 q13 2 q4 21 rfl rfl) (Tropic.Op.subRow q6 q4 (p / Playhouse.rent z))
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 3 q8 21 rfl rfl) _ _ (Tropic.spot_intro q6 q13 4 h 21 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q4 21 rfl rfl) (Tropic.Op.subRow q6 q4 h)
     have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 5 q9 21 rfl rfl) _ _ (Tropic.spot_intro q6 q13 4 h 21 rfl rfl) _ _ q14 (Tropic.Op.subRow q6 (p / Playhouse.rent z) h)
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 6 _ 21 rfl rfl) q9 _ (Tropic.spot_intro q6 q13 5 q9 21 rfl rfl) q10 _ (@Tropic.spot_intro q6 q13 7 q10 21 rfl rfl)
       (@Tropic.Op.subRow q6 q10 q9))) _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 8 _ 21 rfl rfl) q11 _ (@Tropic.spot_intro q6 q13 9 q11 21 rfl rfl) q10 _ (@Tropic.spot_intro q6 q13 7 q10 21 rfl rfl)
       (@Tropic.Op.subRow q6 q10 q11))
     have q20 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
     have q21 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q11)
     have q22 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q13 9 q11 21 rfl rfl) q21
     have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q22
     let q26 := Tropic.Step.two q6
     have q29 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 10 _ 21 rfl rfl) q11 _ (Tropic.spot_intro q6 q13 9 q11 21 rfl rfl) q3 _
       (Tropic.spot_intro q6 q13 11 q3 21 rfl rfl) (@Tropic.Op.subRow q6 q3 q11)))
     have q30 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q11)
     have q31 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q13 9 q11 21 rfl rfl) q30
     have q32 := Tropic.Lin.ofGood _ _ true q3 false _ _ (@Tropic.spot_intro q6 q13 10 _ 21 rfl rfl) (Tropic.Op.maxY q6 q2 q11)
     have q33 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) q31 (Tropic.Pack.spot (Nat.pow 21 10)) q32
     have q35 := fun (q28 : ¬Tropic.Good q6 true false q3) => Tropic.Lin.finish q6 q13 true q3 false (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.spot_intro q6 q13 11 q3 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 10))))
       (Tropic.Lin.plus _ _ _ _ _ q29 _ q33) 0 (@Tropic.checked q6 q13 _ 21 rfl rfl) q28
     have q37 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q13 9 q11 21 rfl rfl) q21
     have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 14 _ 21 rfl rfl) q2 _ (@Tropic.spot_intro q6 q13 15 q2 21 rfl rfl) e _ (@Tropic.spot_intro q6 q13 13 e 21 rfl rfl)
       (@Tropic.Op.subRow q6 e q2))) _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 16 _ 21 rfl rfl) q2 _ (@Tropic.spot_intro q6 q13 15 q2 21 rfl rfl) q3 _ (Tropic.spot_intro q6 q13 11 q3 21 rfl rfl) (@Tropic.Op.subRow q6 q3 q2))
     have q41 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
     have q42 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 50) q12) (@Iff.refl _) q41
     have q43 := Tropic.Step.cmp_link q6 (Scale.v (EjS 50)) (Ej 50) q12 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q42)
     have q51 := Tropic.Lin.ofGood _ _ true q3 false _ _ (@Tropic.spot_intro q6 q13 14 _ 21 rfl rfl) (Tropic.Op.minX q6 e (r / Playhouse.par z))
     have q65 := fun (q36 : ¬Tropic.Cmp q6 (Scale.v Ceiling) q3 q12) => have q48 := (fun (q40 : Tropic.Promo q6 true q3 e) => have q44 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q40)
       (Tropic.Step.cmp_z _ _ _ _ q36) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 13 e 21 rfl rfl) _ _ (Tropic.spot_intro q6 q13 12 q12 21 rfl rfl) me q44 (Tropic.Mag.rootMark q6 (Scale.v Ceiling)) :);
       have q46 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q13 11 q3 21 rfl rfl) _ _ (Tropic.spot_intro q6 q13 13 e 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q40) (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q6
       (Scale.v Ceiling)) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 12 q12 21 rfl rfl) _ _ (Tropic.spot_intro q6 q13 11 q3 21 rfl rfl) q36 q43 _ (Tropic.Mag.plus _ _ _ _ q45 _ q46)
       (@Tropic.checked q6 q13 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :) :); have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q13 13 e 21 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q3 _ q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q49 :); have q56 := (fun (q54 : Tropic.Good q6 true true q3) => have q55 := (Tropic.Step.sign_zero _ _
       (Classical.byContradiction q35) q54 :); (Tropic.Step.cmp_z _ _ _ _ q36 q55 :) :); have q58 := (fun (q38 : ¬Tropic.Cmp q6 q26 q3 (Tropic.Op.sub q6 q3 q2)) => have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (@Tropic.spot_intro q6 q13 16 _ 21 rfl rfl) q38 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 14)) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) q52 :); (Tropic.Lin.finish q6 q13 true q3 true
       (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.spot_intro q6 q13 11 q3 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14))
       (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 11))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16)))))
       (Tropic.Lin.plus _ _ _ _ _ q50 _ q53) 0 (@Tropic.checked q6 q13 _ 21 rfl rfl) q56 :) :); have q59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) (Tropic.Step.cmp_z _ _ _ _ q36) :); have q60 := (Tropic.Step.of_zero _
       (Tropic.Op.sub q6 q3 q11) true (Tropic.Op.maxComp q6 q2 q11 q59) :); have q61 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q13 10 _ 21 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 9))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q3 _ (@Tropic.Lin.radd q6 q13 _ _
       (@Tropic.spot_intro q6 q13 10 _ 21 rfl rfl) q11 _ (Tropic.spot_intro q6 q13 9 q11 21 rfl rfl) q3 _ (Tropic.spot_intro q6 q13 11 q3 21 rfl rfl) (@Tropic.Op.subRow q6 q3 q11))) _ q62 :);
       (Tropic.Lin.finish q6 q13 true q3 true (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.spot_intro q6 q13 11 q3 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot
          (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) q63 0
          (@Tropic.checked q6 q13 _ 21 rfl rfl) q56 :)
     have q84 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ q15) _ (@Tropic.Lin.rzPlus q6 q13 _ (@Tropic.Lin.rzNeg q6 q13 _ q18) _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 6 _ 21 rfl rfl) q9 _
       (Tropic.spot_intro q6 q13 5 q9 21 rfl rfl) q10 _ (@Tropic.spot_intro q6 q13 7 q10 21 rfl rfl) (@Tropic.Op.subRow q6 q10 q9)))
     have q92 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 6 _ 21 rfl rfl) q9 _ (Tropic.spot_intro q6 q13 5 q9 21 rfl rfl) q10 _
       (Tropic.spot_intro q6 q13 7 q10 21 rfl rfl) (@Tropic.Op.subRow q6 q10 q9)))
     have q93 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q92)
     have q96 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q13 6 _ 21 rfl rfl) (Tropic.Op.maxX q6 q9 q11)
     have q127 := fun (q1 : ¬(0 ≤ q3 ∧ Scale.Mod Ceiling q3 ∧ Scale.Mod Ceiling q4)) => have q68 := (fun (q27 : Tropic.Cmp q6 (Scale.v Ceiling) q4 q12) => have q66 := (@And.intro (Scale.Mod Ceiling q3) (Scale.Mod Ceiling q4)
       (Classical.byContradiction q65) q27 :); have q67 := (@And.intro (0 ≤ q3) _ (Classical.byContradiction q35) q66 :); (q1 q67 :) :); have q73 := (fun (q25 : Tropic.Cmp q6 q26 q4 h) => have q69 := (Tropic.Step.cmp_link _ _ _ _ q25
       (Tropic.Step.cmp_z _ _ _ _ q68) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 4 h 21 rfl rfl) _ _ (Tropic.spot_intro q6 q13 12 q12 21 rfl rfl) mh q69 (Tropic.Mag.rootMark q6 (Scale.v Ceiling)) :);
       have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 2 q4 21 rfl rfl) _ _ (Tropic.spot_intro q6 q13 4 h 21 rfl rfl) q25 (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q6 (Scale.v Ceiling)) :);
       have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 12 q12 21 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q4 21 rfl rfl) q68 q43 _ (Tropic.Mag.plus _ _ _ _ q70 _ q71) (@Tropic.checked q6 q13 _ 21 rfl rfl) :);
       (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q13 4 h 21 rfl rfl) q73 :); have q80 := (fun (q24 : ¬Tropic.Good q6 false false q7) => have q75 := (Tropic.Op.maxComp q6
       (p / Playhouse.rent z) h q24 :); have q76 := (Tropic.Lin.ofGood _ _ false q4 false _ _ (Tropic.spot_intro q6 q13 3 q8 21 rfl rfl) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 4)) q74 (Tropic.Pack.spot
       (Nat.pow 21 3)) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q4 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q77 :); (Tropic.Lin.finish q6 q13 false q4 false (Tropic.Pack.spot (Nat.pow 21 2))
       (Tropic.spot_intro q6 q13 2 q4 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 3)))) q78 0 (@Tropic.checked q6 q13 _ 21 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q68) :) :); have q81 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction q80) :); have q82 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q13 0 q7 21 rfl rfl) q81 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q4 _ q84) (Tropic.Pack.spot
       (Nat.pow 21 4)) q74 :); have q88 := (fun (q86 : Tropic.Cmp q6 q26 q4 q7) => Tropic.Step.cmp_link _ _ _ _ q86 (Tropic.Step.cmp_z _ _ _ _ q68) (Classical.byContradiction q80) :); have q89 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q6 q13 0 q7 21 rfl rfl) q88 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ q93 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q82 :); have q104 := (fun (q98 : Tropic.Good q6 true true q8) =>
       have q99 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q6 (p / Playhouse.rent z) h) q98 :); have q100 := (Tropic.Lin.ofGood _ _ false q4 false _ _ (Tropic.spot_intro q6 q13 3 q8 21 rfl rfl) q99 :);
       have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 4)) q74 (Tropic.Pack.spot (Nat.pow 21 3)) q100 :); have q102 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q4 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q101 :);
       (Tropic.Lin.finish q6 q13 false q4 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q6 q13 2 q4 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
       (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 3)))) q102 0 (@Tropic.checked q6 q13 _ 21 rfl rfl)
       (Tropic.Step.cmp_z _ _ _ _ q68) :) :); have q106 := (fun (q91 : ¬Tropic.Promo q6 true q8 q10) => have q95 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q13 7 q10 21 rfl rfl) q91 :); have q97 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q95 (Tropic.Pack.spot (Nat.pow 21 6)) q96 :); (Tropic.Lin.finish q6 q13 true q8 true (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q6 q13 3 q8 21 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.spot (Nat.pow 21 6))))
       (Tropic.Lin.plus _ _ _ _ _ q94 _ q97) 0 (@Tropic.checked q6 q13 _ 21 rfl rfl) q104 :) :); have q107 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q106) :); have q110 := (fun (q108 : Tropic.Good q6 false false q8) =>
       Tropic.Lin.finish q6 q13 false q4 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q6 q13 2 q4 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
       (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 3)))) (@Tropic.Lin.plus q6 q13 _ q4 _
       (@Tropic.Lin.ofZero q6 q13 _ q4 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ (@Tropic.Lin.plus q6 q13 _ q4 _ q74 _ (@Tropic.Lin.ofGood q6 q13 _ q4 _ q8 _ (Tropic.spot_intro q6 q13 3 q8 21 rfl rfl) q108))) 0 (@Tropic.checked q6 q13 _ 21 rfl rfl)
       (Tropic.Step.cmp_z _ _ _ _ q68) :); have q111 := (Tropic.Mag.strong _ _ (Scale.v Ceiling) _ _ _ (Tropic.spot_intro q6 q13 7 q10 21 rfl rfl) _ _ (Tropic.spot_intro q6 q13 12 q12 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) ph)
       (Tropic.Step.cmp_link _ q26 _ _ q107 q110) :); have q114 := (fun (q90 : Tropic.Cmp q6 q26 q4 q10) => have q112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 2 q4 21 rfl rfl) _ _
       (Tropic.spot_intro q6 q13 7 q10 21 rfl rfl) q90 (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q6 (Scale.v Ceiling)) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 12 q12 21 rfl rfl) _ _
       (Tropic.spot_intro q6 q13 2 q4 21 rfl rfl) q68 q43 _ (Tropic.Mag.plus _ _ _ _ q111 _ q112) (@Tropic.checked q6 q13 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q113 :) :); have q115 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q6 q13 7 q10 21 rfl rfl) q114 :); have q120 := (fun (q83 : ¬Tropic.Cmp q6 q26 q4 (Tropic.Op.sub q6 q10 q9)) => have q116 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (@Tropic.spot_intro q6 q13 6 _ 21 rfl rfl) q83 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 7)) q115 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q116 :); have q118 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 21 0)) q89 _ q117 :); (Tropic.Lin.finish q6 q13 false q4 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q6 q13 2 q4 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot
       (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))))) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 6)))))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q118) 0 (@Tropic.checked q6 q13 _ 21 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q68) :) :); have q121 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q120)
       (Tropic.Step.cmp_z _ _ _ _ q68) :); have q122 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q10 q11) true (Tropic.Op.maxComp q6 q9 q11 q121) :); have q123 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
       (@Tropic.spot_intro q6 q13 8 _ 21 rfl rfl) q122 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q123 :); have q125 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q82 _ q124 :); (Tropic.Lin.finish q6 q13 true q8 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro _ _ 3 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot
                                                                              (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 21 8)))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q125) 0 (@Tropic.checked q6 q13 _ 21 rfl rfl) q104 :)
     exact Classical.byContradiction q127)
  have gap : max (e - a) (b - h) ≤ₐ[Ceiling.v] 0 := by
    unfold a b
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := r / Playhouse.par z
     let q3 := e - max (min e q2) 0
     let q4 := p / Playhouse.rent z
     let q5 := max q4 h
     let q6 := max q3 (q5 - h)
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Op.sub q8 e (min e q2)
     let q10 := Tropic.Op.sub q8 q5 h
     let q11 := Tropic.Op.sub q8 q6 q10
     let q12 := q6 - 0
     let q13 := max q12 0
     let q14 := Tropic.Op.sub q8 q13 q12
     let q15 := Tropic.Step.one q8
     let q16 : (Tropic.Basis q8) := { base := 21, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => min e q2) fun h => e)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h =>
                                        Tropic.Op.sub q8 (max (min e q2) 0) (min e q2)) fun h => max (min e q2) 0) (Tropic.fork q8 5 (fun h => q3) fun h => Tropic.Op.sub q8 q6 q3))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => q6)
                                        (Tropic.fork q8 8 (fun h => q11) fun h => q10)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q12) fun h => Tropic.Step.zero q8) (Tropic.fork q8 12 (fun h => q14) fun h => q13)))) (Tropic.fork q8 20
       (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => Tropic.Op.sub q8 q5 q4) (Tropic.fork q8 15 (fun h => q4) fun h => q5)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h_1 => h) fun h_1 => q4 - h) (Tropic.fork q8 19 (fun h_1 =>
       Tropic.Op.sub q8 (max (q4 - h) 0) (q4 - h)) fun h_1 => max (q4 - h) 0))) (Tropic.fork q8 23 (Tropic.fork q8 21 (fun h => q15) (Tropic.fork q8 22 (fun h => Tropic.Op.sub q8 q13 (Tropic.Step.zero q8)) fun h => Tropic.Op.sub q8 q2
       (min e q2))) (Tropic.fork q8 25 (Tropic.fork q8 24 (fun h => q2) fun h => e - q2) (Tropic.fork q8 26 (fun h => Tropic.Op.sub q8 (max (e - q2) 0) (e - q2)) fun h => max (e - q2) 0)))) }
     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 0 q9 21 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 (min e q2) 21 rfl rfl) _ _ (Tropic.spot_intro q8 q16 2 e 21 rfl rfl) (Tropic.Op.subRow q8 e (min e q2))
     have q18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 3 _ 21 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 (min e q2) 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 4 _ 21 rfl rfl)
       (@Tropic.Op.subRow q8 _ _))
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 6 _ 21 rfl rfl) q3 _ (@Tropic.spot_intro q8 q16 5 q3 21 rfl rfl) q6 _ (@Tropic.spot_intro q8 q16 7 q6 21 rfl rfl)
       (@Tropic.Op.subRow q8 q6 q3)) _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q11 _ (@Tropic.spot_intro q8 q16 8 q11 21 rfl rfl) q10 _ (@Tropic.spot_intro q8 q16 9 q10 21 rfl rfl) q6 _
       (@Tropic.spot_intro q8 q16 7 q6 21 rfl rfl) (@Tropic.Op.subRow q8 q6 q10)))
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q3 _ (@Tropic.spot_intro q8 q16 5 q3 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 4 _ 21 rfl rfl) e _ (Tropic.spot_intro q8 q16 2 e 21 rfl rfl)
       (@Tropic.Op.subRow q8 e _))) _ q19
     have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18) _ q20
     let q23 := Tropic.Step.two q8
     have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 25 (e - q2) 21 rfl rfl) _ _ (Tropic.spot_intro q8 q16 24 q2 21 rfl rfl) _ _ (Tropic.spot_intro q8 q16 2 e 21 rfl rfl) (Tropic.Op.subRow q8 e q2)
     have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 26 _ 21 rfl rfl) _ _ (Tropic.spot_intro q8 q16 25 (e - q2) 21 rfl rfl) _ _
       (@Tropic.spot_intro q8 q16 27 _ 21 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
     have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q16 _ (@Tropic.Lin.rzNeg q8 q16 _ q17) _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 23 _ 21 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 (min e q2) 21 rfl rfl) q2 _
       (@Tropic.spot_intro q8 q16 24 q2 21 rfl rfl) (@Tropic.Op.subRow q8 q2 _))) _ q26
     have q29 := Tropic.spot_intro q8 q16 11 (Tropic.Step.zero q8) 21 rfl rfl
     have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 10 q12 21 rfl rfl) _ _ q29 _ _ (Tropic.spot_intro q8 q16 7 q6 21 rfl rfl) (Tropic.Op.subRow q8 q6 (Tropic.Step.zero q8))
     have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q14 _ (@Tropic.spot_intro q8 q16 12 q14 21 rfl rfl) q12 _ (Tropic.spot_intro q8 q16 10 q12 21 rfl rfl) q13 _
       (Tropic.spot_intro q8 q16 13 q13 21 rfl rfl) (@Tropic.Op.subRow q8 q13 q12)))
     have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q11 _ (@Tropic.spot_intro q8 q16 8 q11 21 rfl rfl) q10 _ (@Tropic.spot_intro q8 q16 9 q10 21 rfl rfl) q6 _
       (@Tropic.spot_intro q8 q16 7 q6 21 rfl rfl) (@Tropic.Op.subRow q8 q6 q10))) _ q31
     have q33 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q13 _ q32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Lin.ofGood _ _ false q13 true _ _ q29 rfl)
     have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 14 _ 21 rfl rfl) q4 _ (@Tropic.spot_intro q8 q16 15 q4 21 rfl rfl) q5 _ (@Tropic.spot_intro q8 q16 16 q5 21 rfl rfl)
       (@Tropic.Op.subRow q8 q5 q4)) _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q10 _ (Tropic.spot_intro q8 q16 9 q10 21 rfl rfl) h _ (@Tropic.spot_intro q8 q16 17 h 21 rfl rfl) q5 _ (@Tropic.spot_intro q8 q16 16 q5 21 rfl rfl)
       (@Tropic.Op.subRow q8 q5 h)))
     have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 18 (q4 - h) 21 rfl rfl) _ _ (Tropic.spot_intro q8 q16 17 h 21 rfl rfl) _ _ (Tropic.spot_intro q8 q16 15 q4 21 rfl rfl) (Tropic.Op.subRow q8 q4 h)
     have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 19 _ 21 rfl rfl) _ _ (Tropic.spot_intro q8 q16 18 (q4 - h) 21 rfl rfl) _ _
       (@Tropic.spot_intro q8 q16 20 _ 21 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
     have q39 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38)
     have q43 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
     have q44 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 0) (Ej 50) q15) (@Iff.refl _) q43
     have q45 := Tropic.Step.cmp_link q8 (Scale.v (EjS 50)) (Ej 50) q15 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q44)
     have q53 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q8 q16 19 _ 21 rfl rfl) (Tropic.Op.maxX q8 (q4 - h) (Tropic.Step.zero q8))
     have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q11 _ (Tropic.spot_intro q8 q16 8 q11 21 rfl rfl) q10 _ (Tropic.spot_intro q8 q16 9 q10 21 rfl rfl) q6 _
       (Tropic.spot_intro q8 q16 7 q6 21 rfl rfl) (@Tropic.Op.subRow q8 q6 q10))) _ q30
     have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q14 _ (Tropic.spot_intro q8 q16 12 q14 21 rfl rfl) q12 _ (Tropic.spot_intro q8 q16 10 q12 21 rfl rfl) q13 _
       (Tropic.spot_intro q8 q16 13 q13 21 rfl rfl) (@Tropic.Op.subRow q8 q13 q12))) _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 22 _ 21 rfl rfl) _ _ q29 q13 _ (Tropic.spot_intro q8 q16 13 q13 21 rfl rfl)
       (@Tropic.Op.subRow q8 q13 _))
     have q71 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q69 _ q70)
     have q72 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q8)
     have q73 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q29 (Tropic.Step.of_zero _ _ true q72)
     have q74 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) q73 2
     have q75 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q8 q16 9 q10 21 rfl rfl) (Tropic.Op.maxY q8 q4 h)
     have q76 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q8 q16 8 q11 21 rfl rfl) (Tropic.Op.maxY q8 q3 q10)
     have q77 := Tropic.spot_intro q8 q16 22 (Tropic.Op.sub q8 q13 (Tropic.Step.zero q8)) 21 rfl rfl
     have q87 := fun (q68 : ¬Tropic.Good q8 false false q14) => have q78 := (Tropic.Op.maxComp q8 q12 (Tropic.Step.zero q8) q68 :); have q79 := (Tropic.Step.of_zero _ (Tropic.Op.sub q8 q13 (Tropic.Step.zero q8)) true q78 :);
       have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 8)) q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 22))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q77 q79) :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 21 9)) q75 _ q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q71 _ q74) _ q81 :); have q85 := (fun (q83 : Tropic.Good q8 true true q14) => have q84 := (Tropic.Step.sign_zero _ q14
       (Tropic.Op.maxX q8 q12 (Tropic.Step.zero q8)) q83 :); (q68 q84 :) :); (Tropic.Lin.finish q8 q16 true q14 true (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.spot_intro q8 q16 12 q14 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9)))
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot
                                                                                (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 22)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))))
                                                                                (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 22)))))) q82 0 (@Tropic.checked q8 q16 _ 21 rfl rfl) q85 :)
     have q88 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q8 q16 12 q14 21 rfl rfl) (Classical.byContradiction q87)
     have q98 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q8 q16 26 _ 21 rfl rfl) (Tropic.Op.maxX q8 (e - q2) (Tropic.Step.zero q8))
     have q112 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q8 q16 9 q10 21 rfl rfl) (Tropic.Op.maxY q8 q4 h)
     have q119 := Tropic.Op.maxX q8 (min e q2) (Tropic.Step.zero q8)
     have q120 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q8 q16 3 _ 21 rfl rfl) q119
     have q127 := fun (q1 : ¬AlmostLE (Scale.v Ceiling) q6 0) => have q42 := (fun (q41 : ¬Tropic.Cmp q8 (Scale.v Ceiling) q15 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q46 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q42) q45 :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 21 q15 21 rfl rfl) _ _ (Tropic.spot_intro q8 q16 13 q13 21 rfl rfl) (Classical.byContradiction q42) q45
       (Tropic.Mag.rootMark q8 (Scale.v Ceiling)) :); have q65 := (fun (q34 : Tropic.Cmp q8 q23 q13 q10) => have q48 := (fun (q40 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q5 q4)) => Tropic.Step.cmp_link _ _ _ _ q34 q46
       (Tropic.Op.maxComp q8 q4 h q40) :); have q49 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q48) :); have q50 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q8 q16 14 _ 21 rfl rfl) q49 :);
       have q51 := (Tropic.Lin.plus _ _ _ _ _ q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) q50 :); have q57 := (fun (q55 : Tropic.Good q8 true true q10) => have q56 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q8 q4 h) q55 :);
       (Tropic.Step.cmp_link _ _ _ _ q34 q46 q56 :) :); have q59 := (fun (q35 : ¬Tropic.Promo q8 true q10 (max (q4 - h) 0)) => have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q16 20 _ 21 rfl rfl) q35 :);
       have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 20))) q52 (Tropic.Pack.spot (Nat.pow 21 19)) q53 :); (Tropic.Lin.finish q8 q16 true q10 true (Tropic.Pack.spot (Nat.pow 21 9))
       (Tropic.spot_intro q8 q16 9 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 15)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 19)) (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 20))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 20))) (Tropic.Pack.spot (Nat.pow 21 19)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q54) 0 (@Tropic.checked q8 q16 _ 21 rfl rfl) q57 :) :);
       have q60 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59) :); have q61 := (Tropic.Step.cmp_link _ q23 _ _ q60 (Tropic.Step.cmp_link _ _ _ _ q34 q46) :); have q63 := (Tropic.Mag.plus _ _ _ _ q62 _
       (@Tropic.Mag.plus q8 q16 _ _ (@Tropic.Mag.weak q8 q16 _ q23 q13 _ (Tropic.spot_intro q8 q16 13 q13 21 rfl rfl) q10 _ (Tropic.spot_intro q8 q16 9 q10 21 rfl rfl) q34 q46 (@Tropic.Mag.twoMark q8 _)) _
       (@Tropic.Mag.weak q8 q16 _ q23 q10 _ (Tropic.spot_intro q8 q16 9 q10 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 20 _ 21 rfl rfl) q60 (Tropic.Step.cmp_link _ _ _ _ q34 q46) (@Tropic.Mag.twoMark q8 _))) :);
       have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q16 20 _ 21 rfl rfl) _ _ (Tropic.spot_intro q8 q16 21 q15 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) ph) q61 _ q63 (@Tropic.checked q8 q16 _ 21 rfl rfl) :);
       (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q16 9 q10 21 rfl rfl) q65 :); have q92 := (fun (q28 : ¬Tropic.Cmp q8 q23 q13 q11) =>
       have q67 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q16 8 q11 21 rfl rfl) q28 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 8)) q67 (Tropic.Pack.spot (Nat.pow 21 12)) q88 :);
       have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) q66 _ q89 :); (Tropic.Lin.finish q8 q16 false q13 false (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.spot_intro q8 q16 13 q13 21 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 12))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q90) 0 (@Tropic.checked q8 q16 _ 21 rfl rfl) q46 :) :); have q93 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q92) q46 :); have q109 := (fun (q22 : Tropic.Cmp q8 q23 q11 q9) => have q94 := (Tropic.Op.minComp q8 e q2 (Tropic.Step.cmp_link _ _ _ _ q22 q93) :); have q95 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
       (@Tropic.spot_intro q8 q16 23 _ 21 rfl rfl) (Tropic.Step.of_zero _ _ true q94) :); have q96 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 23))) q95 :);
       have q102 := (fun (q100 : Tropic.Good q8 true true q9) => have q101 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q8 e q2) q100 :); (Tropic.Step.cmp_link _ _ _ _ q22 q93 q101 :) :); have q104 := (fun (q24 : ¬Tropic.Promo q8 true q9
       (max (e - q2) 0)) => have q97 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q16 27 _ 21 rfl rfl) q24 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 27))) q97 (Tropic.Pack.spot
       (Nat.pow 21 26)) q98 :); (Tropic.Lin.finish q8 q16 true q9 true (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q8 q16 0 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 23))
       (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 25)) (Tropic.Pack.spot (Nat.pow 21 24))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 26)) (Tropic.Pack.spot (Nat.pow 21 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 27)))))))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 27))) (Tropic.Pack.spot (Nat.pow 21 26)))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q99) 0
       (@Tropic.checked q8 q16 _ 21 rfl rfl) q102 :) :); have q105 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q104) :); have q106 := (Tropic.Step.cmp_link _ q23 _ _ q105 (Tropic.Step.cmp_link _ _ _ _ q22 q93) :);
       have q107 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q16 _ _ q62 _ (@Tropic.Mag.weak q8 q16 _ q23 q9 _ (Tropic.spot_intro q8 q16 0 q9 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 27 _ 21 rfl rfl) q105
       (Tropic.Step.cmp_link _ _ _ _ q22 q93) (@Tropic.Mag.twoMark q8 _))) _ (@Tropic.Mag.plus q8 q16 _ _ (@Tropic.Mag.weak q8 q16 _ q23 q13 _ (Tropic.spot_intro q8 q16 13 q13 21 rfl rfl) q11 _ (Tropic.spot_intro q8 q16 8 q11 21 rfl rfl)
       (Classical.byContradiction q92) q46 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q16 _ q23 q11 _ (Tropic.spot_intro q8 q16 8 q11 21 rfl rfl) q9 _ (Tropic.spot_intro q8 q16 0 q9 21 rfl rfl) q22 q93
       (@Tropic.Mag.twoMark q8 _))) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q16 27 _ 21 rfl rfl) _ _ (Tropic.spot_intro q8 q16 21 q15 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) er) q106 _ q107
       (@Tropic.checked q8 q16 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q108 :) :); have q110 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q16 0 q9 21 rfl rfl) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q11 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q110 :); have q115 := (fun (q113 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q6 q3)) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q92) q46 (Tropic.Op.maxComp q8 q3 q10 q113) :); have q116 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q115) :); have q117 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
       (@Tropic.spot_intro q8 q16 6 _ 21 rfl rfl) q116 :); have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q117 :); have q121 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 21 3)) q120 _ q118 :); have q125 := (fun (q122 : Tropic.Good q8 true true q11) => have q123 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q8 q3 q10) q122 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q92) q46 q123 :) :); (Tropic.Lin.finish q8 q16 true q11 true (Tropic.Pack.spot (Nat.pow 21 8)) (@Tropic.spot_intro _ _ 8 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))
                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 21 6)))))) (Tropic.Lin.plus _ _ _ _ _ q111 _ q121) 0 (@Tropic.checked q8 q16 _ 21 rfl rfl) q125 :)
     exact Classical.byContradiction q127)
  have caps : (0 < (z.n : ℝˢ)) ∧ (0 ≤ a ∧ a ≤ z.dialG^4) ∧
      b ≤ z.dialG^4 ∧ |a| ≤ (z.n : ℝˢ)^2 ∧ |b| ≤ (z.n : ℝˢ)^2 := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 : (Hy ℝ) := hnatCast (Playhouse.n z)
     let q3 := Playhouse.dialG z ^ 4
     let q4 := q2 ^ 2
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Scale.v (Playhouse.high z).h
     let q8 := Tropic.Step.one q6
     have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Playhouse.high z).r) q7 q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
     have q10 := Tropic.Step.cmp_link q6 (Q 400000000) q7 q8 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
     let q11 := Ej 50
     let q12 := Ej 0
     let q13 := Ej 55
     let q14 := Q 510000000
     let q15 := Tropic.Op.sub q6 q12 q13
     let q16 := Scale.v Ceiling
     let q17 := Tropic.Op.sub q6 a q3
     let q18 := Tropic.Op.sub q6 |a| a
     let q19 := Tropic.Op.sub q6 |a| q4
     let q20 := Tropic.Step.zero q6
     let q21 := Tropic.Op.sub q6 |b| b
     let q22 := Tropic.Op.sub q6 |b| q4
     let q23 := Tropic.Op.sub q6 b q3
     let q24 : (Tropic.Basis q6) := { base := 47, env := Tropic.fork q6 16 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q13) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q12) fun h =>
                                        q12)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q14) fun h => q11) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q11) fun h => Tropic.Op.sub q6 q12 q14))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                        (Tropic.fork q6 8 (fun h => q15) fun h => Tropic.Op.sub q6 (Playhouse.dialG z) q13) (Tropic.fork q6 10 (fun h => Playhouse.dialG z) fun h => Tropic.Step.cost q6 q16)) (Tropic.fork q6 13
                                        (Tropic.fork q6 12 (fun h => q16) fun h => Scale.v (EjS 50)) (Tropic.fork q6 14 (fun h => q3) (Tropic.fork q6 15 (fun h => a) fun h => Tropic.Op.sub q6 q16 (Scale.v (EjS 50))))))) (Tropic.fork q6 25
       (Tropic.fork q6 20 (Tropic.fork q6 18 (Tropic.fork q6 17 (fun h => q17) fun h => q18) (Tropic.fork q6 19 (fun h => |a|) fun h => q19)) (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q4) fun h => hnatCast (Playhouse.high z).T ^ 4)
       (Tropic.fork q6 23 (fun h => q2) (Tropic.fork q6 24 (fun h => hnatCast (Playhouse.high z).T) fun h => Tropic.Op.neg q6 a)))) (Tropic.fork q6 29 (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q20) fun h =>
       Tropic.Op.sub q6 |a| (Tropic.Op.neg q6 a)) (Tropic.fork q6 28 (fun h => q21) fun h => b)) (Tropic.fork q6 31 (Tropic.fork q6 30 (fun h => |b|) fun h => q22) (Tropic.fork q6 32 (fun h => Tropic.Op.neg q6 b) (Tropic.fork q6 33
       (fun h => Tropic.Op.sub q6 |b| (Tropic.Op.neg q6 b)) fun h => q23))))) }
     have q25 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl)
     have q26 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 q11 q12) _ q25
     have q27 := Tropic.spot_intro q6 q24 2 (Tropic.Step.cost q6 q12) 47 rfl rfl
     have q28 := Tropic.Mag.marked _ _ _ _ _ q27 (@Tropic.Mag.rightMark q6 _ q11 q12 (@Tropic.Mag.rootMark q6 _))
     have q30 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 7 _ 47 rfl rfl) q14 _ (Tropic.spot_intro q6 q24 4 q14 47 rfl rfl) q12 _
       (Tropic.spot_intro q6 q24 3 q12 47 rfl rfl) (@Tropic.Op.subRow q6 q12 q14)))
     have q32 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q12 q14)) (Tropic.Op.eqSub q6 q12 q14) (And.left (And.right (Ej_trigger 0)))
     have q33 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q6 q24 7 _ 47 rfl rfl) (Tropic.Step.of_zero _ _ false q32)
     have q36 := fun (q29 : ¬Tropic.Promo q6 true q14 q12) => have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 3 q12 47 rfl rfl) q29 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 3))) q31 (Tropic.Pack.spot (Nat.pow 47 7)) q33 :); (Tropic.Lin.finish q6 q24 true q14 true (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.spot_intro q6 q24 4 q14 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot (Nat.pow 47 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))) (Tropic.Pack.spot (Nat.pow 47 7)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q34) 0
                                                                         (@Tropic.checked q6 q24 _ 47 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q20 q14) (@And.left _ _ (@Q_large _))) :)
     have q37 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36)
     have q38 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
     have q39 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 400000000) q14 q8) (@Iff.refl _) (Q_gap q38)
     let q40 := Tropic.Step.two q6
     have q41 := Tropic.Step.cmp_link _ q40 _ _ q37 (Tropic.Step.cmp_z _ _ _ _ q39)
     have q42 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q11 q12)
     have q43 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q6 q24 3 q12 47 rfl rfl) _ _ q27 (Tropic.Step.cost_lb q6 q12) q41 q42
     have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 q15 _ (@Tropic.spot_intro q6 q24 8 q15 47 rfl rfl) q13 _ (Tropic.spot_intro q6 q24 1 q13 47 rfl rfl) q12 _
       (Tropic.spot_intro q6 q24 3 q12 47 rfl rfl) (@Tropic.Op.subRow q6 q12 q13))) _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 7 _ 47 rfl rfl) q14 _ (Tropic.spot_intro q6 q24 4 q14 47 rfl rfl) q12 _
       (Tropic.spot_intro q6 q24 3 q12 47 rfl rfl) (@Tropic.Op.subRow q6 q12 q14))
     have q47 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q25) 3
     have q48 := Tropic.spot_intro q6 q24 10 (Playhouse.dialG z) 47 rfl rfl
     have q50 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q24 8 q15 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 1 q13 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 3 q12 47 rfl rfl) (Tropic.Op.subRow q6 q12 q13)
     have q51 := Tropic.Lin.rzPlus _ _ _ q50 _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 7 _ 47 rfl rfl) q14 _ (Tropic.spot_intro q6 q24 4 q14 47 rfl rfl) q12 _
       (Tropic.spot_intro q6 q24 3 q12 47 rfl rfl) (@Tropic.Op.subRow q6 q12 q14)))
     have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 9 _ 47 rfl rfl) q13 _ (Tropic.spot_intro q6 q24 1 q13 47 rfl rfl) _ _ q48 (@Tropic.Op.subRow q6 _ q13))) _ q51
     have q54 := Tropic.spot_intro q6 q24 9 (Tropic.Op.sub q6 (Playhouse.dialG z) q13) 47 rfl rfl
     have q55 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q13) (@Playhouse.dialG_eq z qi1))
     have q58 := fun (q56 : ¬Tropic.Good q6 true false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 q20 q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q56)
     have q59 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q24 4 q14 47 rfl rfl) (Classical.byContradiction q58)
     have q60 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 4)) q59 (Tropic.Pack.spot (Nat.pow 47 7)) (@Tropic.Lin.ofGood q6 q24 _ q15 _ _ _ (@Tropic.spot_intro q6 q24 7 _ 47 rfl rfl) (Tropic.Step.of_zero _ _ false q32))
     have q61 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q54 q55) _ q60
     have q63 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 55 rfl)
     have q64 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q13 q8) (@Iff.refl _) q63
     have q75 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 q23 _ (@Tropic.spot_intro q6 q24 34 q23 47 rfl rfl) q3 _ (Tropic.spot_intro q6 q24 14 q3 47 rfl rfl) b _
       (Tropic.spot_intro q6 q24 29 b 47 rfl rfl) (@Tropic.Op.subRow q6 b q3)))
     have q79 := @Iff.mpr (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q20 q2) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q20 q2) (@And.left _ _ (@Settings.on_n _)))
     have q81 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 q17 _ (@Tropic.spot_intro q6 q24 17 q17 47 rfl rfl) q3 _ (Tropic.spot_intro q6 q24 14 q3 47 rfl rfl) a _
       (@Tropic.spot_intro q6 q24 15 a 47 rfl rfl) (@Tropic.Op.subRow q6 a q3)))
     have q86 := Tropic.spot_intro q6 q24 11 (Tropic.Step.cost q6 q16) 47 rfl rfl
     have q87 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q25)
     have q89 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q25)
     have q90 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q16 q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
     have q91 := Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_z _ _ _ _ q90)
     have q94 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q6 q24 12 q16 47 rfl rfl) _ _ q86 (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_z _ _ _ _ q90) (Tropic.Mag.twoMark q6 q7)
     have q96 := Tropic.Mag.ofUnit _ _ q7 _ q25
     have q97 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))))))) 47 rfl rfl
     have q99 := fun (q88 : Tropic.Cmp q6 q40 (Tropic.Step.cost q6 q16) q8) => have q92 := (Tropic.Mag.weak _ _ _ _ _ _ q86 _ _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) q88 q91 (Tropic.Mag.twoMark q6 q7) :);
       have q93 := (Tropic.Mag.forceMark _ _ _ _ _ q86 _ (Tropic.Mag.plus _ _ _ _ q89 _ q92) (@Tropic.checked q6 q24 _ 47 rfl rfl) :); have q95 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q86 q93) _ q94 :);
       have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 12 q16 47 rfl rfl) q90 q10 _ (Tropic.Mag.plus _ _ _ _ q96 _ q95) q97 :); (Tropic.Mag.finish _ _ q98 :)
     have q100 := Tropic.Mag.weak _ _ _ q40 _ _ q86 _ _ (Tropic.spot_intro q6 q24 12 q16 47 rfl rfl) (Tropic.Step.cost_ub _ _ q99) q91 (Tropic.Mag.twoMark q6 q11)
     have q101 := Tropic.spot_intro q6 q24 13 (Scale.v (EjS 50)) 47 rfl rfl
     have q104 := Tropic.Lin.ofGood _ _ false q16 true _ _ (@Tropic.spot_intro q6 q24 16 _ 47 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q16 _) rfl)
     have q108 := fun (q102 : ¬Tropic.Cmp q6 q40 q16 (Scale.v (EjS 50))) => have q103 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q101 q102 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) q103
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16))) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q24 _ q16 _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 16 _ 47 rfl rfl) _ _ q101 q16 _
       (Tropic.spot_intro q6 q24 12 q16 47 rfl rfl) (@Tropic.Op.subRow q6 q16 _))) _ q105 :); (Tropic.Lin.finish q6 q24 false q16 true (Tropic.Pack.spot (Nat.pow 47 12)) (Tropic.spot_intro q6 q24 12 q16 47 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 16)) (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 47 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 47 16))))) q106 0 (@Tropic.checked q6 q24 _ 47 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q90) :)
     have q109 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) (Tropic.Step.cmp_z _ _ _ _ q90)
     have q110 := Tropic.Mag.weak _ _ _ _ _ _ q101 _ _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q109 (Tropic.Mag.rootMark q6 q11)
     have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 12 q16 47 rfl rfl) _ _ q101 (Classical.byContradiction q108) (Tropic.Step.cmp_z _ _ _ _ q90) (Tropic.Mag.twoMark q6 q11)
     have q112 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q87 _ q100) _ (Tropic.Mag.plus _ _ _ _ q110 _ q111)
     have q113 := Tropic.Mag.forceMark _ _ _ _ _ q86 _ q112 (@Tropic.checked q6 q24 _ 47 rfl rfl)
     have q130 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q24 18 q18 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 15 a 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 19 (|a|) 47 rfl rfl) (Tropic.Op.subRow q6 (|a|) a)
     have q131 := Tropic.Lin.rzPlus _ _ _ q130 _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 q19 _ (@Tropic.spot_intro q6 q24 20 q19 47 rfl rfl) q4 _ (Tropic.spot_intro q6 q24 21 q4 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 19
       (|a|) 47 rfl rfl) (@Tropic.Op.subRow q6 _ q4)))
     have q134 := @Iff.mp _ (¬Tropic.Cmp q6 q16 (hnatCast (Playhouse.high z).T) q8) (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))
     have q136 := fun (q133 : (Tropic.Good q6 false false (hnatCast (Playhouse.high z).T ^ 4) :)) => have q135 := (@Iff.mp (Tropic.Good q6 false false (hnatCast (Playhouse.high z).T ^ 4) :) (Tropic.Good q6 false false (hnatCast
       (Playhouse.high z).T)) (@Tropic.Step.pow_zero_link q6 _ _ 3 rfl) q133 :); (Tropic.Step.cmp_z _ _ _ _ q134 q135 :)
     have q137 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q25) 7
     have q138 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q2 (hnatCast (Playhouse.high z).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
     have q139 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q24 23 q2 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 21 q4 47 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q138)
     have q140 := Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.negUnit _ _ _ q139)
     have q143 := fun (q141 : Tropic.Good q6 false false q4) => Tropic.Step.cmp_z _ _ _ _ q138 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q2 q4 1 rfl) q141)
     have q146 := Tropic.Mag.ofUnit _ _ q16 _ (@Tropic.Mag.negUnit q6 q24 _ (@Tropic.Mag.ofPow q6 q24 _ _ (@Tropic.spot_intro q6 q24 24 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 22 _ 47 rfl rfl) 4 rfl
       (@Tropic.Step.cmp_z q6 q16 _ q8 q134)))
     have q147 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q146 2) _ (@Tropic.Mag.strong q6 q24 q16 q16 _ _ (@Tropic.spot_intro q6 q24 22 _ 47 rfl rfl) q2 _ (Tropic.spot_intro q6 q24 23 q2 47 rfl rfl) q138 q136)
     have q152 := fun (q132 : Tropic.Cmp q6 q40 q4 a) => have q144 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 15 a 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) (And.left (@And.right _ _ mm))
       (Tropic.Step.cmp_link _ _ _ _ q132 q143) (Tropic.Mag.rootMark q6 q16) :); have q145 := (Tropic.Mag.plus _ _ _ _ q137 _ (Tropic.Mag.plus _ _ _ _ q140 _ q144) :); have q148 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q24 21 q4 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 15 a 47 rfl rfl) q132 q143 (Tropic.Mag.twoMark q6 q16) :); have q149 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q24 q16 _
       (@Tropic.Mag.strong q6 q24 q16 q16 q8 _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 24 _ 47 rfl rfl) q134 q10) 8) _ q148 :); have q150 := (Tropic.Mag.plus _ _ _ _ q145 _
       (Tropic.Mag.plus _ _ _ _ q147 _ q149) :); have q151 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q24 22 _ 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 23 q2 47 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
       (@Settings.bounds _))) q136 _ q150 (@Tropic.checked q6 q24 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q151 :)
     have q153 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 15 a 47 rfl rfl) q152
     have q154 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q131) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))) q153
     have q157 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 25 _ 47 rfl rfl) a _ (Tropic.spot_intro q6 q24 15 a 47 rfl rfl) q20 _
       (@Tropic.spot_intro q6 q24 26 q20 47 rfl rfl) (@Tropic.Op.negRow q6 a))) _ (@Tropic.Lin.rzPlus q6 q24 _ (@Tropic.Lin.rzNeg q6 q24 _ q130) _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 27 _ 47 rfl rfl) _ _
       (@Tropic.spot_intro q6 q24 25 _ 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 19 (|a|) 47 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
     have q158 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q20)
     have q159 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q24 26 q20 47 rfl rfl) q158
     have q160 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q157) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26))) q159
     have q161 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q6 q24 15 a 47 rfl rfl) (@And.left _ _ mm)
     have q162 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 15)) q161 2
     have q163 := Tropic.spot_intro q6 q24 27 (Tropic.Op.sub q6 |a| (Tropic.Op.neg q6 a)) 47 rfl rfl
     have q170 := fun (q156 : ¬Tropic.Good q6 false false q18) => have q164 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 |a| (Tropic.Op.neg q6 a)) true (Tropic.Op.maxComp q6 a (Tropic.Op.neg q6 a) q156) :);
       have q165 := (Tropic.Lin.plus _ _ _ _ _ q162 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 27))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q163 q164) :); have q168 := (fun (q166 : Tropic.Good q6 true true q18) =>
       have q167 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxX q6 a (Tropic.Op.neg q6 a)) q166 :); (q156 q167 :) :);
       (Tropic.Lin.finish q6 q24 true q18 true (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.spot_intro q6 q24 18 q18 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 47 25)) (Tropic.Pack.spot (Nat.pow 47 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 27)) (Tropic.Pack.spot (Nat.pow 47 25)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 15)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 47 27))))) (Tropic.Lin.plus _ _ _ _ _ q160 _ q165) 0 (@Tropic.checked q6 q24 _ 47 rfl rfl) q168 :)
     have q172 := fun (q155 : Tropic.Cmp q6 q40 q4 q18) => Tropic.Step.cmp_link _ _ _ _ q155 q143 (Classical.byContradiction q170)
     have q173 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 18 q18 47 rfl rfl) q172
     have q178 := fun (q176 : Tropic.Good q6 true true q4) => Tropic.Step.cmp_z _ _ _ _ q138 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q2 q4 1 rfl) (@Tropic.Step.sign_zero q6 q4 (@Tropic.Step.pow_even q6 q2 q4 1 rfl) q176))
     have q180 := fun (q129 : ¬Tropic.Promo q6 false q4 q19) => have q174 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 20 q19 47 rfl rfl) q129 :); have q175 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 18))) q173 (Tropic.Pack.spot (Nat.pow 47 20)) q174 :); (Tropic.Lin.finish q6 q24 true q4 true (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.spot_intro q6 q24 21 q4 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 47 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.Pack.spot (Nat.pow 47 21))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 47 19)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 47 18))) (Tropic.Pack.spot (Nat.pow 47 20)))) (Tropic.Lin.plus _ _ _ _ _ q154 _ q175) 0 (@Tropic.checked q6 q24 _ 47 rfl rfl) q178 :)
     have q181 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q180)
     have q182 := @Iff.mpr _ (Tropic.Good q6 true true q19) (Tropic.Op.leSub q6 (|a|) q4) (Tropic.Step.sign_cover _ _ q181)
     have q184 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q24 28 q21 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 29 b 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 30 (|b|) 47 rfl rfl) (Tropic.Op.subRow q6 (|b|) b)
     have q185 := Tropic.Lin.rzPlus _ _ _ q184 _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 q22 _ (@Tropic.spot_intro q6 q24 31 q22 47 rfl rfl) q4 _ (Tropic.spot_intro q6 q24 21 q4 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 30
       (|b|) 47 rfl rfl) (@Tropic.Op.subRow q6 _ q4)))
     have q194 := fun (q186 : Tropic.Promo q6 true q4 b) => have q187 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q186) q143 :); have q188 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 29 b 47 rfl rfl) _ _
       (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) (And.right (@And.right _ _ mm)) q187 (Tropic.Mag.rootMark q6 q16) :); have q189 := (Tropic.Mag.plus _ _ _ _ q137 _ (Tropic.Mag.plus _ _ _ _ q140 _ q188) :);
       have q190 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q6 q24 21 q4 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 29 b 47 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q186) q143 (Tropic.Mag.twoMark q6 q16) :);
       have q191 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q24 q16 _ (@Tropic.Mag.strong q6 q24 q16 q16 q8 _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 24 _ 47 rfl rfl) q134 q10) 8) _ q190 :);
       have q192 := (Tropic.Mag.plus _ _ _ _ q189 _ (Tropic.Mag.plus _ _ _ _ q147 _ q191) :); have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q24 22 _ 47 rfl rfl) _ _
       (Tropic.spot_intro q6 q24 23 q2 47 rfl rfl) q138 q136 _ q192 (@Tropic.checked q6 q24 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q193 :)
     have q195 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 29 b 47 rfl rfl) q194
     have q196 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q185) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 29))) q195
     have q199 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 32 _ 47 rfl rfl) b _ (Tropic.spot_intro q6 q24 29 b 47 rfl rfl) q20 _ (Tropic.spot_intro q6 q24 26 q20 47 rfl rfl)
       (@Tropic.Op.negRow q6 b))) _ (@Tropic.Lin.rzPlus q6 q24 _ (@Tropic.Lin.rzNeg q6 q24 _ q184) _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 33 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 32 _ 47 rfl rfl) _ _
       (Tropic.spot_intro q6 q24 30 (|b|) 47 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
     have q200 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q6 q24 26 q20 47 rfl rfl) q158
     have q201 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q199) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26))) q200
     have q204 := Tropic.spot_intro q6 q24 33 (Tropic.Op.sub q6 |b| (Tropic.Op.neg q6 b)) 47 rfl rfl
     have q218 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q6 q24 q16 q16 _ _ (@Tropic.spot_intro q6 q24 22 _ 47 rfl rfl) q2 _ (Tropic.spot_intro q6 q24 23 q2 47 rfl rfl) q138 q136) _ (@Tropic.Mag.times q6 q24 q16 _
       (@Tropic.Mag.strong q6 q24 q16 q16 q8 _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 24 _ 47 rfl rfl) q134 q10) 8)
     have q221 := fun (q197 : Tropic.Cmp q6 q40 q4 q21) => have q205 := (Tropic.Op.maxComp q6 b (Tropic.Op.neg q6 b) (Tropic.Step.cmp_link _ _ _ _ q197 q143) :); have q206 := (Tropic.Step.of_zero _
       (Tropic.Op.sub q6 |b| (Tropic.Op.neg q6 b)) true q205 :); have q210 := (fun (q208 : Tropic.Good q6 true true q21) => have q209 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxX q6 b (Tropic.Op.neg q6 b)) q208 :);
       (Tropic.Step.cmp_link _ _ _ _ q197 q143 q209 :) :); have q212 := (fun (q198 : ¬Tropic.Promo q6 false q21 b) => have q202 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 29 b 47 rfl rfl) q198 :);
       have q203 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 29)) q202 2 :); have q207 := (Tropic.Lin.plus _ _ _ _ _ q203 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 33))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q204 q206) :);
       (Tropic.Lin.finish q6 q24 true q21 true (Tropic.Pack.spot (Nat.pow 47 28)) (Tropic.spot_intro q6 q24 28 q21 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 47 32)) (Tropic.Pack.spot (Nat.pow 47 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 28))
       (Tropic.Pack.spot (Nat.pow 47 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 33)) (Tropic.Pack.spot (Nat.pow 47 32))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 30)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 29)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 33)))))
       (Tropic.Lin.plus _ _ _ _ _ q201 _ q207) 0 (@Tropic.checked q6 q24 _ 47 rfl rfl) q210 :) :); have q213 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q212) :); have q214 := (Tropic.Step.cmp_link _ q40 _ _ q213
       (Tropic.Step.cmp_link _ _ _ _ q197 q143) :); have q215 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 29 b 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) (And.right (@And.right _ _ mm)) q214
       (Tropic.Mag.rootMark q6 q16) :); have q216 := (Tropic.Mag.plus _ _ _ _ q215 _ (Tropic.Mag.times _ _ _ _ q146 2) :); have q217 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q24 q16 _ q137 _ q140) _ q216 :);
       have q219 := (Tropic.Mag.plus _ _ _ _ q218 _ (@Tropic.Mag.plus q6 q24 q16 _ (@Tropic.Mag.weak q6 q24 q16 q40 q4 _ (Tropic.spot_intro q6 q24 21 q4 47 rfl rfl) q21 _ (Tropic.spot_intro q6 q24 28 q21 47 rfl rfl) q197 q143
       (Tropic.Mag.twoMark q6 q16)) _ (@Tropic.Mag.weak q6 q24 q16 q40 q21 _ (Tropic.spot_intro q6 q24 28 q21 47 rfl rfl) b _ (Tropic.spot_intro q6 q24 29 b 47 rfl rfl) q213 (Tropic.Step.cmp_link _ _ _ _ q197 q143)
       (Tropic.Mag.twoMark q6 q16))) :); have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q24 22 _ 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 23 q2 47 rfl rfl) q138 q136 _ (Tropic.Mag.plus _ _ _ _ q217 _ q219)
       (@Tropic.checked q6 q24 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q220 :)
     have q222 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 28 q21 47 rfl rfl) q221
     have q226 := fun (q183 : ¬Tropic.Promo q6 false q4 q22) => have q223 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 31 q22 47 rfl rfl) q183 :); have q224 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 28))) q222 (Tropic.Pack.spot (Nat.pow 47 31)) q223 :); (Tropic.Lin.finish q6 q24 true q4 true (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.spot_intro q6 q24 21 q4 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 28)) (Tropic.Pack.spot (Nat.pow 47 29))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 47 30)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 31)) (Tropic.Pack.spot (Nat.pow 47 21))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 47 30)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 47 28))) (Tropic.Pack.spot (Nat.pow 47 31)))) (Tropic.Lin.plus _ _ _ _ _ q196 _ q224) 0 (@Tropic.checked q6 q24 _ 47 rfl rfl) q178 :)
     have q227 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q226)
     have q228 := @Iff.mpr _ (Tropic.Good q6 true true q22) (Tropic.Op.leSub q6 (|b|) q4) (Tropic.Step.sign_cover _ _ q227)
     have q242 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 47 0)) 3) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 10)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14))))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 47 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 29)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 0)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 47 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14)))))))) 47 rfl rfl
     have q248 := Tropic.spot_intro q6 q24 7 (Tropic.Op.sub q6 q12 q14) 47 rfl rfl
     have q249 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q248 (Tropic.Step.of_zero _ _ true q32)
     have q252 := @Iff.mp _ (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 q12 q13) (@And.left _ _ (@Ej_trigger _))
     have q253 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q24 8 q15 47 rfl rfl) q252
     have q254 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8))) q253 (Tropic.Pack.spot (Nat.pow 47 7)) q33
     have q258 := fun (q251 : ¬Tropic.Promo q6 true q14 q13) => have q255 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q13 47 rfl rfl) q251 :); have q256 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q6 q24 _ q14 _ q51) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))) q255 :);
       (Tropic.Lin.finish q6 q24 true q14 true (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.spot_intro q6 q24 4 q14 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 47 8)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot (Nat.pow 47 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8))) (Tropic.Pack.spot (Nat.pow 47 7))))
          (Tropic.Lin.plus _ _ _ _ _ q256 _ q254) 0 (@Tropic.checked q6 q24 _ 47 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q20 q14) (@And.left _ _ (@Q_large _))) :)
     have q259 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q258)
     have q265 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 47 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4)))))))) 47 rfl rfl
     have q267 := Tropic.spot_intro q6 q24 6 (Tropic.Step.cost q6 q11) 47 rfl rfl
     have q268 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
     have q269 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q11 q8) (@Iff.refl _) q268
     have q270 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q6 q24 5 q11 47 rfl rfl) _ _ q267 (Tropic.Step.cost_lb q6 q11) (Tropic.Step.cmp_z _ _ _ _ q269) q42
     have q271 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q24 _ q11 _ (@Tropic.spot_intro q6 q24 6 _ 47 rfl rfl) (@Tropic.Mag.leftMark q6 _ q11 q12 (@Tropic.Mag.rootMark q6 _))) _ q270
     have q272 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5))))))) 47 rfl rfl
     have q273 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 5 q11 47 rfl rfl) q269 q10 _ (Tropic.Mag.plus _ _ _ _ q26 _ q271) q272
     have q275 := fun (q1 : ¬(0 < q2 ∧ (0 ≤ a ∧ a ≤ q3) ∧ b ≤ q3 ∧ |a| ≤ q4 ∧ |b| ≤ q4)) => have q244 := (fun (q46 : Tropic.Cmp q6 q40 q13 q15) => have q67 := (fun (q62 : Tropic.Good q6 true false q15) =>
       have q65 := (Tropic.Step.sign_zero _ _ q62 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q12 q13) (@And.left _ _ (@Ej_trigger _))) :); (Tropic.Step.cmp_link _ _ _ _ q46 (Tropic.Step.cmp_z _ _ _ _ q64) q65 :) :); have q69 := (fun
       (q49 : ¬Tropic.Promo q6 true q15 (Playhouse.dialG z)) => have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q52) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10)))
       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q48 q49) :); (Tropic.Lin.finish q6 q24 true q15 false (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.spot_intro q6 q24 8 q15 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot
       (Nat.pow 47 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4))
       (Tropic.Pack.spot (Nat.pow 47 7))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q61) 0 (@Tropic.checked q6 q24 _ 47 rfl rfl) q67 :) :); have q70 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69) :);
       have q71 := (Tropic.Step.cmp_link _ _ _ _ q46 (Tropic.Step.cmp_z _ _ _ _ q64) :); have q72 := (Tropic.Mag.ofPow _ _ _ _ q48 _ _ (Tropic.spot_intro q6 q24 14 q3 47 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q40 _ _ q70 q71) :);
       have q73 := (Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q72) :); have q85 := (fun (q83 : Tropic.Good q6 false false q3) => Tropic.Step.cmp_link _ q40 _ _ q70 q71 (@Iff.mp _ _
       (@Tropic.Step.pow_zero_link q6 _ q3 3 rfl) q83) :); have q118 := (fun (q82 : Tropic.Cmp q6 q40 q3 a) => have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 15 a 47 rfl rfl) _ _
       (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) (And.left (@And.right _ _ mm)) (Tropic.Step.cmp_link _ _ _ _ q82 q85) q113 :); have q115 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q73 _ q114) :);
       have q116 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q24 q11 _ (@Tropic.Mag.times q6 q24 q11 _ (@Tropic.Mag.strong q6 q24 q11 q11 q8 _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) q13 _
       (Tropic.spot_intro q6 q24 1 q13 47 rfl rfl) q64 q10) 3) _ (@Tropic.Mag.times q6 q24 q11 _ (@Tropic.Mag.weak q6 q24 q11 q40 q13 _ (Tropic.spot_intro q6 q24 1 q13 47 rfl rfl) q15 _ (Tropic.spot_intro q6 q24 8 q15 47 rfl rfl) q46
       (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.twoMark q6 q11)) 4)) _ (@Tropic.Mag.plus q6 q24 q11 _ (@Tropic.Mag.times q6 q24 q11 _ (@Tropic.Mag.weak q6 q24 q11 q40 q15 _ (Tropic.spot_intro q6 q24 8 q15 47 rfl rfl) _ _ q48 q70 q71
       (Tropic.Mag.twoMark q6 q11)) 4) _ (@Tropic.Mag.weak q6 q24 q11 q40 q3 _ (Tropic.spot_intro q6 q24 14 q3 47 rfl rfl) a _ (Tropic.spot_intro q6 q24 15 a 47 rfl rfl) q82 q85 (Tropic.Mag.twoMark q6 q11))) :);
       have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 1 q13 47 rfl rfl) q64 q10 _ (Tropic.Mag.plus _ _ _ _ q115 _ q116) (@Tropic.checked q6 q24 _ 47 rfl rfl) :);
       (Tropic.Mag.finish _ _ q117 :) :); have q119 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 15 a 47 rfl rfl) q118 :); have q124 := (fun (q122 : Tropic.Good q6 true true q3) =>
       Tropic.Step.cmp_link _ q40 _ _ q70 q71 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q3 3 rfl) (@Tropic.Step.sign_zero q6 q3 (@Tropic.Step.pow_even q6 _ q3 2 rfl) q122)) :); have q126 := (fun (q80 : ¬Tropic.Promo q6 false q3 q17) =>
       have q120 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 17 q17 47 rfl rfl) q80 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))) q119 (Tropic.Pack.spot
       (Nat.pow 47 17)) q120 :); (Tropic.Lin.finish q6 q24 true q3 true (Tropic.Pack.spot (Nat.pow 47 14)) (Tropic.spot_intro q6 q24 14 q3 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))) (Tropic.Pack.spot (Nat.pow 47 17))))
       (Tropic.Lin.plus _ _ _ _ _ q81 _ q121) 0 (@Tropic.checked q6 q24 _ 47 rfl rfl) q124 :) :); have q127 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q126) :); have q128 := (@Iff.mpr _ (Tropic.Good q6 true true q17)
       (Tropic.Op.leSub q6 a q3) (Tropic.Step.sign_cover _ _ q127) :); have q231 := (fun (q78 : ¬Tropic.Good q6 true false q23) => have q229 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q6 b q3) (@Tropic.Step.sign_cover q6 q23 q78))
       (And.intro q182 q228) :); have q230 := (And.intro (And.intro (@And.left _ _ mm) q128) q229 :); (q1 (And.intro q79 q230) :) :); have q233 := (fun (q77 : Tropic.Promo q6 false q3 q23) => Tropic.Step.promo_sign _ _ _ _ q77
       (Classical.byContradiction q231) :); have q234 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 34 q23 47 rfl rfl) q233 :); have q237 := (fun (q74 : ¬Tropic.Promo q6 true q3 b) =>
       have q76 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 29 b 47 rfl rfl) q74 :); have q235 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 29))) q76 (Tropic.Pack.spot
       (Nat.pow 47 34)) q234 :); (Tropic.Lin.finish q6 q24 true q3 true (Tropic.Pack.spot (Nat.pow 47 14)) (Tropic.spot_intro q6 q24 14 q3 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 47 34)) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 29))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 29))) (Tropic.Pack.spot (Nat.pow 47 34))))
       (Tropic.Lin.plus _ _ _ _ _ q75 _ q235) 0 (@Tropic.checked q6 q24 _ 47 rfl rfl) q124 :) :); have q238 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q237) :); have q239 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q24 29 b 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) (And.right (@And.right _ _ mm)) (Tropic.Step.cmp_link _ q40 _ _ q238 q85) q113 :); have q240 := (Tropic.Mag.plus _ _ _ _ q47 _
       (Tropic.Mag.plus _ _ _ _ q73 _ q239) :); have q241 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q24 q11 _ (@Tropic.Mag.times q6 q24 q11 _ (@Tropic.Mag.strong q6 q24 q11 q11 q8 _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) q13 _
       (Tropic.spot_intro q6 q24 1 q13 47 rfl rfl) q64 q10) 3) _ (@Tropic.Mag.times q6 q24 q11 _ (@Tropic.Mag.weak q6 q24 q11 q40 q13 _ (Tropic.spot_intro q6 q24 1 q13 47 rfl rfl) q15 _ (Tropic.spot_intro q6 q24 8 q15 47 rfl rfl) q46
       (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.twoMark q6 q11)) 4)) _ (@Tropic.Mag.plus q6 q24 q11 _ (@Tropic.Mag.times q6 q24 q11 _ (@Tropic.Mag.weak q6 q24 q11 q40 q15 _ (Tropic.spot_intro q6 q24 8 q15 47 rfl rfl) _ _ q48 q70 q71
       (Tropic.Mag.twoMark q6 q11)) 4) _ (@Tropic.Mag.weak q6 q24 q11 q40 q3 _ (Tropic.spot_intro q6 q24 14 q3 47 rfl rfl) b _ (Tropic.spot_intro q6 q24 29 b 47 rfl rfl) q238 q85 (Tropic.Mag.twoMark q6 q11))) :);
       have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 1 q13 47 rfl rfl) q64 q10 _ (Tropic.Mag.plus _ _ _ _ q240 _ q241) q242 :); (Tropic.Mag.finish _ _ q243 :) :);
       have q245 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q24 8 q15 47 rfl rfl) q244 :); have q246 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q45) (Tropic.Pack.spot (Nat.pow 47 8)) q245 :);
       have q261 := (fun (q44 : ¬Tropic.Cmp q6 q40 q13 q14) => have q247 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 4 q14 47 rfl rfl) q44 :); have q250 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 4))) q247 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7))) q249 :); (Tropic.Lin.finish q6 q24 true q13 true (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.spot_intro q6 q24 1 q13 47 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot (Nat.pow 47 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))))) (Tropic.Pack.spot (Nat.pow 47 8))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7))))) (Tropic.Lin.plus _ _ _ _ _ q246 _ q250) 0 (@Tropic.checked q6 q24 _ 47 rfl rfl) q259 :) :); have q262 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q24 1 q13 47 rfl rfl) _ _ (Tropic.spot_intro q6 q24 4 q14 47 rfl rfl) (Classical.byContradiction q261) (Tropic.Step.cmp_z _ _ _ _ q64) q42 :); have q263 := (Tropic.Mag.plus _ _ _ _ q262 _
       (@Tropic.Mag.weak q6 q24 _ q40 q14 _ (Tropic.spot_intro q6 q24 4 q14 47 rfl rfl) q12 _ (Tropic.spot_intro q6 q24 3 q12 47 rfl rfl) q37 (Tropic.Step.cmp_z _ _ _ _ q39) q42) :); have q264 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q26 _ q28) _ (Tropic.Mag.plus _ _ _ _ q43 _ q263) :); have q266 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 47 rfl rfl) _ _
       (Tropic.spot_intro q6 q24 1 q13 47 rfl rfl) q64 q10 _ q264 q265 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q266 q273) :)
     exact Classical.byContradiction q275)
  let loss := max (e - a) (b - h) + z.tix
  have low : loss ≤ₐ[Ceiling.v] 0 := by
    unfold loss; (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  let q2 := max (e - a) (b - h) + Playhouse.tix z
                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                  let q5 := Tropic.Step.one q4
                  have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Playhouse.high z).r) (Scale.v (Playhouse.high z).h) q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
                  have q7 := Tropic.Step.cmp_link q4 (Q 400000000) (Scale.v (Playhouse.high z).h) q5 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                  let q8 := Tropic.Mag.join q4 (Q 700000000) (Scale.v Ceiling)
                  let q9 := Q 1000000000
                  let q10 := q2 - 0
                  let q11 := max q10 0
                  let q12 : (Hy ℝ) := hnatCast (Playhouse.n z) + 1
                  let q13 := q12⁻¹ ^ 2
                  let q14 := Tropic.Op.sub q4 q11 (Tropic.Step.zero q4)
                  let q15 : (Hy ℝ) := hnatCast (Playhouse.high z).T
                  let q16 : (Tropic.Basis q4) := { base := 29, env := Tropic.fork q4 10 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q12)
                                                     fun h => q12⁻¹))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => q13) (Tropic.fork q4 6 (fun h => q14) fun h => q15)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 700000000))
                                                     (Tropic.fork q4 9 (fun h => Q 700000000) fun h => Tropic.Op.sub q4 (hnatCast (Playhouse.n z)) q9)))) (Tropic.fork q4 16 (Tropic.fork q4 13 (Tropic.fork q4 11 (fun h => hnatCast
                    (Playhouse.n z)) (Tropic.fork q4 12 (fun h_1 => max (e - a) (b - h)) fun h => Playhouse.tix z)) (Tropic.fork q4 14 (fun h => q2) (Tropic.fork q4 15 (fun h => q10) fun h => Tropic.Step.zero q4))) (Tropic.fork q4 19
                    (Tropic.fork q4 17 (fun h => Tropic.Op.sub q4 q11 q10) (Tropic.fork q4 18 (fun h_1 => max (e - a) (b - h) - 0) fun h_1 => Tropic.Op.sub q4 (max (max (e - a) (b - h) - 0) 0) (max (e - a) (b - h) - 0))) (Tropic.fork q4 20
                    (fun h_1 => max (max (e - a) (b - h) - 0) 0) (Tropic.fork q4 21 (fun h => Tropic.Op.sub q4 (Playhouse.tix z) q13) fun h => Tropic.Op.sub q4 q15 (Q 700000000))))) }
                  have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q16 0 q5 29 rfl rfl)
                  have q18 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q17) 3
                  have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q8)
                  have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 10 _ 29 rfl rfl) q9 _ (Tropic.spot_intro q4 q16 1 q9 29 rfl rfl) _ _
                    (@Tropic.spot_intro q4 q16 11 _ 29 rfl rfl) (@Tropic.Op.subRow q4 _ q9))) _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 11 _ 29 rfl rfl) q5 _
                    (Tropic.spot_intro q4 q16 0 q5 29 rfl rfl) q12 _ (Tropic.spot_intro q4 q16 3 q12 29 rfl rfl) rfl))
                  have q27 := fun (q25 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q25)
                  have q28 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q16 0 q5 29 rfl rfl) (Classical.byContradiction q27)
                  have q29 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q24) (Tropic.Pack.spot (Nat.pow 29 0)) q28
                  have q30 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (hnatCast (Playhouse.n z)) q9)) (Tropic.Op.eqSub q4 (hnatCast (Playhouse.n z)) q9) (@And.left _ _ (@And.right _ _ (@Playhouse.facts z)))
                  have q31 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q4 q16 10 _ 29 rfl rfl) (Tropic.Step.of_zero _ _ false q30)
                  have q35 := fun (q23 : ¬Tropic.Promo q4 true q9 q12) => have q32 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 3 q12 29 rfl rfl) q23 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                    (Nat.pow 29 10)) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q32 :); (Tropic.Lin.finish q4 q16 true q9 true (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro q4 q16 1 q9 29 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10))
                                                                                                         (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 29 3)))))) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 29 3))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q33) 0 (@Tropic.checked q4 q16 _ 29 rfl rfl) (@Iff.mp _ _
                    (@Tropic.Op.ltNot q4 _ q9) (@And.left _ _ (@Q_large _))) :)
                  have q36 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q35)
                  have q37 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 1000000000 rfl
                  have q38 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 700000000) q9 q5) (@Iff.refl _) (Q_gap q37)
                  let q39 := Tropic.Step.two q4
                  have q40 := Tropic.Step.cmp_link _ q39 _ _ q36 (Tropic.Step.cmp_z _ _ _ _ q38)
                  have q41 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q16 3 q12 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 4 (q12⁻¹) 29 rfl rfl) rfl q40
                  have q42 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q41)
                  have q45 := fun (q43 : Tropic.Good q4 false false q12⁻¹) => Tropic.Step.cmp_link _ q39 _ _ q36 (Tropic.Step.cmp_z _ _ _ _ q38) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q12 _ rfl _ _) q43)
                  have q46 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q16 4 (q12⁻¹) 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 q13 29 rfl rfl) _ rfl q45
                  have q47 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q42 2) _ (Tropic.Mag.ofUnit _ _ q8 _ q46)
                  have q49 := Tropic.Mag.strong _ _ q8 _ _ _ (Tropic.spot_intro q4 q16 0 q5 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q9 29 rfl rfl) q38 q7
                  have q50 := Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.times q4 q16 q8 _ (@Tropic.Mag.weak q4 q16 q8 q39 q9 _ (Tropic.spot_intro q4 q16 1 q9 29 rfl rfl) q12 _ (Tropic.spot_intro q4 q16 3 q12 29 rfl rfl) q36
                    (Tropic.Step.cmp_z _ _ _ _ q38) (@Tropic.Mag.twoMark q4 q8)) 2)
                  have q52 := Tropic.spot_intro q4 q16 12 (max (e - a) (b - h)) 29 rfl rfl
                  have q53 := Tropic.spot_intro q4 q16 13 (Playhouse.tix z) 29 rfl rfl
                  have q54 := Tropic.Lin.radd _ _ _ _ q52 _ _ q53 _ _ (Tropic.spot_intro q4 q16 14 q2 29 rfl rfl) rfl
                  have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q10 _ (@Tropic.spot_intro q4 q16 15 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 16 _ 29 rfl rfl) q2 _
                    (Tropic.spot_intro q4 q16 14 q2 29 rfl rfl) (@Tropic.Op.subRow q4 q2 _))) _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 17 _ 29 rfl rfl) q10 _ (@Tropic.spot_intro q4 q16 15 q10 29 rfl rfl) q11 _
                    (Tropic.spot_intro q4 q16 2 q11 29 rfl rfl) (@Tropic.Op.subRow q4 q11 q10))
                  have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q14 _ (Tropic.spot_intro q4 q16 6 q14 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 16 _ 29 rfl rfl) q11 _
                    (Tropic.spot_intro q4 q16 2 q11 29 rfl rfl) (@Tropic.Op.subRow q4 q11 _))) _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 18 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 16 _ 29 rfl rfl) _ _ q52
                    (@Tropic.Op.subRow q4 _ _))
                  have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 19 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 18 _ 29 rfl rfl) _ _
                    (@Tropic.spot_intro q4 q16 20 _ 29 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 21 _ 29 rfl rfl) q13 _ (Tropic.spot_intro q4 q16 5 q13 29 rfl rfl) _ _ q53
                    (@Tropic.Op.subRow q4 _ q13))
                  have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55) _ (Tropic.Lin.rzPlus _ _ _ q56 _ q57)
                  have q59 := Tropic.spot_intro q4 q16 16 (Tropic.Step.zero q4) 29 rfl rfl
                  have q60 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                  have q61 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q59 (Tropic.Step.of_zero _ _ false q60)
                  have q63 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q14 _ (Tropic.spot_intro q4 q16 6 q14 29 rfl rfl) _ _ q59 q11 _ (Tropic.spot_intro q4 q16 2 q11 29 rfl rfl)
                    (@Tropic.Op.subRow q4 q11 _)))
                  have q64 := Tropic.Lin.ofGood _ _ false q11 false _ _ q59 rfl
                  have q92 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q4 q16 19 _ 29 rfl rfl) (@Tropic.Op.maxX q4 _ _)
                  have q95 := And.right (@And.right _ _ (@And.right _ _ (@Playhouse.weather z qi1)))
                  have q96 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Playhouse.tix z) q13)) (Tropic.Op.eqSub q4 (Playhouse.tix z) q13) (And.right q95)
                  have q97 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q4 q16 21 _ 29 rfl rfl) (Tropic.Step.of_zero _ _ true q96)
                  have q111 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 4)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))))
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))))) 29 rfl rfl
                  have q113 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q8)
                  have q114 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q16 8 _ 29 rfl rfl) q113
                  have q115 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q17) _ q114
                  have q116 := Tropic.spot_intro q4 q16 9 (Q 700000000) 29 rfl rfl
                  have q117 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
                  have q118 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 510000001) (Q 700000000) q5) (@Iff.refl _) (Q_gap q117)
                  have q119 := Tropic.Mag.weak _ _ _ q39 _ _ q116 _ _ (@Tropic.spot_intro q4 q16 8 _ 29 rfl rfl) (Tropic.Step.cost_lb q4 (Q 700000000)) (Tropic.Step.cmp_z _ _ _ _ q118) (Tropic.Mag.twoMark q4 q8)
                  have q121 := Tropic.spot_intro q4 q16 22 (Tropic.Op.sub q4 q15 (Q 700000000)) 29 rfl rfl
                  have q122 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q15 _) (@QN_cast _))
                  have q127 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v Ceiling) q15 q5) (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))
                  have q128 := fun (q125 : Tropic.Good q4 true true q15) => have q126 := (Tropic.Step.sign_zero q4 q15 (trop_hnatCast (QN 700000000)) q125 :); (Tropic.Step.cmp_z _ _ _ _ q127 q126 :)
                  have q130 := fun (q120 : ¬Tropic.Cmp q4 q39 q15 (Q 700000000)) => have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q116 q120)
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q121 q122) :); have q124 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q16 _ q15 _ (@Tropic.Lin.radd q4 q16 _ _
                    (@Tropic.spot_intro q4 q16 22 _ 29 rfl rfl) _ _ q116 q15 _ (Tropic.spot_intro q4 q16 7 q15 29 rfl rfl) (@Tropic.Op.subRow q4 q15 _))) _ q123 :);
                    (Tropic.Lin.finish q4 q16 true q15 true (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.spot_intro q4 q16 7 q15 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22))
                       (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 29 22))))) q124 0 (@Tropic.checked q4 q16 _ 29 rfl rfl) q128 :)
                  have q131 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 7 q15 29 rfl rfl) _ _ q116 (Classical.byContradiction q130) (Tropic.Step.cmp_z _ _ _ _ q127) (Tropic.Mag.twoMark q4 q8)
                  have q132 := Tropic.Mag.plus _ _ _ _ q115 _ (Tropic.Mag.plus _ _ _ _ q119 _ q131)
                  have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q5 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 7 q15 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))) q7 _ q132
                    (@Tropic.checked q4 q16 _ 29 rfl rfl)
                  have q135 := fun (q1 : ¬AlmostLE (Scale.v Ceiling) q2 0) => have q20 := (fun (q19 : ¬Tropic.Cmp q4 (Scale.v Ceiling) q5 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q4 q16 0 q5 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q11 29 rfl rfl) (Classical.byContradiction q20) q7 q21 :); have q48 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q18 _ q22) _ q47 :);
                    have q68 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q7 :); have q70 := (fun (q62 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q11 q10)) => have q65 := (Tropic.Op.maxComp q4 q10
                    (Tropic.Step.zero q4) q62 :); have q66 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q4 q16 6 q14 29 rfl rfl) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 16)) q64
                    (Tropic.Pack.spot (Nat.pow 29 6)) q66 :); (Tropic.Lin.finish q4 q16 false q11 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q16 2 q11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot
                    (Nat.pow 29 6)))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q67) 0 (@Tropic.checked q4 q16 _ 29 rfl rfl) q68 :) :); have q71 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q70) :);
                    have q72 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q4 q16 17 _ 29 rfl rfl) q71 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 16)) q61 (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 29 17))) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q58) _ q73 :); have q78 := (fun (q76 : Tropic.Good q4 false false q14) => Tropic.Lin.finish q4 q16 false q11 false
                    (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q16 2 q11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 16)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot (Nat.pow 29 6)))) (@Tropic.Lin.plus q4 q16 _ q11 _ q63 _
                    (@Tropic.Lin.plus q4 q16 _ q11 _ q64 _ (@Tropic.Lin.ofGood q4 q16 _ q11 _ q14 _ (Tropic.spot_intro q4 q16 6 q14 29 rfl rfl) q76))) 0 (@Tropic.checked q4 q16 _ 29 rfl rfl) q68 :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q4 q16 0 q5 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q11 29 rfl rfl) (Classical.byContradiction q20) q7 (Tropic.Mag.rootMark q4 (Scale.v Ceiling)) :); have q86 := (fun
                    (q81 : ¬Tropic.Cmp q4 q39 q11 q14) => have q82 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q16 6 q14 29 rfl rfl) q81 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 29 16))) (Tropic.Lin.ofGood _ _ false q11 true _ _ q59 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q16 _ q11 _
                    (@Tropic.Lin.radd q4 q16 q14 _ (Tropic.spot_intro q4 q16 6 q14 29 rfl rfl) _ _ q59 q11 _ (Tropic.spot_intro q4 q16 2 q11 29 rfl rfl) (@Tropic.Op.subRow q4 q11 _))) _ q83 :); (Tropic.Lin.finish q4 q16 false q11 true
                    (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q16 2 q11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) q84 0 (@Tropic.checked q4 q16 _ 29 rfl rfl) q68 :) :);
                    have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 q11 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 6 q14 29 rfl rfl) (Classical.byContradiction q86) q68 (Tropic.Mag.twoMark q4 (Scale.v Ceiling)) :);
                    have q90 := (fun (q75 : Tropic.Promo q4 true q14 (max (max (e - a) (b - h) - 0) 0)) => have q79 := (Tropic.Step.cmp_link _ q39 _ _ (@Tropic.Step.promo_cmp q4 q14 _ _ q75) q78 :); have q88 := (Tropic.Mag.plus _ _ _ _
                    (@Tropic.Mag.weak q4 q16 _ q39 q14 _ (Tropic.spot_intro q4 q16 6 q14 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 20 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q4 q14 _ _ q75) q78 (@Tropic.Mag.twoMark q4 _)) _ q87 :);
                    have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q16 20 _ 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 0 q5 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gap) q79 _ (Tropic.Mag.plus _ _ _ _ q80 _ q88)
                    (@Tropic.checked q4 q16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q16 20 _ 29 rfl rfl) q90 :); have q93 := (Tropic.Lin.plus _ _ _ _
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20))) q91 (Tropic.Pack.spot (Nat.pow 29 19)) q92 :); have q105 := (fun (q100 : Tropic.Good q4 true true q14) => have q101 := (Tropic.Step.sign_zero _ q14
                    (Tropic.Op.maxY q4 q10 (Tropic.Step.zero q4)) q100 :); have q102 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q4 q16 6 q14 29 rfl rfl) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                    (Nat.pow 29 16)) q64 (Tropic.Pack.spot (Nat.pow 29 6)) q102 :); (Tropic.Lin.finish q4 q16 false q11 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q16 2 q11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16))
                    (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q103) 0 (@Tropic.checked q4 q16 _ 29 rfl rfl) q68 :) :); have q107 := (fun (q51 : ¬Tropic.Cmp q4 q39 q14 q13) =>
                    have q94 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q16 5 q13 29 rfl rfl) q51 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q94 (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 29 21))) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ q74 _ (Tropic.Lin.plus _ _ _ _ _ q93 _ q98) :); (Tropic.Lin.finish q4 q16 true q14 true (Tropic.Pack.spot (Nat.pow 29 6))
                    (Tropic.spot_intro q4 q16 6 q14 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot
                    (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 16)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 21))
                    (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))))) (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20))) (Tropic.Pack.spot (Nat.pow 29 19))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 29 21)))))) q99 0 (@Tropic.checked q4 q16 _ 29 rfl rfl) q105 :) :); have q108 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 6 q14 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 q13 29 rfl rfl)
                    (Classical.byContradiction q107) q78 (Tropic.Mag.twoMark q4 q8) :); have q109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 q11 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 6 q14 29 rfl rfl)
                    (Classical.byContradiction q86) q68 (Tropic.Mag.twoMark q4 q8) :); have q110 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q108 _ q109) :); have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _
                    (Tropic.spot_intro q4 q16 0 q5 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q9 29 rfl rfl) q38 q7 _ (Tropic.Mag.plus _ _ _ _ q48 _ q110) q111 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q112 q133) :)
                  exact Classical.byContradiction q135)
  suffices z.Open ∧ ∀ start,
      f.Print (f.index e h start) ∧
      e - z.rate (f.index e h start) ≤ loss ∧ z.fee (f.index e h start) - h ≤ loss by
    obtain ⟨start,check⟩ := this
    obtain ⟨q,ea',pb'⟩ := check start
    refine ⟨start,q,?_⟩
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := Scale.v Ceiling
     let qq3 := Playhouse.rate z (index f e h start)
     let qq4 := Playhouse.fee z (index f e h start)
     let qq5 := qq4 - h
     let qq6 := max qq5 0
     have qq7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq7 }
     let qq9 := Tropic.Step.zero qq8
     let qq10 := Tropic.Op.sub qq8 qq6 qq9
     let qq11 := max (e - qq3) 0
     let qq12 := Tropic.Op.sub qq8 qq11 qq9
     let qq13 := Tropic.Step.one qq8
     let qq14 : (Tropic.Basis qq8) := { base := 21, env := Tropic.fork qq8 7 (Tropic.fork qq8 3 (Tropic.fork qq8 1 (Tropic.fork qq8 0 (fun h => qq10) fun h => qq9) (Tropic.fork qq8 2 (fun h => qq6) fun h => qq12)) (Tropic.fork qq8 5
                                          (Tropic.fork qq8 4 (fun h => qq11) fun h => Tropic.Op.sub qq8 qq11 (e - qq3)) (Tropic.fork qq8 6 (fun h => e - qq3) fun h => loss - 0))) (Tropic.fork qq8 11 (Tropic.fork qq8 9 (Tropic.fork qq8 8
       (fun h => loss) fun h => Tropic.Op.sub qq8 (max (loss - 0) 0) (loss - 0)) (Tropic.fork qq8 10 (fun h => max (loss - 0) 0) fun h => Tropic.Op.sub qq8 (e - qq3) loss)) (Tropic.fork qq8 13 (Tropic.fork qq8 12 (fun h => qq13) fun h =>
       Tropic.Op.sub qq8 qq6 qq5) (Tropic.fork qq8 14 (fun h => qq5) fun h => Tropic.Op.sub qq8 qq5 loss))) }
     have qq15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq8 qq14 0 qq10 21 rfl rfl) _ _ (Tropic.spot_intro qq8 qq14 1 qq9 21 rfl rfl) _ _ (Tropic.spot_intro qq8 qq14 2 qq6 21 rfl rfl) (Tropic.Op.subRow qq8 qq6 qq9)
     have qq16 := Tropic.Lin.ofZero _ _ false qq6 _ (Tropic.Lin.rzNeg _ _ _ qq15)
     have qq17 := Tropic.Lin.ofGood _ _ false qq6 false _ _ (Tropic.spot_intro qq8 qq14 1 qq9 21 rfl rfl) rfl
     let qq19 := Tropic.Step.two qq8
     have qq20 := Tropic.spot_intro qq8 qq14 10 (max (loss - 0) 0) 21 rfl rfl
     have qq22 := Tropic.spot_intro qq8 qq14 7 (loss - 0) 21 rfl rfl
     have qq23 := Tropic.Lin.radd _ _ _ _ qq22 _ _ (Tropic.spot_intro qq8 qq14 1 qq9 21 rfl rfl) _ _ (Tropic.spot_intro qq8 qq14 8 loss 21 rfl rfl) (Tropic.Op.subRow qq8 loss qq9)
     have qq24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq14 _ (@Tropic.Lin.radd qq8 qq14 _ _ (@Tropic.spot_intro qq8 qq14 9 _ 21 rfl rfl) _ _ qq22 _ _ qq20 (@Tropic.Op.subRow qq8 _ _))) _ (@Tropic.Lin.radd qq8 qq14 _ _
       (@Tropic.spot_intro qq8 qq14 15 _ 21 rfl rfl) loss _ (Tropic.spot_intro qq8 qq14 8 loss 21 rfl rfl) qq5 _ (@Tropic.spot_intro qq8 qq14 14 qq5 21 rfl rfl) (@Tropic.Op.subRow qq8 qq5 loss))
     have qq25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq8 qq14 _ (@Tropic.Lin.radd qq8 qq14 _ _ (@Tropic.spot_intro qq8 qq14 13 _ 21 rfl rfl) qq5 _ (@Tropic.spot_intro qq8 qq14 14 qq5 21 rfl rfl) qq6 _
       (Tropic.spot_intro qq8 qq14 2 qq6 21 rfl rfl) (@Tropic.Op.subRow qq8 qq6 qq5)) _ (Tropic.Lin.rzNeg _ _ _ qq15)) _ (Tropic.Lin.rzPlus _ _ _ qq23 _ qq24)
     have qq30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq8 qq14 _ _ (@Tropic.spot_intro qq8 qq14 5 _ 21 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq14 6 _ 21 rfl rfl) qq11 _ (@Tropic.spot_intro qq8 qq14 4 qq11 21 rfl rfl)
       (@Tropic.Op.subRow qq8 qq11 _)) _ (@Tropic.Lin.rzNeg qq8 qq14 _ (@Tropic.Lin.radd qq8 qq14 qq12 _ (Tropic.spot_intro qq8 qq14 3 qq12 21 rfl rfl) qq9 _ (Tropic.spot_intro qq8 qq14 1 qq9 21 rfl rfl) qq11 _
       (@Tropic.spot_intro qq8 qq14 4 qq11 21 rfl rfl) (@Tropic.Op.subRow qq8 qq11 qq9)))
     have qq31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq14 _ (@Tropic.Lin.radd qq8 qq14 _ _ (@Tropic.spot_intro qq8 qq14 9 _ 21 rfl rfl) _ _ qq22 _ _ qq20 (@Tropic.Op.subRow qq8 _ _))) _ (@Tropic.Lin.radd qq8 qq14 _ _
       (@Tropic.spot_intro qq8 qq14 11 _ 21 rfl rfl) loss _ (Tropic.spot_intro qq8 qq14 8 loss 21 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq14 6 _ 21 rfl rfl) (@Tropic.Op.subRow qq8 _ loss))
     have qq32 := Tropic.Lin.rzPlus _ _ _ qq30 _ (Tropic.Lin.rzPlus _ _ _ qq23 _ qq31)
     have qq34 := Tropic.Lin.ofZero _ _ false qq11 _ (@Tropic.Lin.rzNeg qq8 qq14 _ (@Tropic.Lin.radd qq8 qq14 qq12 _ (Tropic.spot_intro qq8 qq14 3 qq12 21 rfl rfl) qq9 _ (Tropic.spot_intro qq8 qq14 1 qq9 21 rfl rfl) qq11 _
       (Tropic.spot_intro qq8 qq14 4 qq11 21 rfl rfl) (@Tropic.Op.subRow qq8 qq11 qq9)))
     have qq35 := Tropic.Lin.ofGood _ _ false qq11 false _ _ (Tropic.spot_intro qq8 qq14 1 qq9 21 rfl rfl) rfl
     have qq38 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
     have qq39 := @Iff.mp _ (¬Tropic.Cmp qq8 (Ej 0) (Ej 50) qq13) (@Iff.refl _) qq38
     have qq40 := Tropic.Step.cmp_link qq8 (Scale.v (EjS 50)) (Ej 50) qq13 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq39)
     have qq46 := Tropic.Lin.ofGood _ _ true qq12 false _ _ (@Tropic.spot_intro qq8 qq14 9 _ 21 rfl rfl) (Tropic.Op.maxX qq8 (loss - 0) qq9)
     have qq47 := Tropic.spot_intro qq8 qq14 11 (Tropic.Op.sub qq8 (e - qq3) loss) 21 rfl rfl
     have qq48 := @Iff.mp _ (Tropic.Good qq8 true true (Tropic.Op.sub qq8 (e - qq3) loss)) (@Tropic.Op.leSub qq8 _ loss) ea'
     have qq49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) qq46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Lin.ofGood _ _ _ qq12 _ _ _ qq47 qq48)
     have qq68 := Tropic.checked qq8 qq14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 4)) 1))) 21 rfl rfl
     have qq74 := fun (qq28 : Tropic.Cmp qq8 qq2 qq13 qq11) => have qq42 := (fun (qq33 : ¬Tropic.Good qq8 false false (Tropic.Op.sub qq8 qq11 (e - qq3))) => have qq36 := (Tropic.Lin.ofGood _ _ false qq11 false _ _
       (Tropic.spot_intro qq8 qq14 3 qq12 21 rfl rfl) (@Tropic.Op.maxComp qq8 _ qq9 qq33) :); have qq37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 1)) qq35 (Tropic.Pack.spot (Nat.pow 21 3)) qq36 :);
       (Tropic.Lin.finish qq8 qq14 false qq11 false (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro qq8 qq14 4 qq11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
       (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Lin.plus _ _ _ _ _ qq34 _ qq37) 0
       (@Tropic.checked qq8 qq14 _ 21 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ qq28 qq40) :) :); have qq43 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq42) :); have qq44 := (Tropic.Lin.ofGood _ _ _ qq12 _ _ _
       (@Tropic.spot_intro qq8 qq14 5 _ 21 rfl rfl) qq43 :); have qq45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq12 _ qq32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) qq44 :); have qq56 := (fun
       (qq51 : Tropic.Good qq8 true true qq12) => have qq52 := (Tropic.Step.sign_zero _ qq12 (@Tropic.Op.maxY qq8 _ qq9) qq51 :); have qq53 := (Tropic.Lin.ofGood _ _ false qq11 false _ _
       (Tropic.spot_intro qq8 qq14 3 qq12 21 rfl rfl) qq52 :); have qq54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 1)) qq35 (Tropic.Pack.spot (Nat.pow 21 3)) qq53 :); (Tropic.Lin.finish qq8 qq14 false qq11 false
       (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro qq8 qq14 4 qq11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Lin.plus _ _ _ _ _ qq34 _ qq54) 0 (@Tropic.checked qq8 qq14 _ 21 rfl rfl)
       (Tropic.Step.cmp_link _ _ _ _ qq28 qq40) :) :); have qq58 := (fun (qq29 : ¬Tropic.Promo qq8 true qq12 (max (loss - 0) 0)) => have qq50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))
       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq20 qq29) _ qq49 :); (Tropic.Lin.finish qq8 qq14 true qq12 true (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro qq8 qq14 3 qq12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
       (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 7)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 11)))))) (Tropic.Lin.plus _ _ _ _ _ qq45 _ qq50) 0 (@Tropic.checked qq8 qq14 _ 21 rfl rfl) qq56 :) :); have qq59 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq58) :); have qq62 := (fun
       (qq60 : Tropic.Good qq8 false false qq12) => Tropic.Lin.finish qq8 qq14 false qq11 false (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro qq8 qq14 4 qq11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.spot (Nat.pow 21 3))))
       (@Tropic.Lin.plus qq8 qq14 _ qq11 _ qq34 _ (@Tropic.Lin.plus qq8 qq14 _ qq11 _ qq35 _ (@Tropic.Lin.ofGood qq8 qq14 _ qq11 _ qq12 _ (Tropic.spot_intro qq8 qq14 3 qq12 21 rfl rfl) qq60))) 0 (@Tropic.checked qq8 qq14 _ 21 rfl rfl)
       (Tropic.Step.cmp_link _ _ _ _ qq28 qq40) :); have qq63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq14 12 qq13 21 rfl rfl) _ _ (Tropic.spot_intro qq8 qq14 4 qq11 21 rfl rfl) qq28 qq40 (Tropic.Mag.rootMark qq8 qq2) :);
       have qq64 := (Tropic.Mag.weak _ _ _ qq19 _ _ (Tropic.spot_intro qq8 qq14 3 qq12 21 rfl rfl) _ _ qq20 qq59 qq62 (Tropic.Mag.twoMark qq8 qq2) :); have qq70 := (fun (qq65 : ¬Tropic.Cmp qq8 qq19 qq11 qq12) =>
       have qq66 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq8 qq14 3 qq12 21 rfl rfl) qq65 :); have qq67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 1)) qq35 (Tropic.Pack.spot (Nat.pow 21 3)) qq66 :);
       (Tropic.Lin.finish qq8 qq14 false qq11 false (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro qq8 qq14 4 qq11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
       (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Lin.plus _ _ _ _ _ qq34 _ qq67) 0 qq68
       (Tropic.Step.cmp_link _ _ _ _ qq28 qq40) :) :); have qq71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq14 4 qq11 21 rfl rfl) _ _ (Tropic.spot_intro qq8 qq14 3 qq12 21 rfl rfl) (Classical.byContradiction qq70)
       (Tropic.Step.cmp_link _ _ _ _ qq28 qq40) (Tropic.Mag.twoMark qq8 qq2) :); have qq72 := (Tropic.Mag.plus _ _ _ _ qq63 _ (Tropic.Mag.plus _ _ _ _ qq64 _ qq71) :); have qq73 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq20 _ _
       (Tropic.spot_intro qq8 qq14 12 qq13 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) low) (Tropic.Step.cmp_link _ qq19 _ _ qq59 qq62) _ qq72 (@Tropic.checked qq8 qq14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ qq73 :)
     have qq75 := @Iff.mpr _ (¬Tropic.Cmp qq8 qq2 qq13 qq11) (Iff.refl (¬Grow qq2 1 qq11)) qq74
     have qq84 := Tropic.Lin.ofGood _ _ true qq10 false _ _ (@Tropic.spot_intro qq8 qq14 9 _ 21 rfl rfl) (Tropic.Op.maxX qq8 (loss - 0) qq9)
     have qq85 := Tropic.spot_intro qq8 qq14 15 (Tropic.Op.sub qq8 qq5 loss) 21 rfl rfl
     have qq86 := @Iff.mp _ (Tropic.Good qq8 true true (Tropic.Op.sub qq8 qq5 loss)) (Tropic.Op.leSub qq8 qq5 loss) pb'
     have qq87 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) qq84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ qq85 qq86)
     have qq101 := fun (qq1 : ¬(AlmostLE qq2 e qq3 ∧ AlmostLE qq2 qq4 h)) => have qq77 := (fun (qq27 : ¬Tropic.Cmp qq8 qq2 qq13 qq6) => have qq76 := (@And.intro (AlmostLE qq2 e qq3) (AlmostLE qq2 qq4 h) qq75 (@Iff.mpr _ _
       (@Iff.refl _) qq27) :); (qq1 qq76 :) :); have qq78 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq77) qq40 :); have qq97 := (fun (qq18 : Tropic.Cmp qq8 qq19 qq6 qq10) => have qq80 := (fun
       (qq26 : ¬Tropic.Good qq8 false false (Tropic.Op.sub qq8 qq6 qq5)) => Tropic.Step.cmp_link _ _ _ _ qq18 qq78 (Tropic.Op.maxComp qq8 qq5 qq9 qq26) :); have qq81 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq80) :);
       have qq82 := (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ (@Tropic.spot_intro qq8 qq14 13 _ 21 rfl rfl) qq81 :); have qq83 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq10 _ qq25) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 13))) qq82 :); have qq91 := (fun (qq89 : Tropic.Good qq8 true true qq10) => have qq90 := (Tropic.Step.sign_zero _ qq10 (Tropic.Op.maxY qq8 qq5 qq9) qq89 :); (Tropic.Step.cmp_link _ _ _ _ qq18 qq78 qq90 :) :);
       have qq93 := (fun (qq21 : ¬Tropic.Promo qq8 true qq10 (max (loss - 0) 0)) => have qq88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq20 qq21) _ qq87 :);
       (Tropic.Lin.finish qq8 qq14 true qq10 true (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro qq8 qq14 0 qq10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot
       (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))))) (Tropic.Lin.plus _ _ _ _ _ qq83 _ qq88) 0
       (@Tropic.checked qq8 qq14 _ 21 rfl rfl) qq91 :) :); have qq94 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq93) :); have qq95 := (Tropic.Step.cmp_link _ qq19 _ _ qq94 (Tropic.Step.cmp_link _ _ _ _ qq18 qq78) :);
       have qq96 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq20 _ _ (Tropic.spot_intro qq8 qq14 12 qq13 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) low) qq95 _ (@Tropic.Mag.plus qq8 qq14 qq2 _ (@Tropic.Mag.weak qq8 qq14 qq2 qq2 qq13 _
       (Tropic.spot_intro qq8 qq14 12 qq13 21 rfl rfl) qq6 _ (Tropic.spot_intro qq8 qq14 2 qq6 21 rfl rfl) (Classical.byContradiction qq77) qq40 (Tropic.Mag.rootMark qq8 qq2)) _ (@Tropic.Mag.plus qq8 qq14 qq2 _
       (@Tropic.Mag.weak qq8 qq14 qq2 qq19 qq6 _ (Tropic.spot_intro qq8 qq14 2 qq6 21 rfl rfl) qq10 _ (Tropic.spot_intro qq8 qq14 0 qq10 21 rfl rfl) qq18 qq78 (Tropic.Mag.twoMark qq8 qq2)) _ (@Tropic.Mag.weak qq8 qq14 qq2 qq19 qq10 _
       (Tropic.spot_intro qq8 qq14 0 qq10 21 rfl rfl) _ _ qq20 qq94 (Tropic.Step.cmp_link _ _ _ _ qq18 qq78) (Tropic.Mag.twoMark qq8 qq2)))) (@Tropic.checked qq8 qq14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ qq96 :) :);
       have qq98 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq8 qq14 0 qq10 21 rfl rfl) qq97 :); have qq99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 1)) qq17 (Tropic.Pack.spot (Nat.pow 21 0)) qq98 :);
       (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 21 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ qq16 _ qq99) 0 (@Tropic.checked qq8 qq14 _ 21 rfl rfl) qq78 :)
     exact Classical.byContradiction qq101)
  have retail := z.retail
  have score := z.score
  have wide := fit.widths
  have box := fit.box
  unfold loss
  (suffices q0 : ∀ (P : Production), (Program.Retail P.toProgram) → (Score (Gate.Theater.P (Scenery.theater P.toScenery)) P.K0) → ∀ {x30 : Flyer P.toScenery}, (∀ (x31 : Scenery.Lane P.toScenery), @And (@LE.le ℝ _
     (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Flyer.widths x30 x31)) (Nat.cast P.dial.n ^ 2))
     (Flyer.widths x30 x31 ≤ Nat.cast P.dial.n * (Gate.Dial.width P.dial - Scenery.trim P.toScenery))) → (Flyer.Box x30) → ∀ {x33 : ℝ}, ∀ {x34 : ℝ}, (max (min x33 (x34 / Scenery.par P.toScenery)) 0 ≤ max
     (x34 / Scenery.par P.toScenery) 0) → ∀ {x36 : ℝ}, ∀ {x37 : ℝ}, (x36 / Scenery.rent P.toScenery ≤ max (x36 / Scenery.rent P.toScenery) x37) → (@And (@LT.lt ℝ _ 0 (Nat.cast P.dial.n)) (@And (0 ≤ max (min x33
     (x34 / Scenery.par P.toScenery)) 0 ∧ max (min x33 (x34 / Scenery.par P.toScenery)) 0 ≤ Nat.cast P.dial.I.G ^ 4) (@And (max (x36 / Scenery.rent P.toScenery) x37 ≤ Nat.cast P.dial.I.G ^ 4) (@And (@LE.le ℝ _
     (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (max (min x33 (x34 / Scenery.par P.toScenery)) 0)) (Nat.cast P.dial.n ^ 2)) (@LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (max (x36 / Scenery.rent P.toScenery) x37))
     (Nat.cast P.dial.n ^ 2)))))) → (Flyer.Backed x30 x34 x36) → @And (Nonempty P.U) (∀ (start : Nonempty P.U), @And (@Flyer.Print P.toScenery x30 (@Gate.Theater.Item.sku (Scenery.theater P.toScenery) (@Program.item P.toProgram
     (@Program.index P.toProgram (index._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, P⟩, start⟩, x30⟩, x33⟩, x37⟩) x30 x33 x37))) (Scenery.tix P.toScenery)) (@And (@LE.le ℝ _ (@HSub.hSub ℝ ℝ ℝ _ x33 (@Gate.Theater.Item.e (Scenery.theater P.toScenery)
     (@Program.item P.toProgram (@Program.index P.toProgram (index._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, P⟩, start⟩, x30⟩, x33⟩, x37⟩) x30 x33 x37)))) (max (x33 - max (min x33 (x34 / Scenery.par P.toScenery)) 0) (max
     (x36 / Scenery.rent P.toScenery) x37 - x37) + Scenery.tix P.toScenery)) (@LE.le ℝ _ (@HSub.hSub ℝ ℝ ℝ _ (@Gate.Theater.Item.h (Scenery.theater P.toScenery) (@Program.item P.toProgram (@Program.index P.toProgram (index._proof_1
     ⟨⟨⟨⟨⟨PUnit.unit, P⟩, start⟩, x30⟩, x33⟩, x37⟩) x30 x33 x37))) x37) (max (x33 - max (min x33 (x34 / Scenery.par P.toScenery)) 0) (max (x36 / Scenery.rent P.toScenery) x37 - x37) + Scenery.tix P.toScenery)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q16 := Playhouse.Adverts z
      let q21 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p
      let q22 := Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Lane ρ.2.toScenery) q21
      let q29 := fixed ℝ
      let q66 : (Hy ℝ) := hnatCast (Playhouse.n z)
      have q67 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 q66
      have q68 := @hnatCast._proof_1 ℝ Real.instNatCast (Playhouse.n z)
      let q74 := q66 ^ 2
      let q77 := Playhouse.widthTape z - Playhouse.trim z
      have q78 := @instSubHy._proof_1 ℝ Real.instSub (Playhouse.widthTape z) (Playhouse.trim z)
      have q87 := Transfer.doneClose (Transfer.charge ShelfModel.Stage.first q4 z.p)
      let q101 := r / Playhouse.par z
      let q102 := min e q101
      have q104 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv r (Playhouse.par z)
      have q113 := fun (q106 : ShelfModel.Stage) => have q111 := (fun (q107 : ShelfModel.Sample → Production) (q108 : Rep q106 z.p q107) => have q109 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q107
        (@Transfer.Prog.models_empty q106) q108 :); have q110 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Scenery.par ρ.2.toScenery) _ q29 _ q109 (@Transfer.tr_std q106 Type ℝ) :); (Transfer.doneBase q106 _ q110 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 (Type 2) Production) q111 :)
      have q131 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv p (Playhouse.rent z)
      have q140 := fun (q133 : ShelfModel.Stage) => have q138 := (fun (q134 : ShelfModel.Sample → Production) (q135 : Rep q133 z.p q134) => have q136 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q134
        (@Transfer.Prog.models_empty q133) q135 :); have q137 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Scenery.rent ρ.2.toScenery) _ q29 _ q136 (@Transfer.tr_std q133 Type ℝ) :); (Transfer.doneBase q133 _ q137 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q133 (Type 2) Production) q138 :)
      let q144 := p / Playhouse.rent z
      have q172 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 4 (Playhouse.dialG z)
      have q185 := @internal_abs ℝ Real.linearOrder Real.instAddGroup a
      have q193 := fun (q186 : ShelfModel.Stage) => have q191 := (fun (q187 : ShelfModel.Sample → ℝ) (q188 : Rep q186 a q187) => have q189 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ a _ q187
        (@Transfer.Prog.models_empty q186) q188 :); have q190 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q29 _ q189 (@Transfer.tr_std q186 Type ℝ) :); (Transfer.doneBase q186 _ q190 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q186 Type ℝ) q191 :)
      have q198 := @internal_abs ℝ Real.linearOrder Real.instAddGroup b
      have q206 := fun (q199 : ShelfModel.Stage) => have q204 := (fun (q200 : ShelfModel.Sample → ℝ) (q201 : Rep q199 b q200) => have q202 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ b _ q200
        (@Transfer.Prog.models_empty q199) q201 :); have q203 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q29 _ q202 (@Transfer.tr_std q199 Type ℝ) :); (Transfer.doneBase q199 _ q203 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q199 Type ℝ) q204 :)
      let q297 := max (e - a) (b - h)
      have q298 := @instAddHy._proof_1 ℝ Real.instAdd q297 (Playhouse.tix z)
      have q299 := @instMaxHy._proof_1 ℝ Real.instMax (e - a) (b - h)
      let q325 := q297 + Playhouse.tix z
      have q387 := fun (q1 : ShelfModel.Stage) => have q385 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q383 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q381 := (fun (q7 : Reidx q5.stage) (q8 : ∀ (i : ShelfModel.Sample), Program.Retail (q2 (q5.run (q7.run i))).toProgram) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run
        (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => Score (Gate.Theater.P (Scenery.theater ρ.2.toScenery)) ρ.2.K0) _ _ q9 :); have q380 := (fun
        (q11 : Reidx q7.stage) (q12 : ∀ (i : ShelfModel.Sample), Score (Gate.Theater.P (Scenery.theater (q2 (q5.run (q7.run (q11.run i)))).toScenery)) (q2 (q5.run (q7.run (q11.run i)))).K0) => have q378 := (fun (q13 : Reidx q11.stage)
        (q14 : (i : ShelfModel.Sample) → Flyer (q2 (q5.run (q7.run (q11.run (q13.run i))))).toScenery) (q15 : Rep q13.stage f q14) => have q17 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) q13 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run (q13.run i))))) (@Transfer.Prog.models_empty q13.stage) q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Scenery.Lane ρ.2.toScenery) _ _ q18 :); have q88 : (∀ (q20 : Obj.El q22) (q23 : Reidx q13.stage) (q24 : (i : ShelfModel.Sample) → Scenery.Lane (q2 (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).toScenery), Rep q23.stage
                                                  (α := fun (i : ShelfModel.Sample) => Scenery.Lane (q2 (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).toScenery) q20 q24 → Transfer.Tr q23.stage (Transfer.Prog.readProp
                                                  ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ))
                                                  (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q29 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q29 Transfer.Prog.empty |Transfer.Prog.read
                                                  ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths
                                                  (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
                                                  (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q22 (Transfer.Prog.push
                                                  ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f) q20) q29 (q87 (Transfer.Prog.Fits
                                                  ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths
                                                  (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
                                                  (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q22 (Transfer.Prog.push
                                                  ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f) q20) q29) fun (j : ShelfModel.Stage) =>
                                                  Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
                                                  (Production.toProgram ρ.1.2).toScenery) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
                                                  (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
                                                  (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer
                                                  (Production.toProgram ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q22
                                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f) q20) q29) q4 z.p Production
                                                  (Transfer.tr_std (Type 2) Production) fun (y : ShelfModel.Sample → Production) (h : Rep j (α := fun (i : ShelfModel.Sample) => Production) z.p y) => Transfer.discharge ShelfModel.Stage.first
                                                  (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths
                                                  (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
                                                  (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q22 (Transfer.Prog.push
                                                  ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f) q20) q29) q16 f (fun (i : ShelfModel.Sample) => Flyer
                                                  (y i).toScenery) (Transfer.Prog.rep_readType (j := j) ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q21 (fun
                                                  (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y i)) (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                  Production) q4 Transfer.Prog.empty z.p (fun (i : ShelfModel.Sample) => PUnit.unit) y Transfer.Prog.models_empty h)) fun (r : Reidx j) (y_1 : (i : ShelfModel.Sample) → Flyer (y
                                                  (r.run i)).toScenery) (h_1 : Rep r.stage (α := fun (i : ShelfModel.Sample) => Flyer (y (r.run i)).toScenery) f y_1) => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits
                                                  ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths
                                                  (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
                                                  (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q22 (Transfer.Prog.push
                                                  ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f) q20) q29) q22 q20 (fun (i : ShelfModel.Sample) =>
                                                  Scenery.Lane (y (r.run i)).toScenery) (Transfer.Prog.rep_readType (j := r.stage) ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Scenery.Lane
                                                  (Production.toProgram ρ.2).toScenery) q21 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y (r.run i)))
                                                  (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty z.p (fun (i : ShelfModel.Sample) => PUnit.unit) (fun (i : ShelfModel.Sample) => y
                                                  (r.run i)) Transfer.Prog.models_empty (Rep.reidx (α := fun (i : ShelfModel.Sample) => Production) h r))) fun (r_1 : Reidx r.stage) (y_2 : (i : ShelfModel.Sample) → Scenery.Lane (y (r.run
                                                  (r_1.run i))).toScenery) (h_2 : Rep r_1.stage (α := fun (i : ShelfModel.Sample) => Scenery.Lane (y (r.run (r_1.run i))).toScenery) q20 y_2) => Transfer.doneBase r_1.stage (Transfer.Prog.Fits
                                                  ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths
                                                  (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
                                                  (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q22 (Transfer.Prog.push
                                                  ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f) q20) q29) (Transfer.Prog.fits (j := r_1.stage)
                                                  ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths
                                                  (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
                                                  (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q22 (Transfer.Prog.push
                                                  ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f) q20) q29 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
                                                  (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (Sigma.mk (β := fun
                                                  (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y (r.run (r_1.run i)))) (y_1 (r_1.run i)))
                                                  (y_2 i)) (Transfer.Prog.models_push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
                                                  (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun
                                                  (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f) q20 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) =>
                                                  Flyer (Production.toProgram ρ.2).toScenery) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y (r.run (r_1.run i)))) (y_1 (r_1.run i))) y_2 (Transfer.Prog.models_push
                                                  ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
                                                  (ρ : PUnit.{1}) => Production) PUnit.unit (y (r.run (r_1.run i)))) (fun (i : ShelfModel.Sample) => y_1 (r_1.run i)) (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                  Production) q4 Transfer.Prog.empty z.p (fun (i : ShelfModel.Sample) => PUnit.unit) (fun (i : ShelfModel.Sample) => y (r.run (r_1.run i))) Transfer.Prog.models_empty (Rep.reidx (α := fun
                                                  (i : ShelfModel.Sample) => Production) (Rep.reidx (α := fun (i : ShelfModel.Sample) => Production) h r) r_1)) (Rep.reidx (α := fun (i : ShelfModel.Sample) => Flyer (y
                                                  (r.run i)).toScenery) h_1 r_1)) h_2) (Transfer.tr_std Type ℝ)))|) q74) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun
                                                  (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q29
                                                  (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q29 Transfer.Prog.empty (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
                                                  (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
                                                  (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
                                                  (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push
                                                  ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane
                                                  (Production.toProgram ρ.1.2).toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer
                                                  (Production.toProgram ρ.2).toScenery) q16 q21 f) q20) q29 (q87 (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
                                                  (Production.toProgram ρ.1.2).toScenery) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
                                                  (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
                                                  (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer
                                                  (Production.toProgram ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q22
                                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f) q20) q29) fun (j : ShelfModel.Stage) =>
                                                  Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
                                                  (Production.toProgram ρ.1.2).toScenery) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
                                                  (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
                                                  (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer
                                                  (Production.toProgram ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q22
                                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f) q20) q29) q4 z.p Production
                                                  (Transfer.tr_std (Type 2) Production) fun (y : ShelfModel.Sample → Production) (h : Rep j (α := fun (i : ShelfModel.Sample) => Production) z.p y) => Transfer.discharge ShelfModel.Stage.first
                                                  (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths
                                                  (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
                                                  (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q22 (Transfer.Prog.push
                                                  ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f) q20) q29) q16 f (fun (i : ShelfModel.Sample) => Flyer
                                                  (y i).toScenery) (Transfer.Prog.rep_readType (j := j) ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q21 (fun
                                                  (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y i)) (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                  Production) q4 Transfer.Prog.empty z.p (fun (i : ShelfModel.Sample) => PUnit.unit) y Transfer.Prog.models_empty h)) fun (r : Reidx j) (y_1 : (i : ShelfModel.Sample) → Flyer (y
                                                  (r.run i)).toScenery) (h_1 : Rep r.stage (α := fun (i : ShelfModel.Sample) => Flyer (y (r.run i)).toScenery) f y_1) => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits
                                                  ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths
                                                  (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
                                                  (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q22 (Transfer.Prog.push
                                                  ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f) q20) q29) q22 q20 (fun (i : ShelfModel.Sample) =>
                                                  Scenery.Lane (y (r.run i)).toScenery) (Transfer.Prog.rep_readType (j := r.stage) ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Scenery.Lane
                                                  (Production.toProgram ρ.2).toScenery) q21 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y (r.run i)))
                                                  (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty z.p (fun (i : ShelfModel.Sample) => PUnit.unit) (fun (i : ShelfModel.Sample) => y
                                                  (r.run i)) Transfer.Prog.models_empty (Rep.reidx (α := fun (i : ShelfModel.Sample) => Production) h r))) fun (r_1 : Reidx r.stage) (y_2 : (i : ShelfModel.Sample) → Scenery.Lane (y (r.run
                                                  (r_1.run i))).toScenery) (h_2 : Rep r_1.stage (α := fun (i : ShelfModel.Sample) => Scenery.Lane (y (r.run (r_1.run i))).toScenery) q20 y_2) => Transfer.doneBase r_1.stage (Transfer.Prog.Fits
                                                  ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths
                                                  (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
                                                  (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q22 (Transfer.Prog.push
                                                  ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f) q20) q29) (Transfer.Prog.fits (j := r_1.stage)
                                                  ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun
                                                  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths
                                                  (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
                                                  (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q22 (Transfer.Prog.push
                                                  ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f) q20) q29 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
                                                  (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (Sigma.mk (β := fun
                                                  (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y (r.run (r_1.run i)))) (y_1 (r_1.run i)))
                                                  (y_2 i)) (Transfer.Prog.models_push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
                                                  (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun
                                                  (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f) q20 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) =>
                                                  Flyer (Production.toProgram ρ.2).toScenery) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y (r.run (r_1.run i)))) (y_1 (r_1.run i))) y_2 (Transfer.Prog.models_push
                                                  ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q16 q21 f (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
                                                  (ρ : PUnit.{1}) => Production) PUnit.unit (y (r.run (r_1.run i)))) (fun (i : ShelfModel.Sample) => y_1 (r_1.run i)) (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                  Production) q4 Transfer.Prog.empty z.p (fun (i : ShelfModel.Sample) => PUnit.unit) (fun (i : ShelfModel.Sample) => y (r.run (r_1.run i))) Transfer.Prog.models_empty (Rep.reidx (α := fun
                                                  (i : ShelfModel.Sample) => Production) (Rep.reidx (α := fun (i : ShelfModel.Sample) => Production) h r) r_1)) (Rep.reidx (α := fun (i : ShelfModel.Sample) => Flyer (y
                                                  (r.run i)).toScenery) h_1 r_1)) h_2) (Transfer.tr_std Type ℝ))))) (q66 * q77))) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun
                                                  (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Flyer.widths (q14 (q23.run i)) (q24 i)|) (HPow.hPow (α := ℝ) (Nat.cast (q2
                                                  (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).dial.n) (OfNat.ofNat (nat_lit 2))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)
                                                  (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Flyer.widths (q14 (q23.run i)) (q24 i)|) (HPow.hPow (α := ℝ) (Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).dial.n) (OfNat.ofNat
                                                  (nat_lit 2)))) : ℝ) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
                                                  (ρ : Unit) => ℝ) () (Flyer.widths (q14 (q23.run i)) (q24 i))) (Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).dial.n * (Gate.Dial.width (q2 (q5.run (q7.run (q11.run (q13.run
                                                  (q23.run i)))))).dial - Scenery.trim (q2 (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).toScenery)))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
                                                  (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Flyer.widths (q14 (q23.run i)) (q24 i))) (Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run
                                                  (q23.run i)))))).dial.n * (Gate.Dial.width (q2 (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).dial - Scenery.trim (q2 (q5.run (q7.run (q11.run (q13.run
                                                  (q23.run i)))))).toScenery))) : ℝ)) := (fun (q20 : Obj.El q22) (q23 : Reidx q13.stage) (q24 : (i : ShelfModel.Sample) → Scenery.Lane (q2 (q5.run (q7.run (q11.run (q13.run
        (q23.run i)))))).toScenery) (q25 : Rep q23.stage q20 q24) => let q30 := (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f) q20 :); have q51 := (fun (q31 : ShelfModel.Stage) => have q49 := (fun (q32 : ShelfModel.Sample → Production) (q33 : Rep q31 z.p q32) => have q47 := (fun
        (q34 : Reidx q31) (q35 : (i : ShelfModel.Sample) → Flyer (q32 (q34.run i)).toScenery) (q36 : Rep q34.stage f q35) => have q44 := (fun (q37 : Reidx q34.stage) (q38 : (i : ShelfModel.Sample) → Scenery.Lane (q32 (q34.run
        (q37.run i))).toScenery) (q39 : Rep q37.stage q20 q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q32 (q34.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx
        (Rep.reidx q33 q34) q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q16 _ f _ (fun i => q35 (q37.run i)) q40 (@Rep.reidx _ q16 _ f q35 q36 q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        Scenery.Lane ρ.1.2.toScenery) q22 _ q20 _ q38 q41 q39 :); have q43 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) _ q29 _ q42 (@Transfer.tr_std q37.stage Type ℝ) :); (Transfer.doneBase q37.stage _ q43 :) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q32 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q33 q34) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Scenery.Lane ρ.2.toScenery) _ _ q45 :); (Transfer.discharge _ _ _ _ _ q46 q44 :) :); (Transfer.discharge _ _ q16 _ _ (@Transfer.Prog.rep_readType q31 _ _ q21 _ (@Transfer.Prog.models_push q31 (PUnit.{1}) _ q4 _ z.p _ q32
        (@Transfer.Prog.models_empty q31) q33)) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 2) Production) q49 :) :); have q52 := (Transfer.doneClose _ _ q51 :); let q53 := (Transfer.Prog.read
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) q30 q29 q52 :); have q58 := (fun (q26 : ShelfModel.Stage) => have q56 := (fun
        (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q26 q53 q27) => have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q53 _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q55 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        |ρ.2|) _ q29 _ q54 (@Transfer.tr_std q26 Type ℝ) :); (Transfer.doneBase q26 _ q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℝ) q56 :) :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run (q13.run (q23.run i)))))) (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ q4 _ z.p _ q17 q23) :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        Flyer ρ.2.toScenery) q16 _ f _ (fun i => q14 (q23.run i)) q59 (Rep.reidx q15 q23) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Lane ρ.1.2.toScenery) q22 _ q20 _ q24 q60 q25 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q53 _ (fun i => Flyer.widths (q14 (q23.run i)) (q24 i)) (@Transfer.Prog.models_empty q23.stage) (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q61) :);
        have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q62 :); have q64 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (|q53|) _
        (fun i => |Flyer.widths (q14 (q23.run i)) (q24 i)|) (@Transfer.Prog.models_empty q23.stage) q64 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ q4 _ z.p _ q17 q23)) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q5.run (q7.run (q11.run (q13.run
        (q23.run i)))))).toScenery) (@Transfer.Prog.models_empty q23.stage) q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (Playhouse.n z) _ (fun i => (q2 (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).dial.n) (@Transfer.Prog.models_empty q23.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q66 _ (fun i => Nat.cast (q2
        (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).dial.n) (@Transfer.Prog.models_empty q23.stage) (Transfer.Prog.rep_read _ _ _ _ _ q68 _ q72) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q74 _ ((fun i =>
        Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).dial.n ^ 2 : (ShelfModel.Sample → ℝ)) :) q65 (Transfer.Prog.rep_read _ _ _ _ _ q67 _ q73) :); have q76 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q75 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.widthTape._proof_1 z) _ q59 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (Playhouse.widthTape z) _ (fun i => Gate.Dial.width (q2
        (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).dial) (@Transfer.Prog.models_empty q23.stage) q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.trim._proof_1 z) _ q59 :); have q82 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q29 _ (Playhouse.trim z) _ (fun i => Scenery.trim (q2 (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).toScenery) q80 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q77 _ (fun i => Gate.Dial.width
        (q2 (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).dial - Scenery.trim (q2 (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).toScenery) q73 (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q82) :);
        have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q66 q77) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (q66 * q77) _ (fun i => Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run
        (q23.run i)))))).dial.n * (Gate.Dial.width (q2 (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).dial - Scenery.trim (q2 (q5.run (q7.run (q11.run (q13.run (q23.run i)))))).toScenery)) q62 q84 :);
        have q86 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q85 :); (Transfer.tr_and _ _ _ _ q76 q86 :) :); have q89 := (@Transfer.tr_all q13.stage q22 (fun i => Scenery.Lane (q2 (q5.run (q7.run (q11.run
        (q13.run i))))).toScenery) (fun a => |Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f) a) q29 (q87 (Transfer.Prog.Fits
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
        Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f) a) q29) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
        Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f) a) q29) q4 z.p Production (Transfer.tr_std (Type 2) Production) fun y h =>
        Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f) a) q29) q16 f (fun i => Flyer
        (y i).toScenery) (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q21 (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p
        (fun i => PUnit.unit) y Transfer.Prog.models_empty h)) fun r y_1 h_1 => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery)
        (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Flyer ρ.2.toScenery) q16 q21 f) a) q29) q22 a (fun i => Scenery.Lane (y (r.run i)).toScenery) (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Lane ρ.2.toScenery) q21 (fun i => ⟨PUnit.unit, y (r.run i)⟩)
        (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y (r.run i)) Transfer.Prog.models_empty (Rep.reidx h r))) fun r_1 y_2 h_2 => Transfer.doneBase r_1.stage
        (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f) a) q29) (Transfer.Prog.fits
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
        Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f) a) q29 (fun i => ⟨⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩, y_2 i⟩)
        (Transfer.Prog.models_push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f) a
        (fun i => ⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩) y_2 (Transfer.Prog.models_push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f (fun i => ⟨PUnit.unit, y (r.run (r_1.run i))⟩) (fun i => y_1
        (r_1.run i)) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y (r.run (r_1.run i))) Transfer.Prog.models_empty (Rep.reidx (Rep.reidx h r) r_1))
        (Rep.reidx h_1 r_1)) h_2) (Transfer.tr_std Type ℝ)))| ≤ q74 ∧ Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f) a) q29 (q87
        (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f) a) q29) fun j =>
        Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f) a) q29) q4 z.p Production
        (Transfer.tr_std (Type 2) Production) fun y h => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ =>
        Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Flyer ρ.2.toScenery) q16 q21 f) a) q29) q16 f (fun i => Flyer (y i).toScenery) (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q21 (fun i => ⟨PUnit.unit, y i⟩)
        (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) y Transfer.Prog.models_empty h)) fun r y_1 h_1 => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
        Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f) a) q29) q22 a (fun i => Scenery.Lane (y (r.run i)).toScenery) (Transfer.Prog.rep_readType
        ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Lane ρ.2.toScenery) q21 (fun i => ⟨PUnit.unit, y (r.run i)⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y
        (r.run i)) Transfer.Prog.models_empty (Rep.reidx h r))) fun r_1 y_2 h_2 => Transfer.doneBase r_1.stage (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ)
        (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Flyer ρ.2.toScenery) q16 q21 f) a) q29) (Transfer.Prog.fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f) a) q29 (fun i => ⟨⟨⟨PUnit.unit, y
        (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩, y_2 i⟩) (Transfer.Prog.models_push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Production)
        (fun ρ => Flyer ρ.2.toScenery) q16 q21 f) a (fun i => ⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩) y_2 (Transfer.Prog.models_push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f (fun i =>
        ⟨PUnit.unit, y (r.run (r_1.run i))⟩) (fun i => y_1 (r_1.run i)) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y (r.run (r_1.run i))) Transfer.Prog.models_empty
        (Rep.reidx (Rep.reidx h r) r_1)) (Rep.reidx h_1 r_1)) h_2) (Transfer.tr_std Type ℝ))) ≤ q66 * q77) (fun i a => |Flyer.widths (q14 i) a| ≤ Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run i))))).dial.n ^ 2 ∧ Flyer.widths
        (q14 i) a ≤ Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run i))))).dial.n * (Gate.Dial.width (q2 (q5.run (q7.run (q11.run (q13.run i))))).dial - Scenery.trim (q2 (q5.run (q7.run (q11.run (q13.run i))))).toScenery) :) q19 q88 :);
        have q377 := (fun (q90 : Reidx q13.stage) (q91 : (∀ (i : ShelfModel.Sample) (a : Scenery.Lane (q2 (q5.run (q7.run (q11.run (q13.run (q90.run i)))))).toScenery), |Flyer.widths (q14 (q90.run i)) a| ≤ Nat.cast (q2 (q5.run (q7.run
        (q11.run (q13.run (q90.run i)))))).dial.n ^ 2 ∧ Flyer.widths (q14 (q90.run i)) a ≤ Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run (q90.run i)))))).dial.n * (Gate.Dial.width (q2 (q5.run (q7.run (q11.run (q13.run
        (q90.run i)))))).dial - Scenery.trim (q2 (q5.run (q7.run (q11.run (q13.run (q90.run i)))))).toScenery) :)) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run (q13.run
        (q90.run i)))))) (@Transfer.Prog.models_empty q90.stage) (@Rep.reidx _ q4 _ z.p _ q17 q90) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q16 _ f _ (fun i => q14 (q90.run i)) q92 (Rep.reidx q15 q90) :);
        have q94 := (Transfer.Prog.tr_readProp _ (fun ρ => Flyer.Box ρ.2) _ _ q93 :); have q376 := (fun (q95 : Reidx q90.stage) (q96 : ∀ (i : ShelfModel.Sample), Flyer.Box (q14 (q90.run (q95.run i)))) =>
        have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q113) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ q4 _ z.p _
        (@Rep.reidx _ q4 _ z.p _ q17 q90) q95)) :); have q374 := (fun (q97 : ShelfModel.Sample → ℝ) (q98 : Rep q95.stage e q97) => have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ e _ q97
        (@Transfer.Prog.models_empty q95.stage) q98 :); have q372 := (fun (q99 : ShelfModel.Sample → ℝ) (q100 : Rep q95.stage r q99) => have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ r _ q99
        (@Transfer.Prog.models_empty q95.stage) q100 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (Playhouse.par z) _ (fun i => Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run
        (q95.run i))))))).toScenery) q105 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q101 _ (fun i => q99 i / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run i))))))).toScenery) q103
        (Transfer.Prog.rep_read _ _ _ _ _ q104 _ q115) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℝ Real.instMin e q101) _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q102 _ (fun i =>
        min (q97 i) (q99 i / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run i))))))).toScenery)) (@Transfer.Prog.models_empty q95.stage) q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ 0 _
        (fun i => 0) q118 (@Transfer.tr_std q95.stage ℝ 0) :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax q102 0) _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ a _ (fun i =>
        max (min (q97 i) (q99 i / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run i))))))).toScenery)) 0) (@Transfer.Prog.models_empty q95.stage) q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMaxHy._proof_1 ℝ Real.instMax q101 0) _ (@Transfer.Prog.models_push _ _ _ q29 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q29 _ q101 _ _ (@Transfer.Prog.models_empty q95.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q104 _ q115)) (@Transfer.tr_std q95.stage ℝ 0)) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (max q101 0) _ (fun i => max (q99 i / Scenery.par (q2 (q5.run (q7.run (q11.run
        (q13.run (q90.run (q95.run i))))))).toScenery) 0) q121 q122 :); have q124 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q123 :); have q371 := (fun (q125 : Reidx q95.stage) (q126 : ∀ (i : ShelfModel.Sample), max (min
        (q97 (q125.run i)) (q99 (q125.run i) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run i)))))))).toScenery)) 0 ≤ max (q99 (q125.run i) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run
        (q95.run (q125.run i)))))))).toScenery) 0) => have q141 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run i))))))))
        (@Transfer.Prog.models_empty q125.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ q17 q90) q95) q125) :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q140) _ q141 :);
        have q369 := (fun (q127 : ShelfModel.Sample → ℝ) (q128 : Rep q125.stage p q127) => have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ p _ q127 (@Transfer.Prog.models_empty q125.stage) q128 :);
        have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (Playhouse.rent z) _ (fun i => Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run i)))))))).toScenery) q132 q142 :);
        have q145 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q144 _ (fun i => q127 i / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run i)))))))).toScenery) (@Transfer.Prog.models_empty q125.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q131 _ q143) :); have q367 := (fun (q129 : ShelfModel.Sample → ℝ) (q130 : Rep q125.stage h q129) => have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax q144 h) _
        (@Transfer.Prog.models_push _ _ _ q29 _ h _ q129 q145 q130) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ b _ (fun i => max (q127 i / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run
        (q125.run i)))))))).toScenery) (q129 i)) q145 q146 :); have q148 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q147 :); have q366 := (fun (q149 : Reidx q125.stage) (q150 : ∀ (i : ShelfModel.Sample), q127
        (q149.run i) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run i))))))))).toScenery ≤ max (q127 (q149.run i) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run
        (q149.run i))))))))).toScenery) (q129 (q149.run i))) => have q151 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q149.stage) (@Transfer.tr_std q149.stage ℝ 0) :);
        have q152 := (Rep.reidx (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ q17 q90) q95) q125) q149 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run
        (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run i))))))))) (@Transfer.Prog.models_empty q149.stage) q152 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q153 :);
        have q155 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run i))))))))).toScenery)
        (@Transfer.Prog.models_empty q149.stage) q154 :); have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n z) _
        (fun i => (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run i))))))))).dial.n) (@Transfer.Prog.models_empty q149.stage) q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q66 _ (fun i =>
        Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run i))))))))).dial.n) q151 (Transfer.Prog.rep_read _ _ _ _ _ q68 _ q157) :); have q159 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q149.stage) (@Transfer.tr_std q149.stage ℝ 0) :); have q161 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q29 _ e _ (fun i => q97 (q125.run (q149.run i))) (@Transfer.Prog.models_empty q149.stage) (Rep.reidx (Rep.reidx q98 q125) q149) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ r _ (fun i => q99
        (q125.run (q149.run i))) (@Transfer.Prog.models_empty q149.stage) (Rep.reidx (Rep.reidx q100 q125) q149) :); have q163 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q113) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q149.stage) q152) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (Playhouse.par z) _ (fun i => Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run
        (q95.run (q125.run (q149.run i))))))))).toScenery) q162 q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q101 _ (fun i => q99 (q125.run (q149.run i)) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run
        (q95.run (q125.run (q149.run i))))))))).toScenery) q161 (Transfer.Prog.rep_read _ _ _ _ _ q104 _ q164) :); have q166 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℝ Real.instMin e q101) _ q165 :);
        have q167 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q102 _ (fun i => min (q97 (q125.run (q149.run i))) (q99 (q125.run (q149.run i)) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run
        (q149.run i))))))))).toScenery)) (@Transfer.Prog.models_empty q149.stage) q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ 0 _ (fun i => 0) q167 (@Transfer.tr_std q149.stage ℝ 0) :);
        have q169 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax q102 0) _ q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ a _ (fun i => max (min (q97 (q125.run (q149.run i))) (q99 (q125.run
        (q149.run i)) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run i))))))))).toScenery)) 0) q160 q169 :); have q171 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q170 :);
        have q173 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.dialG._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q149.stage) q152) :); have q174 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q29 _ (Playhouse.dialG z) _ (fun i => Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run i))))))))).dial.I.G) (@Transfer.Prog.models_empty q149.stage) q173 :);
        have q175 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ a _ (fun i => max (min (q97 (q125.run (q149.run i))) (q99 (q125.run (q149.run i)) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run
        (q149.run i))))))))).toScenery)) 0) (@Transfer.Prog.models_empty q149.stage) q169 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (Playhouse.dialG z ^ 4 :) _ ((fun i => Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run
        (q90.run (q95.run (q125.run (q149.run i))))))))).dial.I.G ^ 4 : (ShelfModel.Sample → ℝ)) :) q175 (Transfer.Prog.rep_read _ _ _ _ _ q172 _ q174) :); have q177 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q176 :);
        have q178 := (Transfer.Prog.rep_read _ _ _ _ _ q131 _ (@Transfer.Prog.models_push _ _ _ q29 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q29 _ p _ _ (@Transfer.Prog.models_empty q149.stage)
        (@Rep.reidx _ q29 _ p q127 q128 q149)) (@Transfer.Prog.rep_read _ _ _ _ q21 q29 (Transfer.doneClose _ _ q140) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q149.stage) q152))) :);
        have q179 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q144 _ (fun i => q127 (q149.run i) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run i))))))))).toScenery)
        (@Transfer.Prog.models_empty q149.stage) q178 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ h _ (fun i => q129 (q149.run i)) q179 (Rep.reidx q130 q149) :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMaxHy._proof_1 ℝ Real.instMax q144 h) _ q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ b _ (fun i => max (q127 (q149.run i) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run
        (q125.run (q149.run i))))))))).toScenery) (q129 (q149.run i))) (@Transfer.Prog.models_empty q149.stage) q181 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (Playhouse.dialG z ^ 4 :) _ ((fun i => Nat.cast (q2
        (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run i))))))))).dial.I.G ^ 4 : (ShelfModel.Sample → ℝ)) :) q182 (Transfer.Prog.rep_read _ _ _ _ _ q172 _ q174) :); have q184 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q183 :); have q194 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q193) _ q175 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (|a|) _ (fun i => |max (min (q97 (q125.run
        (q149.run i))) (q99 (q125.run (q149.run i)) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run i))))))))).toScenery)) 0|) (@Transfer.Prog.models_empty q149.stage)
        (Transfer.rep_rewrite _ _ _ q185 _ _ q194) :); have q196 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q74 _ ((fun i => Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run
        (q149.run i))))))))).dial.n ^ 2 : (ShelfModel.Sample → ℝ)) :) q195 (@Transfer.Prog.rep_read _ _ _ _ _ q29 q67 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q29 _ q66 _ _ (@Transfer.Prog.models_empty q149.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q68 _ q157))) :); have q197 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q196 :); have q207 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q206) _ q182 :);
        have q208 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (|b|) _ (fun i => |max (q127 (q149.run i) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run i))))))))).toScenery) (q129
        (q149.run i))|) (@Transfer.Prog.models_empty q149.stage) (Transfer.rep_rewrite _ _ _ q198 _ _ q207) :); have q209 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q74 _ ((fun i => Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run
        (q90.run (q95.run (q125.run (q149.run i))))))))).dial.n ^ 2 : (ShelfModel.Sample → ℝ)) :) q208 (@Transfer.Prog.rep_read _ _ _ _ _ q29 q67 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q29 _ q66 _ _
        (@Transfer.Prog.models_empty q149.stage) (Transfer.Prog.rep_read _ _ _ _ _ q68 _ q157))) :); have q210 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q209 :); have q211 := (Transfer.tr_and _ _ _ _ q184
        (Transfer.tr_and _ _ _ _ q197 q210) :); have q212 := (Transfer.tr_and _ _ _ _ (Transfer.tr_and _ _ _ _ q171 q177) q211 :); have q364 := (fun (q213 : Reidx q149.stage) (q214 : (∀ (i : ShelfModel.Sample), @And (@LT.lt ℝ _ 0 (Nat.cast
        (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run i)))))))))).dial.n)) ((0 ≤ max (min (q97 (q125.run (q149.run (q213.run i)))) (q99 (q125.run (q149.run (q213.run i))) / Scenery.par (q2 (q5.run
        (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run i)))))))))).toScenery)) 0 ∧ max (min (q97 (q125.run (q149.run (q213.run i)))) (q99 (q125.run (q149.run (q213.run i))) / Scenery.par (q2 (q5.run (q7.run
        (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run i)))))))))).toScenery)) 0 ≤ Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run i)))))))))).dial.I.G ^ 4) ∧ max (q127
        (q149.run (q213.run i)) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run i)))))))))).toScenery) (q129 (q149.run (q213.run i))) ≤ Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run
        (q90.run (q95.run (q125.run (q149.run (q213.run i)))))))))).dial.I.G ^ 4 ∧ |max (min (q97 (q125.run (q149.run (q213.run i)))) (q99 (q125.run (q149.run (q213.run i))) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run
        (q95.run (q125.run (q149.run (q213.run i)))))))))).toScenery)) 0| ≤ Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run i)))))))))).dial.n ^ 2 ∧ |max (q127 (q149.run
        (q213.run i)) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run i)))))))))).toScenery) (q129 (q149.run (q213.run i)))| ≤ Nat.cast (q2 (q5.run (q7.run (q11.run (q13.run (q90.run
        (q95.run (q125.run (q149.run (q213.run i)))))))))).dial.n ^ 2) :)) => have q215 := (Rep.reidx (@Rep.reidx _ q16 _ f _ (@Rep.reidx _ q16 _ f _ (@Rep.reidx _ q16 _ f _ (Rep.reidx q15 q90) q95) q125) q149) q213 :);
        have q216 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run i)))))))))) (@Transfer.Prog.models_empty q213.stage)
        (@Rep.reidx _ q4 _ z.p _ q152 q213) :); have q217 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q16 _ f _ (fun i => q14 (q90.run (q95.run (q125.run (q149.run (q213.run i)))))) q216 q215 :); have q218 := (Rep.reidx
        (Rep.reidx (Rep.reidx q100 q125) q149) q213 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ r _ (fun i => q99 (q125.run (q149.run (q213.run i)))) q217 q218 :); have q220 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q29 _ p _ (fun i => q127 (q149.run (q213.run i))) q219 (Rep.reidx (Rep.reidx q128 q149) q213) :); have q221 := (Transfer.Prog.tr_readProp _ (fun ρ => Flyer.Backed ρ.1.1.2 ρ.1.2 ρ.2) _ _ q220 :); have q267 := (Rep.reidx (Rep.reidx
        (Rep.reidx q98 q125) q149) q213 :); have q363 := (fun (q222 : Reidx q213.stage) (q223 : ∀ (i : ShelfModel.Sample), Flyer.Backed (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run i))))))) (q99 (q125.run (q149.run
        (q213.run (q222.run i))))) (q127 (q149.run (q213.run (q222.run i))))) => have q224 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run
        (q213.run (q222.run i))))))))))) (@Transfer.Prog.models_empty q222.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ q152 q213) q222) :); have q225 := (Transfer.Prog.tr_readProp _ (fun ρ => Nonempty ρ.2.U) _ _ q224 :);
        have q269 := (Rep.reidx (Rep.reidx (Rep.reidx q130 q149) q213) q222 :); have q311 := (Rep.reidx (Rep.reidx (Rep.reidx q128 q149) q213) q222 :);
        have q353 : (∀ (q226 : Playhouse.Open z), ∀ (q227 : Reidx q222.stage), ∀ (q228 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run
          (q227.run i)))))))))))).U), @Transfer.Tr q227.stage (Print f (index f e h q226) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q29
          (Transfer.Prog.push Unit (fun ρ => ℝ) q29 Transfer.Prog.empty (e - Playhouse.rate z (index f e h q226))) q325) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ)
          (fun ρ => ℝ) q29 (Transfer.Prog.push Unit (fun ρ => ℝ) q29 Transfer.Prog.empty (Playhouse.fee z (index f e h q226) - h)) q325)) (fun (i : ShelfModel.Sample) => @And (@Flyer.Print (@Program.toScenery (@Production.toProgram
          (@Sigma.snd (PUnit.{1}) (fun x => Production) (@Sigma.fst ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.snd.toScenery) (@Sigma.fst ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.snd.toScenery) (fun ρ => ρ.fst.snd.U)
          (⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))⟩, q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run
          (q227.run i)))))))⟩, Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run
          (q227.run i)))))))) (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q129 (q149.run (q213.run (q222.run (q227.run i)))))⟩)))))) (@Sigma.snd ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.snd.toScenery) (@Sigma.fst
          ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.snd.toScenery) (fun ρ => ρ.fst.snd.U) (⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))⟩, q14
          (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))⟩, Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toProgram (q14
          (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))) (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q129 (q149.run (q213.run (q222.run (q227.run i)))))⟩))) (@Gate.Theater.Item.sku
          (@Scenery.theater (@Program.toScenery (@Production.toProgram (@Sigma.snd (PUnit.{1}) (fun x => Production) (@Sigma.fst ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.snd.toScenery) (@Sigma.fst
          ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.snd.toScenery) (fun ρ => ρ.fst.snd.U) (⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))⟩, q14
          (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))⟩, Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toProgram (q14
          (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))) (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q129 (q149.run (q213.run (q222.run (q227.run i)))))⟩))))))) (@Program.item
          (@Production.toProgram (@Sigma.snd (PUnit.{1}) (fun x => Production) (@Sigma.fst ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.snd.toScenery) (@Sigma.fst ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.snd.toScenery) (fun ρ =>
          ρ.fst.snd.U) (⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))⟩, q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run
          (q227.run i)))))))⟩, Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run
          (q227.run i)))))))) (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q129 (q149.run (q213.run (q222.run (q227.run i)))))⟩))))) (@Sigma.snd ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.snd.toScenery) (fun ρ =>
          ρ.fst.snd.U) (⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))⟩, q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run
          (q227.run i)))))))⟩, Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run
          (q227.run i)))))))) (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q129 (q149.run (q213.run (q222.run (q227.run i)))))⟩)))) (@Scenery.tix (@Program.toScenery (@Production.toProgram (@Sigma.snd (PUnit.{1})
          (fun x => Production) (@Sigma.fst ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.snd.toScenery) (@Sigma.fst ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.snd.toScenery) (fun ρ => ρ.fst.snd.U) (⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run
          (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))⟩, q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))⟩, Program.index (q2 (q5.run (q7.run (q11.run
          (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))) (q97 (q125.run (q149.run (q213.run (q222.run
          (q227.run i)))))) (q129 (q149.run (q213.run (q222.run (q227.run i)))))⟩)))))))) (@And (@LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), q97 (q125.run (q149.run (q213.run (q222.run
          (q227.run i))))) - ((q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).item (Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run
          (q149.run (q213.run (q222.run (q227.run i)))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))) (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q129 (q149.run
          (q213.run (q222.run (q227.run i))))))).e⟩, max (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) - max (min (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q99 (q125.run (q149.run (q213.run (q222.run
          (q227.run i))))) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery)) 0) (max (q127 (q149.run (q213.run (q222.run
          (q227.run i)))) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery) (q129 (q149.run (q213.run (q222.run (q227.run i))))) - q129
          (q149.run (q213.run (q222.run (q227.run i))))) + Scenery.tix (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery⟩))) (@Sigma.snd ((_ : Unit) × ℝ)
          (fun ρ => ℝ) (⟨⟨(), q97 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) - ((q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).item (Program.index (q2
          (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))) (q97 (q125.run
          (q149.run (q213.run (q222.run (q227.run i)))))) (q129 (q149.run (q213.run (q222.run (q227.run i))))))).e⟩, max (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) - max (min (q97 (q125.run (q149.run (q213.run (q222.run
          (q227.run i)))))) (q99 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery)) 0)
          (max (q127 (q149.run (q213.run (q222.run (q227.run i)))) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery) (q129 (q149.run (q213.run
          (q222.run (q227.run i))))) - q129 (q149.run (q213.run (q222.run (q227.run i))))) + Scenery.tix (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery⟩)))
          (@LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), ((q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).item
          (Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i))))))))
          (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q129 (q149.run (q213.run (q222.run (q227.run i))))))).h - q129 (q149.run (q213.run (q222.run (q227.run i))))⟩, max (q97 (q125.run (q149.run (q213.run (q222.run
          (q227.run i))))) - max (min (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q99 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run
          (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery)) 0) (max (q127 (q149.run (q213.run (q222.run (q227.run i)))) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run
          (q213.run (q222.run (q227.run i)))))))))))).toScenery) (q129 (q149.run (q213.run (q222.run (q227.run i))))) - q129 (q149.run (q213.run (q222.run (q227.run i))))) + Scenery.tix (q2 (q5.run (q7.run (q11.run (q13.run (q90.run
          (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), ((q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run
          (q222.run (q227.run i)))))))))))).item (Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run
          (q213.run (q222.run (q227.run i)))))))) (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q129 (q149.run (q213.run (q222.run (q227.run i))))))).h - q129 (q149.run (q213.run (q222.run (q227.run i))))⟩, max (q97
          (q125.run (q149.run (q213.run (q222.run (q227.run i))))) - max (min (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q99 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) / Scenery.par (q2 (q5.run (q7.run
          (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery)) 0) (max (q127 (q149.run (q213.run (q222.run (q227.run i)))) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run
          (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery) (q129 (q149.run (q213.run (q222.run (q227.run i))))) - q129 (q149.run (q213.run (q222.run (q227.run i))))) + Scenery.tix (q2 (q5.run
          (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery⟩)))))) := (fun (q226 : Playhouse.Open z) (q227 : Reidx q222.stage) (q228 : ∀ (i : ShelfModel.Sample), Nonempty
        (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).U) => have q229 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run
        (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))) (@Transfer.Prog.models_empty q227.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _
        (@Rep.reidx _ q4 _ z.p _ q152 q213) q222) q227) :); have q230 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q16 _ f _ (fun i => q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))) q229
        (@Rep.reidx _ q16 _ f _ (@Rep.reidx _ q16 _ f _ q215 q222) q227) :); have q263 := (fun (q231 : ShelfModel.Stage) => have q261 := (fun (q232 : ShelfModel.Sample → Production) (q233 : Rep q231 z.p q232) =>
        have q234 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q232 (@Transfer.Prog.models_empty q231) q233 :); have q235 := (Transfer.Prog.tr_readProp _ (fun ρ => Nonempty ρ.2.U) _ _ q234 :); have q260 := (fun
        (q236 : Reidx q231) (q237 : ∀ (i : ShelfModel.Sample), Nonempty (q232 (q236.run i)).U) => have q258 := (fun (q238 : Reidx q236.stage) (q239 : (i : ShelfModel.Sample) → Flyer (q232 (q236.run (q238.run i))).toScenery)
        (q240 : Rep q238.stage f q239) => have q246 := (fun (q245 : ShelfModel.Sample) => q237 (q238.run q245) :); have q247 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q232 (q236.run (q238.run i)))
        (@Transfer.Prog.models_empty q238.stage) (Rep.reidx (Rep.reidx q233 q236) q238) :); have q248 := (@Transfer.Prog.models_assumeProof q238.stage ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) _ q21 q226 (fun i =>
        ⟨PUnit.unit, q232 (q236.run (q238.run i))⟩) q246 q247 :); have q249 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.1.2.toScenery) q16 _ f _ q239 q248 q240 :); have q252 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.2.U) _ _ q247 :); have q256 := (fun (q241 : ShelfModel.Sample → ℝ) (q242 : Rep q238.stage e q241) => have q250 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ e _ q241 q249 q242 :); have q254 := (fun
        (q243 : ShelfModel.Sample → ℝ) (q244 : Rep q238.stage h q243) => have q251 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ h _ q243 q250 q244 :); have q253 := (@Transfer.Prog.fits q238.stage
        ((_ : (_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) × ℝ) × ℝ) (fun ρ => ρ.1.1.1.1.2.U) (fun
        (ρ : (_ : (_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) × ℝ) × ℝ) => @Program.index ρ.1.1.1.1.2.toProgram ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) × ℝ) (fun (ρ : (_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) × ℝ) => ℝ) q29 (Transfer.Prog.push
        ((ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) (fun (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) => ℝ) q29
        (Transfer.Prog.push { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U } (fun (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) => Flyer ρ.1.2.toScenery) q16 (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Production)
        (fun (ρ : (_ : PUnit.{1}) × Production) => Nonempty ρ.2.U) (Playhouse.Open z) q21 q226) f) e) h) (Playhouse.Tickets z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q232 (q236.run (q238.run i))⟩, q237
        (q238.run i)⟩, q239 i⟩, q241 i⟩, q243 i⟩) q251 q252 :); (Transfer.doneBase q238.stage _ q253 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q238.stage Type ℝ) q254 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q238.stage Type ℝ) q256 :) :); (Transfer.discharge _ _ q16 _ _ (@Transfer.Prog.rep_readType _ _ _ q21 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q231 q4 _ z.p q232 q233 q236))) q258 :) :); (Transfer.dischargeProof _ _ _ q226 _ q235 q260 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q231 (Type 2) Production) q261 :) :);
        have q264 := (@Transfer.Prog.models_assumeProof q227.stage ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) _ q21 q226 (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run
        (q213.run (q222.run (q227.run i)))))))))))⟩) q228 q229 :); have q265 := (Rep.reidx (@Rep.reidx _ q16 _ f _ q215 q222) q227 :); have q266 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.1.2.toScenery) q16 _ f _ (fun i => q14
        (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))) q264 q265 :); have q268 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ e _ (fun i => q97 (q125.run (q149.run (q213.run (q222.run
        (q227.run i)))))) q266 (Rep.reidx (Rep.reidx q267 q222) q227) :); have q270 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ h _ (fun i => q129 (q149.run (q213.run (q222.run (q227.run i))))) q268 (Rep.reidx q269 q227) :);
        have q271 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q263) _ q270 :); let q272 := (index f e h q226 :); have q273 := (@Transfer.Prog.models_push q227.stage ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery)
        (fun ρ => ρ.1.2.U) (Playhouse.Tickets z) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 q21 f) q272 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run
        (q149.run (q213.run (q222.run (q227.run i)))))))))))⟩, q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))⟩) (fun i => Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run
        (q149.run (q213.run (q222.run (q227.run i)))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))) (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q129 (q149.run
        (q213.run (q222.run (q227.run i)))))) q230 q271 :); have q274 := (Transfer.Prog.tr_readProp _ (fun ρ => Flyer.Print ρ.1.2 (ρ.1.1.2.item ρ.2).sku (Scenery.tix ρ.1.1.2.toScenery)) _ _ q273 :); let q275 := (Playhouse.rate z q272 :);
        have q291 := (fun (q276 : ShelfModel.Stage) => have q289 := (fun (q277 : ShelfModel.Sample → Production) (q278 : Rep q276 z.p q277) => have q279 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q277
        (@Transfer.Prog.models_empty q276) q278 :); have q280 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.U) _ _ q279 :); have q287 := (fun (q281 : Reidx q276) (q282 : (i : ShelfModel.Sample) → (q277 (q281.run i)).U)
        (q283 : Rep q281.stage q272 q282) => have q284 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q277 (q281.run i)) (@Transfer.Prog.models_empty q281.stage) (Rep.reidx q278 q281) :);
        have q285 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.U) (Playhouse.Tickets z) _ q272 _ q282 q284 q283 :); have q286 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (ρ.1.2.item ρ.2).e) _ q29 _ q285
        (@Transfer.tr_std q281.stage Type ℝ) :); (Transfer.doneBase q281.stage _ q286 :) :); (Transfer.discharge _ _ (Playhouse.Tickets z) _ _ q280 q287 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q276
        (Type 2) Production) q289 :) :); have q292 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q291) _ (@Transfer.Prog.models_push _ _ _ _ q21 q272 _ _ q229 q271) :); have q293 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q29 _ e _ (fun i => q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (@Transfer.Prog.models_empty q227.stage) (Rep.reidx (Rep.reidx q267 q222) q227) :); have q294 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q29 _ q275 _ (fun i => ((q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).item (Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run
        (q149.run (q213.run (q222.run (q227.run i)))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))) (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q129 (q149.run
        (q213.run (q222.run (q227.run i))))))).e) q293 q292 :); have q295 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub e q275) _ q294 :); have q296 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (e - q275) _
        (fun i => q97 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) - ((q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).item (Program.index (q2 (q5.run
        (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))) (q97 (q125.run (q149.run
        (q213.run (q222.run (q227.run i)))))) (q129 (q149.run (q213.run (q222.run (q227.run i))))))).e) (@Transfer.Prog.models_empty q227.stage) q295 :); have q300 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ r _ (fun i => q99
        (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (@Transfer.Prog.models_empty q227.stage) (@Rep.reidx _ q29 _ r _ (@Rep.reidx _ q29 _ r _ q218 q222) q227) :); have q301 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q113) _ q229 :); have q302 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (Playhouse.par z) _ (fun i => Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run
        (q222.run (q227.run i)))))))))))).toScenery) q300 q301 :); have q303 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q101 _ (fun i => q99 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) / Scenery.par (q2 (q5.run (q7.run
        (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery) q293 (Transfer.Prog.rep_read _ _ _ _ _ q104 _ q302) :); have q304 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMinHy._proof_1 ℝ Real.instMin e q101) _ q303 :); have q305 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q102 _ (fun i => min (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q99 (q125.run (q149.run
        (q213.run (q222.run (q227.run i))))) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery)) (@Transfer.Prog.models_empty q227.stage) q304 :);
        have q306 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ 0 _ (fun i => 0) q305 (@Transfer.tr_std q227.stage ℝ 0) :); have q307 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax q102 0) _ q306 :);
        have q308 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ a _ (fun i => max (min (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q99 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) / Scenery.par (q2
        (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery)) 0) q293 q307 :); have q309 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instSubHy._proof_1 ℝ Real.instSub e a) _ q308 :); have q310 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (e - a) _ (fun i => q97 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) - max (min (q97 (q125.run (q149.run
        (q213.run (q222.run (q227.run i)))))) (q99 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run
        (q227.run i)))))))))))).toScenery)) 0) (@Transfer.Prog.models_empty q227.stage) q309 :); have q312 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ p _ (fun i => q127 (q149.run (q213.run (q222.run (q227.run i)))))
        (@Transfer.Prog.models_empty q227.stage) (Rep.reidx q311 q227) :); have q313 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q140) _ q229 :); have q314 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _
        (Playhouse.rent z) _ (fun i => Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery) q312 q313 :); have q315 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q29 _ q144 _ (fun i => q127 (q149.run (q213.run (q222.run (q227.run i)))) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery)
        (@Transfer.Prog.models_empty q227.stage) (Transfer.Prog.rep_read _ _ _ _ _ q131 _ q314) :); have q316 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ h _ (fun i => q129 (q149.run (q213.run (q222.run (q227.run i))))) q315
        (Rep.reidx q269 q227) :); have q317 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax q144 h) _ q316 :); have q318 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ b _ (fun i => max (q127 (q149.run (q213.run
        (q222.run (q227.run i)))) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery) (q129 (q149.run (q213.run (q222.run (q227.run i))))))
        (@Transfer.Prog.models_empty q227.stage) q317 :); have q319 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ h _ (fun i => q129 (q149.run (q213.run (q222.run (q227.run i))))) q318 (Rep.reidx q269 q227) :);
        have q320 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub b h) _ q319 :); have q321 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (b - h) _ (fun i => max (q127 (q149.run (q213.run (q222.run
        (q227.run i)))) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery) (q129 (q149.run (q213.run (q222.run (q227.run i))))) - q129 (q149.run
        (q213.run (q222.run (q227.run i))))) q310 q320 :); have q322 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q297 _ (fun i => max (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) - max (min (q97 (q125.run (q149.run
        (q213.run (q222.run (q227.run i)))))) (q99 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run
        (q227.run i)))))))))))).toScenery)) 0) (max (q127 (q149.run (q213.run (q222.run (q227.run i)))) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run
        (q227.run i)))))))))))).toScenery) (q129 (q149.run (q213.run (q222.run (q227.run i))))) - q129 (q149.run (q213.run (q222.run (q227.run i)))))) (@Transfer.Prog.models_empty q227.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q299 _ q321) :); have q323 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.tix._proof_1 z) _ q229 :); have q324 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (Playhouse.tix z) _ (fun i =>
        Scenery.tix (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery) q322 q323 :); have q326 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q325 _
        (fun i => max (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) - max (min (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q99 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) / Scenery.par (q2
        (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery)) 0) (max (q127 (q149.run (q213.run (q222.run (q227.run i)))) / Scenery.rent (q2 (q5.run (q7.run (q11.run
        (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery) (q129 (q149.run (q213.run (q222.run (q227.run i))))) - q129 (q149.run (q213.run (q222.run (q227.run i))))) + Scenery.tix (q2
        (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery) q296 (Transfer.Prog.rep_read _ _ _ _ _ q298 _ q324) :); have q327 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q326 :); let q328 := (Playhouse.fee z q272 :); have q344 := (fun (q329 : ShelfModel.Stage) => have q342 := (fun (q330 : ShelfModel.Sample → Production) (q331 : Rep q329 z.p q330) =>
        have q332 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q330 (@Transfer.Prog.models_empty q329) q331 :); have q333 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.U) _ _ q332 :); have q340 := (fun
        (q334 : Reidx q329) (q335 : (i : ShelfModel.Sample) → (q330 (q334.run i)).U) (q336 : Rep q334.stage q272 q335) => have q337 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q330 (q334.run i))
        (@Transfer.Prog.models_empty q334.stage) (Rep.reidx q331 q334) :); have q338 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.U) (Playhouse.Tickets z) _ q272 _ q335 q337 q336 :); have q339 := (Transfer.Prog.fits _ (fun ρ => ℝ)
        (fun ρ => (ρ.1.2.item ρ.2).h) _ q29 _ q338 (@Transfer.tr_std q334.stage Type ℝ) :); (Transfer.doneBase q334.stage _ q339 :) :); (Transfer.discharge _ _ (Playhouse.Tickets z) _ _ q333 q340 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q329 (Type 2) Production) q342 :) :); have q345 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q344) _ (@Transfer.Prog.models_push _ _ _ _ q21 q272 _ _ q229 q271) :);
        have q346 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q328 _ (fun i => ((q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).item (Program.index (q2 (q5.run
        (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))) (q97 (q125.run (q149.run
        (q213.run (q222.run (q227.run i)))))) (q129 (q149.run (q213.run (q222.run (q227.run i))))))).h) (@Transfer.Prog.models_empty q227.stage) q345 :); have q347 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ h _ (fun i => q129
        (q149.run (q213.run (q222.run (q227.run i))))) q346 (Rep.reidx q269 q227) :); have q348 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q328 h) _ q347 :); have q349 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q29 _ (q328 - h) _ (fun i => ((q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).item (Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run
        (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))) (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q129
        (q149.run (q213.run (q222.run (q227.run i))))))).h - q129 (q149.run (q213.run (q222.run (q227.run i))))) (@Transfer.Prog.models_empty q227.stage) q348 :); have q350 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q325 _ (fun i =>
        max (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) - max (min (q97 (q125.run (q149.run (q213.run (q222.run (q227.run i)))))) (q99 (q125.run (q149.run (q213.run (q222.run (q227.run i))))) / Scenery.par (q2 (q5.run
        (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery)) 0) (max (q127 (q149.run (q213.run (q222.run (q227.run i)))) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run
        (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery) (q129 (q149.run (q213.run (q222.run (q227.run i))))) - q129 (q149.run (q213.run (q222.run (q227.run i))))) + Scenery.tix (q2 (q5.run
        (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run (q227.run i)))))))))))).toScenery) q349 (Transfer.Prog.rep_read _ _ _ _ _ q298 _ q324) :); have q351 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q350 :); (Transfer.tr_and (Print f q272) _ _ _ q274 (Transfer.tr_and _ _ _ _ q327 q351) :) :); have q354 := (@Transfer.tr_imp q222.stage (Playhouse.Open z) (fun i => Nonempty (q2 (q5.run (q7.run (q11.run (q13.run
        (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run i))))))))))).U) (fun start => Print f (index f e h start) ∧ e - Playhouse.rate z (index f e h start) ≤ q325 ∧ Playhouse.fee z (index f e h start) - h ≤ q325) (fun i start =>
        Flyer.Print (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run i))))))) ((q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run i))))))))))).item (Program.index (q2 (q5.run
        (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run i))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run i))))))) (q97 (q125.run (q149.run (q213.run (q222.run i)))))
        (q129 (q149.run (q213.run (q222.run i)))))).sku (Scenery.tix (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run i))))))))))).toScenery) ∧ q97 (q125.run (q149.run (q213.run
        (q222.run i)))) - ((q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run i))))))))))).item (Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run
        (q213.run (q222.run i))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run i))))))) (q97 (q125.run (q149.run (q213.run (q222.run i))))) (q129 (q149.run (q213.run (q222.run i)))))).e ≤ max (q97
        (q125.run (q149.run (q213.run (q222.run i)))) - max (min (q97 (q125.run (q149.run (q213.run (q222.run i))))) (q99 (q125.run (q149.run (q213.run (q222.run i)))) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run
        (q125.run (q149.run (q213.run (q222.run i))))))))))).toScenery)) 0) (max (q127 (q149.run (q213.run (q222.run i))) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run
        (q222.run i))))))))))).toScenery) (q129 (q149.run (q213.run (q222.run i)))) - q129 (q149.run (q213.run (q222.run i)))) + Scenery.tix (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run
        (q222.run i))))))))))).toScenery ∧ ((q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run i))))))))))).item (Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run
        (q149.run (q213.run (q222.run i))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run i))))))) (q97 (q125.run (q149.run (q213.run (q222.run i))))) (q129 (q149.run (q213.run (q222.run i)))))).h - q129
        (q149.run (q213.run (q222.run i))) ≤ max (q97 (q125.run (q149.run (q213.run (q222.run i)))) - max (min (q97 (q125.run (q149.run (q213.run (q222.run i))))) (q99 (q125.run (q149.run (q213.run (q222.run i)))) / Scenery.par (q2 (q5.run
        (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run i))))))))))).toScenery)) 0) (max (q127 (q149.run (q213.run (q222.run i))) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run
        (q125.run (q149.run (q213.run (q222.run i))))))))))).toScenery) (q129 (q149.run (q213.run (q222.run i)))) - q129 (q149.run (q213.run (q222.run i)))) + Scenery.tix (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run
        (q149.run (q213.run (q222.run i))))))))))).toScenery) q225 q353 :); have q355 := (Transfer.tr_and (Playhouse.Open z) _ _ _ q225 q354 :);
        have q361 : (∀ (q356 : ShelfModel.Sample), Nonempty (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run q356))))))))))).U ∧ ∀ (start : Nonempty (q2 (q5.run (q7.run (q11.run (q13.run
          (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run q356))))))))))).U), Flyer.Print (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run q356))))))) ((q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run
          (q125.run (q149.run (q213.run (q222.run q356))))))))))).item (Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run q356))))))))))).toProgram (q14 (q90.run (q95.run (q125.run
          (q149.run (q213.run (q222.run q356))))))) (q97 (q125.run (q149.run (q213.run (q222.run q356))))) (q129 (q149.run (q213.run (q222.run q356)))))).sku (Scenery.tix (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run
          (q149.run (q213.run (q222.run q356))))))))))).toScenery) ∧ q97 (q125.run (q149.run (q213.run (q222.run q356)))) - ((q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run
          (q222.run q356))))))))))).item (Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run q356))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run
          (q222.run q356))))))) (q97 (q125.run (q149.run (q213.run (q222.run q356))))) (q129 (q149.run (q213.run (q222.run q356)))))).e ≤ max (q97 (q125.run (q149.run (q213.run (q222.run q356)))) - max (min (q97 (q125.run (q149.run
          (q213.run (q222.run q356))))) (q99 (q125.run (q149.run (q213.run (q222.run q356)))) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run q356))))))))))).toScenery)) 0) (max
          (q127 (q149.run (q213.run (q222.run q356))) / Scenery.rent (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run q356))))))))))).toScenery) (q129 (q149.run (q213.run
          (q222.run q356)))) - q129 (q149.run (q213.run (q222.run q356)))) + Scenery.tix (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run q356))))))))))).toScenery ∧ ((q2 (q5.run (q7.run
          (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run q356))))))))))).item (Program.index (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run
          (q222.run q356))))))))))).toProgram (q14 (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run q356))))))) (q97 (q125.run (q149.run (q213.run (q222.run q356))))) (q129 (q149.run (q213.run (q222.run q356)))))).h - q129
          (q149.run (q213.run (q222.run q356))) ≤ max (q97 (q125.run (q149.run (q213.run (q222.run q356)))) - max (min (q97 (q125.run (q149.run (q213.run (q222.run q356))))) (q99 (q125.run (q149.run (q213.run
          (q222.run q356)))) / Scenery.par (q2 (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run q356))))))))))).toScenery)) 0) (max (q127 (q149.run (q213.run (q222.run q356))) / Scenery.rent (q2
          (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run q356))))))))))).toScenery) (q129 (q149.run (q213.run (q222.run q356)))) - q129 (q149.run (q213.run (q222.run q356)))) + Scenery.tix (q2
          (q5.run (q7.run (q11.run (q13.run (q90.run (q95.run (q125.run (q149.run (q213.run (q222.run q356))))))))))).toScenery) := (fun (q356 : ShelfModel.Sample) => let q357 := (q149.run (q213.run (q222.run q356)) :); let q358 := (q95.run
        (q125.run q357) :); let q359 := (q13.run (q90.run q358) :); (q0 _ (q8 (q11.run q359)) (q12 q359) (q91 q358) (q96 (q125.run q357)) (q126 q357) (q150 (q213.run (q222.run q356))) (q214 (q222.run q356)) (q223 q356) :) :);
        (Transfer.doneBase q222.stage _ (Transfer.finish _ _ q355 q361) :) :); (Transfer.dischargeProof _ _ _ s _ q221 q363 :) :); (Transfer.dischargeProof _ _ _ caps _ (Transfer.tr_and _ _ _ _ q159 q212) q364 :) :);
        (Transfer.dischargeProof _ _ _ pb _ q148 q366 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q125.stage Type ℝ) q367 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q125.stage Type ℝ) q369 :) :);
        (Transfer.dischargeProof _ _ _ ea _ q124 q371 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95.stage Type ℝ) q372 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95.stage Type ℝ) q374 :) :);
        (Transfer.dischargeProof _ _ _ box _ q94 q376 :) :); (Transfer.dischargeProof _ _ _ wide _ q89 q377 :) :); (Transfer.discharge _ _ q16 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx q3 q5) q7) q11))) q378 :) :); (Transfer.dischargeProof _ _ _ score _ q10 q380 :) :); (Transfer.dischargeProof _ _ _ retail _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) q381 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q383 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q385 :)
      exact Transfer.doneClose _ _ q387); clear f stock fit e h r p s me mh er ph a b ea pb mm gap caps loss low retail score wide box; intro P retail score f wide box e r ea p h pb caps s)
  obtain ⟨pos,ac,bc,ae,bh⟩ := caps
  have := score.laws
  obtain ⟨i,q,ab,bb⟩ := f.list pos (fun a => (wide a).2) s ea pb ac bc
  rw [←ab] at ae
  rw [←bb] at bh
  have start : Nonempty P.U := by
    obtain ⟨j,_⟩ := retail f box i q ae bh
    exact ⟨j⟩
  refine ⟨start,fun _ => ?_⟩
  rw [←ab,←bb]
  exact P.toProgram.index_spec retail box q ae bh e h

end Advert

end OAI.NumberTheory.EllipticRank.Casting
