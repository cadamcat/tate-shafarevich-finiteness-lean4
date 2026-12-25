-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Archive.Record
public import OAI.NumberTheory.ShaFiniteness.Initial.Setup
public import OAI.NumberTheory.ShaFiniteness.Initial.Venue
public import OAI.NumberTheory.RankCircuits.Square.Curve
public import OAI.NumberTheory.EllipticRank.Desk.History

/-!
# Initial-model input: a realized play

Carries the upstream Gauge history, horizontal Venue splitting, and agreement
of world splittings on slot lattices. See also Setup.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init
open OAI.NumberTheory.RankCircuits Square NSA Growth

set_option synthInstance.maxSize 4096

def point {I : Obj} (i : I) : IPred I := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type _) × (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (fun ρ j => j = (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ =>
  (delta% ρ.2)) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) i) (IPred I) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q12 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2
                                                (q4.run i)) (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q4.run i))
                                                (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7
                                                (@Transfer.tr_std q4.stage Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ρ.2) I _ i _ q5 q7 q6 :); have q11 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Type _) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) (Transfer.Prog.push
                                                ((_ : PUnit.{1}) × Type _) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) i) (IPred I) (fun i => ⟨⟨PUnit.unit, q2
                                                (q4.run i)⟩, q5 i⟩) q10 q9 :); (Transfer.doneBase q4.stage _ q11 :) :); (Transfer.discharge _ _ _ _ _ q3 q12 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q13 :)
                                              exact Transfer.doneClose _ _ q15))

structure Play extends Setup where
  dock : OAI.NumberTheory.RankCircuits.Square.Dock toSetup.params
  history : History dock.station.toTrial
  venue : Venue d.K dock.station.curve
  match_mask (p : Nat.Primes) (v : FinEmb d.K p) {s m} :
    dock.station.Live s → dock.station.Valid m →
    (venue.panels p).proj v (dock.station.Y s (std p) m) =
      dock.station.fly s (std p) m m (dock.station.mask (point (fin d p v)))

namespace Play
open ScaleSeq
variable (u : Play)

abbrev z := u.dock.station

instance : Pages u.z.toPlates := u.z.pages
instance : PricePage u.z.toPlates := u.z.price_page
instance : u.z.C.Compact := u.z.compact

example : u.z.G.Pocket := inferInstance

end Play
end OAI.NumberTheory.ShaFiniteness.Init
