-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Initial.Plans
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Roster
public import OAI.NumberTheory.EllipticRank.Desk.Finale

import OAI.NumberTheory.EllipticRank.Low.Final
import OAI.NumberTheory.EllipticRank.Desk.Exit
import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Cool
import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Value
import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Upgrade
import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Cool
import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Roll
import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Schedule

/-!
# Threading the enhancements through Desk

Follows the final part of OAI.NumberTheory.EllipticRank.Desk.Redeem and
OAI.NumberTheory.EllipticRank.Desk.Finale, inlined with more precise inputs
to carry the extra properties.
-/

namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

open Low OAI.NumberTheory.RankCircuits.XTR
attribute [local implicit_reducible] Span.sheets Rolling.trial Roost.Hit.file

def Sent (a : Soundstage) (p : Concert) : Prop :=
  ∃ g : Dock a.finish, g.station.Seated ∧ (∀ n, PriceN g.station.toPlates n) ∧
    History g.station.toTrial ∧ Nonempty (Album g.station p)

/-- As in Low.solve, with specified outcome. -/
lemma solvent {z : Plates false} {r : Scope z.toParams} (a : Ask z r) :
    a.win.b.out.Solvent where
  stock := inferInstanceAs a.b.C.FullStock
  warm := a.b.warm
  height := a.b.penalty_ht'
  red₂ := a.b.rich_red'

lemma Roost.Hit.sent {z : Roost} {p : Concert} [Rooted z.M] (d : z.Hit p)
    (g : Gauges z.M) (s : z.M.Seated) : Sent z.sound p := by
  let a := d.file (roll_sound z.M)
  let o := a.win
  have := o.pages
  have pocket : d.scope.L.Pocket := (inferInstanceAs Igneous.Camp.main.G.Pocket)
  have ok : ∀ p, Anchorage (o.factory p) := fun _ => ⟨solvent a, pocket⟩
  refine ⟨d.dock o ok, a.seated (d.b.seated s), fun n => ?_,
    d.history o ok (roll_soundScan z.M) g, d.album o ok⟩
  exact o.b.out.upgradeN rfl rfl rfl o.render.one z.net
    (a.meshSaleN z.sheet z.net.1 (d.b.saleN d.mint) rfl)

variable (flux : Flux.Theorem) (music : SheetMusic)
include flux music

lemma Roost.sent (z : Roost) (h : z.piece.Premiere) (g : Gauges z.M) (s : z.M.Seated)
    (p : Concert) : Sent z.sound p := by
  have : Rooted z.M := z.ready.watered.rooted
  obtain ⟨u⟩ := z.setup h
  obtain ⟨d⟩ := z.hit music (flux.2 _ _ z.valid_ask u) p
  exact d.sent g s

open OAI.NumberTheory.ShaFiniteness.Init

public theorem planned (raw : Roster) : Plans := by
  obtain ⟨κ,hκ,h⟩ := raw
  refine ⟨κ,hκ,?_⟩
  intro u e p
  subst κ
  obtain ⟨z,b,m,h,g,s⟩ := h u.stage rfl (by
    (suffices q0 : @Exists ((field u.d).K) (fun (i : (field u.d).K) => @Eq ((field u.d).K) (@HPow.hPow ((field u.d).K) ℕ ((field u.d).K) (@instHPow ((field u.d).K) ℕ (@NPow.toPow ((field u.d).K) (@Monoid.toNPow ((field u.d).K)
       (@Semiring.toMonoid ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))) i 2) (@Neg.neg ((field u.d).K)
       (@NegZeroClass.toNeg ((field u.d).K) (@SubNegZeroMonoid.toNegZeroClass ((field u.d).K) (@SubtractionMonoid.toSubNegZeroMonoid ((field u.d).K) (@SubtractionCommMonoid.toSubtractionMonoid ((field u.d).K)
       (@AddCommGroup.toDivisionAddCommMonoid ((field u.d).K) ((field u.d).field.toDivisionRing.toAddCommGroup)))))) (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K)
       ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
        have q3 := @Transfer.tr_std ShelfModel.Stage.first StationField (field u.d)
        have q4 := Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((Setup.stage u).k) _ (fun i => field u.d) q2 q3
        have q5 := Transfer.Prog.tr_readProp _ (fun (ρ : (_ : PUnit.{1}) × StationField) => ∃ (i : ρ.2.K), i ^ OfNat.ofNat (nat_lit 2) = -OfNat.ofNat (nat_lit 1) :) _ _ q4
        exact Transfer.finish _ _ q5 (fun (q1 : ShelfModel.Sample) => q0))); exact u.invites.complex)
  have sent : Sent u.stage p := by
    rw [← m]
    obtain ⟨t,k⟩ := h.souvenirs
    exact Roost.sent flux music ⟨z,b,h.toReady,t,k⟩ h g s p
  obtain ⟨d,x,y,hist,a⟩ := sent
  exact ⟨u.book d x hist,rfl,y,a⟩

end OAI.NumberTheory.EllipticRank.Desk
