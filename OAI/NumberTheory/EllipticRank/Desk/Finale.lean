-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Desk.Redeem
public import OAI.NumberTheory.EllipticRank.Desk.Style
public import OAI.NumberTheory.EllipticRank.Ambient.Delivered
public import OAI.NumberTheory.EllipticRank.Down.Stage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

open OAI.NumberTheory.RankCircuits.XTR

/-- Rebasing contract including soundness for price and scan. -/
def RebaseDone :=
  ∀ (z : Plates true) [Rooted z], ∃ r : Rolling z, r.Sound ∧ r.SoundScan

variable (flux : Flux.Theorem) (music : SheetMusic) (lux : Luxury) (roll : RebaseDone)

include flux music lux roll

/-- Station from the raw systems, by Flux on our request and template, rebasing and
rendering. -/
theorem at_roost (z : Roost) (h : z.piece.Premiere) (g : Gauges z.M) (p : Concert) :
    ∃ d : Dock z.finish, Nonempty (Album d.station p) ∧ History d.station.toTrial := by
  have : Rooted z.M := z.ready.watered.rooted
  obtain ⟨u⟩ := z.setup h
  obtain ⟨d⟩ := z.hit music (flux.2 _ _ z.valid_ask u) p
  obtain ⟨_,sound,scan⟩ := roll z.M
  exact d.redeemed lux sound scan g

theorem at_playhouse (z : Playhouse) (b : Showpiece z)
    (h : b.Premiere) (g : Gauges (b.plates .mid .big)) (p : Concert) :
    ∃ d : Dock z.finish, Nonempty (Album d.station p) ∧ History d.station.toTrial := by
  obtain ⟨t,k⟩ := h.souvenirs
  exact at_roost flux music lux roll ⟨z,b,h.toReady,t,k⟩ h g p

/-- Station arrangement from upstream contracts. -/
theorem arranges (raw : Delivered) : Arranges := by
  obtain ⟨k,big,give⟩ := raw
  refine ⟨k,big,fun z e p => ?_⟩
  have bound : 10^12 ≤ z.K0 := by rw [e]; (suffices q0 : Nat.cast (nat_lit 10) ^ OfNat.ofNat (nat_lit 12) ≤ k from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                              have q3 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 12 10
                                              have q4 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast 10)
                                              have q5 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 10 _ (fun i => Nat.cast 10) q1 q4
                                              have q6 := Transfer.Prog.rep_read _ _ _ _ _ q3 _ q5
                                              have q7 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((10 ^ 12 : (NSA.Obj.El (fixed ℝ))) :) _ ((fun i => Nat.cast 10 ^ 12 : (ShelfModel.Sample → ℝ)) :) q1 q6
                                              have q8 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std k) _ (fun i => k) q7 (@Transfer.tr_std ShelfModel.Stage.first ℝ k)
                                              have q9 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q8
                                              exact Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0))); exact big

  obtain ⟨y,b,u,h,g⟩ := give (z.stage bound) e (by
    have i := Igneous.field_i z.E; (suffices q0 : ∀ (capture : EC.Job z.E), (∃ (i : (Igneous.Job.nf capture).K), i ^ OfNat.ofNat (nat_lit 2) = -OfNat.ofNat (nat_lit 1)) → @Exists ((Igneous.Job.nf capture).K) (fun
                                      (x15 : (Igneous.Job.nf capture).K) => @Eq ((Igneous.Job.nf capture).K) (@HPow.hPow ((Igneous.Job.nf capture).K) ℕ ((Igneous.Job.nf capture).K) (@instHPow ((Igneous.Job.nf capture).K) ℕ (@NPow.toPow
                                      ((Igneous.Job.nf capture).K) (@Monoid.toNPow ((Igneous.Job.nf capture).K) (@Semiring.toMonoid ((Igneous.Job.nf capture).K) (@DivisionSemiring.toSemiring ((Igneous.Job.nf capture).K)
                                      (@Semifield.toDivisionSemiring ((Igneous.Job.nf capture).K) (@Field.toSemifield ((Igneous.Job.nf capture).K) ((Igneous.Job.nf capture).field)))))))) x15 2) (@Neg.neg ((Igneous.Job.nf capture).K)
                                      (@NegZeroClass.toNeg ((Igneous.Job.nf capture).K) (@SubNegZeroMonoid.toNegZeroClass ((Igneous.Job.nf capture).K) (@SubtractionMonoid.toSubNegZeroMonoid ((Igneous.Job.nf capture).K)
                                      (@SubtractionCommMonoid.toSubtractionMonoid ((Igneous.Job.nf capture).K) (@AddCommGroup.toDivisionAddCommMonoid ((Igneous.Job.nf capture).K)
                                      ((Igneous.Job.nf capture).field.toDivisionRing.toAddCommGroup)))))) (@OfNat.ofNat ((Igneous.Job.nf capture).K) (nat_lit 1) (@One.toOfNat1 ((Igneous.Job.nf capture).K)
                                      ((Igneous.Job.nf capture).field.toDivisionRing.toAddGroupWithOne.toOne))))) from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → EC.Job z.E) (q3 : Rep q1 (Igneous.job z.E) q2) => have q12 := (fun (q4 : Reidx q1)
                                         (q5 : (∀ (i : ShelfModel.Sample), ∃ (i_1 : (Igneous.Job.nf (q2 (q4.run i))).K), i_1 ^ OfNat.ofNat (nat_lit 2) = -OfNat.ofNat (nat_lit 1) :)) => have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                         EC.Job z.E) (fixed (EC.Job z.E)) _ (Igneous.job z.E) _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
                                         (Igneous.field._proof_1 z.E) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((Filing.stage z bound).k) _ (fun i => Igneous.Job.nf (q2 (q4.run i)))
                                         (@Transfer.Prog.models_empty q4.stage) q7 :); have q9 := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : PUnit.{1}) × StationField) => ∃ (i : ρ.2.K), i ^ OfNat.ofNat (nat_lit 2) = -OfNat.ofNat
                                         (nat_lit 1) :) _ _ q8 :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 _ (q5 q10)) :); (Transfer.doneBase q4.stage _ q11 :) :); (Transfer.dischargeProof _ _ _ i _
                                         (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q12 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job z.E)) q14 :)
                                       exact Transfer.doneClose _ _ q16); clear i; intro capture i); exact i)
  rw [←z.finish_stage bound,←u]
  exact at_playhouse flux music lux roll y b h g p

end OAI.NumberTheory.EllipticRank.Desk
