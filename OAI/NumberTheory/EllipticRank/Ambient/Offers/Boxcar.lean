-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.NilSale
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Clearance
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Repertoire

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
variable {z : Playhouse} {c : Quote} {a : z.high.Cart}
open NumberField

set_option maxHeartbeats 4000000 in
lemma cart_kind (hc : z.high.Client c) (ha : z.high.Filled c a) :
    (z.cart c a).clear ∨ (z.high.Dyad c.s ∧ (z.cart c a).AllClear) := by
  have step (A : z.Col) (b : z.high.Buys c A) :
      A = 0 ∨ (z.high.Dyad c.s ∧ c.x + z.high.htB A ≤ c.y) := by
    rcases b with e | ⟨B,rfl,d,_,l⟩
    · exact .inl e
    · exact .inr ⟨d,by linarith [z.high.booking_ht B, show 0 < (Ej 0)⁻¹ by (set_option backward.isDefEq.respectTransparency false in
                                                                            let q2 := Ej 0
                                                                            let q3 := Q 510000000
                                                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                            have q6 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q2 q3) (Tropic.fork q5 1 (fun h => q3) fun h => q2) }) 0
                                                                              (Tropic.Op.sub q5 q2 q3) 7 rfl rfl
                                                                            have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q2 q3) (Tropic.fork q5 1 (fun h => q3) fun h =>
                                                                              q2) }) 1 q3 7 rfl rfl
                                                                            have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q2 q3) (Tropic.fork q5 1 (fun h => q3) fun h =>
                                                                              q2) }) 2 q2 7 rfl rfl
                                                                            have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q5 q2 q3)
                                                                            have q10 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                                            have q14 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q2 q3)) (Tropic.Op.eqSub q5 q2 q3) (And.left (And.right (Ej_trigger 50)))
                                                                            have q15 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ q6 (Tropic.Step.of_zero _ _ false q14)
                                                                            have q18 := fun (q1 : ¬0 < q2⁻¹) => have q12 := (fun (q11 : ¬Tropic.Good q5 true true q2⁻¹) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ _) q11) :);
                                                                              have q13 := (Iff.mp (Tropic.Step.inv_good q5 q2 (q2⁻¹) rfl true true) (Classical.byContradiction q12) :); have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q8 q13) (Tropic.Pack.spot (Nat.pow 7 0)) q15 :);
                                                                              (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q2 q3) (Tropic.fork q5 1 (fun h => q3) fun h => q2) }) true q3 true
                                                                                 (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q16) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (@Iff.mp _ _
                                                                              (@Tropic.Op.ltNot q5 _ q3) (@And.left _ _ (@Q_large _))) :)
                                                                            exact Classical.byContradiction q18)]⟩
  by_cases h : ∀ i, a i = 0
  · left; (suffices q0 : ∀ (P : Production) (capture : ℕ) {a : Fin capture → Gal(P.K/ℚ) → Matrix P.L P.L P.K}, (∀ (i : Fin capture), a i = OfNat.ofNat
             (nat_lit 0)) → ∀ {c : QuoteData} (capture_1 : P.pad = capture), Flyer.A { x := fun (x : Scenery.Pad P.toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad P.toScenery) => a (Fin.cast (cart._proof_5 ⟨Sigma.mk
             (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) => Fin ρ.2 → Gal((Production.toProgram ρ.1.1.2).K/ℚ) → Matrix (Production.toProgram ρ.1.1.2).L (Production.toProgram ρ.1.1.2).L
             (Production.toProgram ρ.1.1.2).K) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => QuoteData) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
             Production) PUnit.unit P) c) capture) a, capture_1⟩) j) } = OfNat.ofNat (nat_lit 0) from (by
              set_option backward.isDefEq.respectTransparency false in
              let q4 := fixed Production
              let q5 := z.p
              let q10 := EjN 14
              let q11 := GermKit.U.standard Type
              let q19 := fixed StationField
              let q20 := high z
              let q21 := q20.k
              let q24 := NF.Gal q21
              let q33 := Params.branch q20
              have q81 := ticketNo._proof_2 z
              have q103 := fun (q1 : ShelfModel.Stage) => have q101 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q5 q2) => have q99 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
                have q15 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                (sceneOf._proof_1 q5) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf q5) _ (fun i => (q2 (q6.run i)).toScenery) (@Transfer.Prog.models_empty q6.stage) q16 :);
                have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf q5)) _ q17 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) q19 _ q21 _ (fun i => (q2 (q6.run i)).toStationField)
                (@Transfer.Prog.models_empty q6.stage) q18 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q24 _ (fun i => Gal((q2
                (q6.run i)).K/ℚ)) (@Transfer.Prog.models_empty q6.stage) q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q20.L _ (fun i => (q2 (q6.run i)).L) (@Transfer.Prog.models_empty q6.stage)
                (@Transfer.Prog.rep_readType _ _ _ _ _ q17) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q17 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q20.L _ (fun i => (q2
                (q6.run i)).L) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) q19 _ q21 _ (fun i => (q2 (q6.run i)).toStationField) q28 q18 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Params.mat q20) _ (fun i => Matrix (q2 (q6.run i)).L (q2 (q6.run i)).L (q2 (q6.run i)).K) q25 q30 :);
                have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q97 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q6.stage q10 q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                (fixed ℕ) _ q10 _ q8 (@Transfer.Prog.models_empty q6.stage) q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Quota _ (fun i => Fin
                (q8 i)) (@Transfer.Prog.models_empty q6.stage) q13 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q33 _ (fun i => Gal((q2 (q6.run i)).K/ℚ) → Matrix (q2 (q6.run i)).L (q2 (q6.run i)).L (q2
                (q6.run i)).K) q14 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q95 := (fun (q36 : Reidx q6.stage) (q37 : (i : ShelfModel.Sample) → Fin (q8 (q36.run i)) → Gal((q2 (q6.run
                (q36.run i))).K/ℚ) → Matrix (q2 (q6.run (q36.run i))).L (q2 (q6.run (q36.run i))).L (q2 (q6.run (q36.run i))).K) (q38 : Rep q36.stage a q37) => have q65 := (fun (q39 : Obj.El Quota) (q40 : Reidx q36.stage)
                (q41 : (i : ShelfModel.Sample) → Fin (q8 (q36.run (q40.run i)))) (q42 : Rep q40.stage q39 q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => q8 (q36.run (q40.run i)))
                (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx q9 q36) q40) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Quota _
                (fun i => Fin (q8 (q36.run (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ (fun i => q2 (q6.run (q36.run (q40.run i))))
                (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q36) q40) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                Scenery) (fixed Scenery) _ (sceneOf q5) _ (fun i => (q2 (q6.run (q36.run (q40.run i)))).toScenery) (@Transfer.Prog.models_empty q40.stage) q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1
                (sceneOf q5)) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => StationField) q19 _ q21 _ (fun i => (q2 (q6.run (q36.run (q40.run i)))).toStationField) (@Transfer.Prog.models_empty q40.stage) q49 :);
                have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q24 _ (fun i => Gal((q2 (q6.run (q36.run (q40.run i)))).K/ℚ))
                (@Transfer.Prog.models_empty q40.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q20.L _ (fun i => (q2 (q6.run (q36.run (q40.run i)))).L) (@Transfer.Prog.models_empty q40.stage)
                (@Transfer.Prog.rep_readType _ _ _ _ _ q48) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q48 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q20.L _ (fun i => (q2 (q6.run (q36.run
                (q40.run i)))).L) q53 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) q19 _ q21 _ (fun i => (q2 (q6.run (q36.run (q40.run i)))).toStationField) q55 q49 :); have q57 := (Transfer.Prog.rep_readType _
                (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Params.mat q20) _ (fun i => Matrix (q2 (q6.run (q36.run (q40.run i)))).L (q2 (q6.run (q36.run (q40.run i)))).L
                (q2 (q6.run (q36.run (q40.run i)))).K) q52 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q33 _ (fun i => Gal((q2 (q6.run
                (q36.run (q40.run i)))).K/ℚ) → Matrix (q2 (q6.run (q36.run (q40.run i)))).L (q2 (q6.run (q36.run (q40.run i)))).L (q2 (q6.run (q36.run (q40.run i)))).K) q45 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
                ρ.1.2 → ρ.2) (Arr Quota q33) _ a _ (fun i => q37 (q40.run i)) q60 (@Rep.reidx _ _ _ a q37 q38 q40) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Quota _ q39 _ q41 q61 q42 :);
                have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Quota q33 a q39) _ q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat._proof_1 q21 q24 q20.L) _
                (@Transfer.Prog.models_push _ _ _ q19 _ q21 _ _ (@Transfer.Prog.models_push _ _ _ q11 _ _ _ _ q52 q54) q49) :); (Transfer.tr_eq _ _ (ieval a q39) _ _ _ q63 q64 :) :); have q66 := (@Transfer.tr_all q36.stage Quota (fun i =>
                Fin (q8 (q36.run i))) (fun i => ieval a i = 0) (fun i i_1 => q37 i i_1 = 0) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q10 _ _ (@Transfer.Prog.models_empty _)
                (@Rep.reidx _ _ _ q10 q8 q9 q36))) q65 :); have q94 := (fun (q67 : Reidx q36.stage) (q68 : ∀ (i : ShelfModel.Sample) (i_1 : Fin (q8 (q36.run (q67.run i)))), q37 (q67.run i) i_1 = 0) =>
                have q71 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ (fun i => q2 (q6.run (q36.run (q67.run i)))) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q36) q67) :);
                have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (ticketNo._proof_2 z) _ q71 :); have q73 := (Transfer.tr_eq _ _ _ _ _ _ q72 (Rep.reidx (Rep.reidx q9 q36) q67) :); have q92 := (fun (q69 : ShelfModel.Sample → QuoteData)
                (q70 : Rep q67.stage c q69) => have q90 := (fun (q74 : Reidx q67.stage) (q75 : ∀ (i : ShelfModel.Sample), (q2 (q6.run (q36.run (q67.run (q74.run i))))).pad = q8 (q36.run (q67.run (q74.run i)))) => have q76 := (Rep.reidx
                (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q36) q67) q74 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q6.run (q36.run (q67.run (q74.run i)))))
                (@Transfer.Prog.models_empty q74.stage) q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) (fixed QuoteData) _ c _ (fun i => q69 (q74.run i)) q77 (Rep.reidx q70 q74) :);
                have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => q8 (q36.run (q67.run (q74.run i)))) q78 (Rep.reidx (Rep.reidx (Rep.reidx q9 q36) q67) q74) :); have q80 := (Transfer.Prog.models_push _
                (fun ρ => Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K) (Params.Cart q20) _ a _ (fun i => q37 (q67.run (q74.run i))) q79 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q37 q38 q67) q74) :);
                have q82 := (@Transfer.Prog.models_assumeProof q74.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) × (Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K)) (fun ρ => ρ.1.1.1.2.pad = ρ.1.2)
                (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => ρ.2.pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q5) (fixed ℕ) q81 = q10) (Transfer.Prog.push
                ((_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) (fun ρ => Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K) (Params.Cart q20) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × QuoteData)
                (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => QuoteData) (fixed QuoteData) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q5) c) q10) a)
                (OAI.NumberTheory.EllipticRank.Casting.Playhouse.ticketNo._proof_3 z) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q36.run (q67.run (q74.run i))))⟩, q69 (q74.run i)⟩, q8 (q36.run (q67.run (q74.run i)))⟩, q37 (q67.run
                (q74.run i))⟩) q75 q80 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (cart._proof_2 z c a) _ q82 :); have q84 := (@Transfer.Prog.models_push q74.stage ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery)
                (Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q5) (cart z c a) (fun i => ⟨PUnit.unit, q2 (q6.run (q36.run (q67.run (q74.run i))))⟩) (fun i =>
                { x := fun x => (q69 (q74.run i)).x, y := (q69 (q74.run i)).y, s := (q69 (q74.run i)).s, A := fun j => q37 (q67.run (q74.run i)) (Fin.cast (cart._proof_5 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q36.run (q67.run (q74.run i))))⟩, q69
                (q74.run i)⟩, q8 (q36.run (q67.run (q74.run i)))⟩, q37 (q67.run (q74.run i))⟩, q75 i⟩) j) }) q77 q83 :); have q85 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.A = 0) _ _ q84 :); have q88 := (fun (q86 : ShelfModel.Sample) =>
                @q0 _ _ _ (q68 (q74.run q86)) (q69 (q74.run q86)) (q75 q86) :); have q89 := (Transfer.finish (Advert.clear (cart z c a)) _ q85 q88 :); (Transfer.doneBase q74.stage _ q89 :) :); (Transfer.dischargeProof _ _ _ (id
                (OAI.NumberTheory.EllipticRank.Casting.Playhouse.ticketNo._proof_3 z)) _ q73 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67.stage Type QuoteData) q92 :) :);
                (Transfer.dischargeProof _ _ _ h _ q66 q94 :) :); (Transfer.discharge _ _ (Params.Cart q20) _ _ q35 q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℕ) q97 :) :);
                (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q101 :)
              exact Transfer.doneClose _ _ q103); clear c a cart_kind hc ha step h; intro P capture a h c capture)
    exact funext fun j => h _
  right
  obtain ⟨i,h⟩ := not_forall.mp h
  obtain ⟨dyad,l⟩ := (step _ (ha i)).resolve_left h
  refine ⟨dyad,?_⟩
  have xy : c.x ≤ c.y := (le_add_of_nonneg_right (z.high.htB_nonneg _)).trans l
  have ok (i) := (ha i).ok
  have fit i : c.x + z.high.htB (a i) ≤ c.y := by
    rcases step _ (ha i) with e|d
    · rwa [e,z.high.htB_zero,add_zero]
    · exact d.2
  have pn := z.np
  have y := (hc.wide rfl).2.1.1
  (suffices q0 : ∀ (P : Production), ∀ (capture : ℕ), ∀ (x19 : P.pad = capture), (@LT.lt ℝ _ 0
     (Nat.cast P.dial.n)) → ∀ {x21 : QuoteData}, (0 ≤ x21.y) → ∀ {x23 : (Fin capture) → (@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩)) (@DivisionRing.toRatAlgebra P.K _
                                                                    (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))) → Matrix P.L P.L P.K}, (∀ (x24 : Fin capture), ∀ (σ : @AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩)) (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))), Integral (x23 x24 σ)) → (∀ (x25 : Fin capture), @LE.le ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ x21.x
     (@HDiv.hDiv ℝ ℝ ℝ _ (@iSup ℝ (@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (Params.htB._proof_3 ⟨⟨⟨PUnit.unit, P.toStationField⟩, P.L⟩, x23 x25⟩)) (@DivisionRing.toRatAlgebra P.K _ (Params.htB._proof_3
     ⟨⟨⟨PUnit.unit, P.toStationField⟩, P.L⟩, x23 x25⟩))) _ (fun i => rowHt (x23 x25 i))) (Nat.cast P.dial.n))) x21.y) → ∀ (x26 : P.pad = capture), let π : Fin P.pad → Fin capture := @Fin.cast P.pad capture (ticketNo._proof_1 (@Subtype.mk
     (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Production) => Nat) => @Eq Nat ρ.1.2.pad ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (@Sigma.mk PUnit.{1} (fun
     (ρ : PUnit.{1}) => Production) PUnit.unit P) capture) x19)); @Flyer.room P.toScenery (@Flyer.mk P.toScenery (fun (x : Scenery.Pad P.toScenery) => x21.x) x21.y x21.s fun (j : Scenery.Pad P.toScenery) => x23 (@Fin.cast P.pad capture
     (cart._proof_5 (@Subtype.mk (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) => Nat) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Production) => QuoteData) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) => Nat) =>
     Fin ρ.2 → @AlgEquiv Rat ρ.1.1.2.K ρ.1.1.2.K Rat.commSemiring (@DivisionSemiring.toSemiring ρ.1.1.2.K (@Semifield.toDivisionSemiring ρ.1.1.2.K (@Field.toSemifield ρ.1.1.2.K ρ.1.1.2.field))) (@DivisionSemiring.toSemiring ρ.1.1.2.K
     (@Semifield.toDivisionSemiring ρ.1.1.2.K (@Field.toSemifield ρ.1.1.2.K ρ.1.1.2.field))) (@DivisionRing.toRatAlgebra ρ.1.1.2.K (@Field.toDivisionRing ρ.1.1.2.K ρ.1.1.2.field) (cart._proof_3 ρ)) (@DivisionRing.toRatAlgebra ρ.1.1.2.K
     (@Field.toDivisionRing ρ.1.1.2.K ρ.1.1.2.field) (cart._proof_3 ρ)) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Production) => QuoteData) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) => Nat) fun (ρ : @Sigma (@Sigma
     (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Production) => QuoteData) => Nat) => Fin ρ.2 → @AlgEquiv Rat ρ.1.1.2.K ρ.1.1.2.K Rat.commSemiring (@DivisionSemiring.toSemiring ρ.1.1.2.K (@Semifield.toDivisionSemiring ρ.1.1.2.K
     (@Field.toSemifield ρ.1.1.2.K ρ.1.1.2.field))) (@DivisionSemiring.toSemiring ρ.1.1.2.K (@Semifield.toDivisionSemiring ρ.1.1.2.K (@Field.toSemifield ρ.1.1.2.K ρ.1.1.2.field))) (@DivisionRing.toRatAlgebra ρ.1.1.2.K
     (@Field.toDivisionRing ρ.1.1.2.K ρ.1.1.2.field) (cart._proof_3 ρ)) (@DivisionRing.toRatAlgebra ρ.1.1.2.K (@Field.toDivisionRing ρ.1.1.2.K ρ.1.1.2.field) (cart._proof_3 ρ)) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K) =>
     @Eq Nat ρ.1.1.1.2.pad ρ.1.2) (@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Production) => QuoteData) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) => Nat) =>
     Fin ρ.2 → @AlgEquiv Rat ρ.1.1.2.K ρ.1.1.2.K Rat.commSemiring (@DivisionSemiring.toSemiring ρ.1.1.2.K (@Semifield.toDivisionSemiring ρ.1.1.2.K (@Field.toSemifield ρ.1.1.2.K ρ.1.1.2.field))) (@DivisionSemiring.toSemiring ρ.1.1.2.K
     (@Semifield.toDivisionSemiring ρ.1.1.2.K (@Field.toSemifield ρ.1.1.2.K ρ.1.1.2.field))) (@DivisionRing.toRatAlgebra ρ.1.1.2.K (@Field.toDivisionRing ρ.1.1.2.K ρ.1.1.2.field) (cart._proof_3 ρ)) (@DivisionRing.toRatAlgebra ρ.1.1.2.K
     (@Field.toDivisionRing ρ.1.1.2.K ρ.1.1.2.field) (cart._proof_3 ρ)) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
     Production) => QuoteData) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
     Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Production) PUnit.unit P) x21) capture) x23) x26)) j)) (@OfNat.ofNat (@RingOfIntegers P.K P.field)
     (nat_lit 1) (@One.toOfNat1 (@RingOfIntegers P.K P.field) (@AddMonoidWithOne.toOne (@RingOfIntegers P.K P.field) (@AddGroupWithOne.toAddMonoidWithOne (@RingOfIntegers P.K P.field) (@Ring.toAddGroupWithOne (@RingOfIntegers P.K P.field)
     (@CommRing.toRing (@RingOfIntegers P.K P.field) (@instCommRingRingOfIntegers P.K P.field))))))) (@Flyer.y P.toScenery (@Flyer.mk P.toScenery (fun (x : Scenery.Pad P.toScenery) => x21.x) x21.y x21.s fun (j : Scenery.Pad P.toScenery) =>
     x23 (@Fin.cast P.pad capture (cart._proof_5 (@Subtype.mk (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) fun (ρ : @Sigma
     (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) => Nat) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
     (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) => Nat) =>
     Fin ρ.2 → @AlgEquiv Rat ρ.1.1.2.K ρ.1.1.2.K Rat.commSemiring (@DivisionSemiring.toSemiring ρ.1.1.2.K (@Semifield.toDivisionSemiring ρ.1.1.2.K (@Field.toSemifield ρ.1.1.2.K ρ.1.1.2.field))) (@DivisionSemiring.toSemiring ρ.1.1.2.K
     (@Semifield.toDivisionSemiring ρ.1.1.2.K (@Field.toSemifield ρ.1.1.2.K ρ.1.1.2.field))) (@DivisionRing.toRatAlgebra ρ.1.1.2.K (@Field.toDivisionRing ρ.1.1.2.K ρ.1.1.2.field) (cart._proof_3 ρ)) (@DivisionRing.toRatAlgebra ρ.1.1.2.K
     (@Field.toDivisionRing ρ.1.1.2.K ρ.1.1.2.field) (cart._proof_3 ρ)) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Production) => QuoteData) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) => Nat) fun (ρ : @Sigma (@Sigma
     (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Production) => QuoteData) => Nat) => Fin ρ.2 → @AlgEquiv Rat ρ.1.1.2.K ρ.1.1.2.K Rat.commSemiring (@DivisionSemiring.toSemiring ρ.1.1.2.K (@Semifield.toDivisionSemiring ρ.1.1.2.K
     (@Field.toSemifield ρ.1.1.2.K ρ.1.1.2.field))) (@DivisionSemiring.toSemiring ρ.1.1.2.K (@Semifield.toDivisionSemiring ρ.1.1.2.K (@Field.toSemifield ρ.1.1.2.K ρ.1.1.2.field))) (@DivisionRing.toRatAlgebra ρ.1.1.2.K
     (@Field.toDivisionRing ρ.1.1.2.K ρ.1.1.2.field) (cart._proof_3 ρ)) (@DivisionRing.toRatAlgebra ρ.1.1.2.K (@Field.toDivisionRing ρ.1.1.2.K ρ.1.1.2.field) (cart._proof_3 ρ)) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K) =>
     @Eq Nat ρ.1.1.1.2.pad ρ.1.2) (@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Production) => QuoteData) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) => Nat) =>
     Fin ρ.2 → @AlgEquiv Rat ρ.1.1.2.K ρ.1.1.2.K Rat.commSemiring (@DivisionSemiring.toSemiring ρ.1.1.2.K (@Semifield.toDivisionSemiring ρ.1.1.2.K (@Field.toSemifield ρ.1.1.2.K ρ.1.1.2.field))) (@DivisionSemiring.toSemiring ρ.1.1.2.K
     (@Semifield.toDivisionSemiring ρ.1.1.2.K (@Field.toSemifield ρ.1.1.2.K ρ.1.1.2.field))) (@DivisionRing.toRatAlgebra ρ.1.1.2.K (@Field.toDivisionRing ρ.1.1.2.K ρ.1.1.2.field) (cart._proof_3 ρ)) (@DivisionRing.toRatAlgebra ρ.1.1.2.K
     (@Field.toDivisionRing ρ.1.1.2.K ρ.1.1.2.field) (cart._proof_3 ρ)) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
     Production) => QuoteData) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
     Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => QuoteData) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Production) PUnit.unit P) x21) capture) x23) x26)) j))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q9 := EjN 14
      have q14 := ticketNo._proof_2 z
      let q15 := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => ρ.2.pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (fixed ℕ) q14
      let q16 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p
      let q22 := fixed ℝ
      let q24 := sceneOf z.p
      let q27 := fixed Scenery
      let q48 := GermKit.U.standard Type
      let q53 := fixed StationField
      let q54 := high z
      let q55 := q54.k
      let q58 := NF.Gal q55
      let q60 := q54.L
      let q66 := Params.mat q54
      let q69 := Params.branch q54
      let q134 := q54.n
      have q207 := fun (q1 : ShelfModel.Stage) => have q205 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q203 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
        (ticketNo._proof_2 z) _ q10 :); have q201 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q5.stage q9 q7) => have q199 := (fun (q12 : Reidx q5.stage) (q13 : ∀ (i : ShelfModel.Sample), (q2 (q5.run (q12.run i))).pad = q7
        (q12.run i)) => have q17 := (@Transfer.Prog.models_assumeProof q12.stage ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun ρ => ρ.1.2.pad = ρ.2) (q15 = q9) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => ℕ)
        (fixed ℕ) q16 q9) (pad z) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run i))⟩, q7 (q12.run i)⟩) q13 (@Transfer.Prog.models_push _ _ _ _ _ q9 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ z.p _ (Rep.reidx q3 q5) q12)) (@Rep.reidx _ _ _ q9 q7 q8 q12)) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (ticketNo._proof_4 z) _ q17 :); have q19 := (Transfer.tr_eq _ _ (ticketNo z)
        (ticketNo z) _ _ q18 q18 :); have q198 := (fun (q20 : Reidx q12.stage) (q21 : ∀ (i : ShelfModel.Sample), Fin.cast (ticketNo._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q20.run i)))⟩, q7 (q12.run (q20.run i))⟩, q13
        (q20.run i)⟩) = Fin.cast (ticketNo._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q20.run i)))⟩, q7 (q12.run (q20.run i))⟩, q13 (q20.run i)⟩)) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q22 _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage ℝ 0) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q12.run (q20.run i))))
        (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q20) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        Scenery) q27 _ q24 _ (fun i => (q2 (q5.run (q12.run (q20.run i)))).toScenery) (@Transfer.Prog.models_empty q20.stage) q26 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q24) _ q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n z) _ (fun i => (q2 (q5.run (q12.run (q20.run i)))).dial.n) (@Transfer.Prog.models_empty q20.stage) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (n z)) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q22 _ (hnatCast (n z)) _ (fun i => Nat.cast (q2 (q5.run (q12.run (q20.run i)))).dial.n) q23 q31 :);
        have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q32 :); have q197 := (fun (q34 : Reidx q20.stage) (q35 : ∀ (x52 : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q5.run (q12.run (q20.run
        (q34.run x52))))).dial.n)) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q22 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std q34.stage ℝ 0) :); have q195 := (fun
        (q36 : ShelfModel.Sample → QuoteData) (q37 : Rep q34.stage c q36) => have q39 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) (fixed QuoteData) _ c _ q36 (@Transfer.Prog.models_empty q34.stage) q37 :);
        have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Quote.y._proof_1 c) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q22 _ (Quote.y c) _ (fun i => (q36 i).y) q38 q40 :); have q42 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q41 :); have q194 := (fun (q43 : Reidx q34.stage) (q44 : ∀ (i : ShelfModel.Sample), 0 ≤ (q36 (q43.run i)).y) => have q45 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q12) q20) q34) q43 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q7 (q12.run (q20.run (q34.run (q43.run i))))) (@Transfer.Prog.models_empty q43.stage) q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ Quota _ (fun i => Fin (q7 (q12.run (q20.run (q34.run (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) q47 :);
        have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q5) q12) q20) q34) q43)) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q27 _ q24 _ (fun i => (q2 (q5.run (q12.run (q20.run (q34.run (q43.run i)))))).toScenery)
        (@Transfer.Prog.models_empty q43.stage) q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q24) _ q51 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) q53 _ q55 _ (fun i => (q2 (q5.run
        (q12.run (q20.run (q34.run (q43.run i)))))).toStationField) (@Transfer.Prog.models_empty q43.stage) q52 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q56 :); have q59 := (Transfer.Prog.models_push _
        (fun ρ => Type) q48 _ q58 _ (fun i => Gal((q2 (q5.run (q12.run (q20.run (q34.run (q43.run i)))))).K/ℚ)) (@Transfer.Prog.models_empty q43.stage) q57 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q60 _ (fun i =>
        (q2 (q5.run (q12.run (q20.run (q34.run (q43.run i)))))).L) (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q51) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q51 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q60 _ (fun i => (q2 (q5.run (q12.run (q20.run (q34.run (q43.run i)))))).L) q61 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => StationField) q53 _ q55 _
        (fun i => (q2 (q5.run (q12.run (q20.run (q34.run (q43.run i)))))).toStationField) q63 q52 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q64 :); have q67 := (Transfer.Prog.models_push _
        (fun ρ => Type) q48 _ q66 _ (fun i => Matrix (q2 (q5.run (q12.run (q20.run (q34.run (q43.run i)))))).L (q2 (q5.run (q12.run (q20.run (q34.run (q43.run i)))))).L (q2 (q5.run (q12.run (q20.run (q34.run (q43.run i)))))).K) q59 q65 :);
        have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q69 _ (fun i => Gal((q2 (q5.run (q12.run (q20.run (q34.run (q43.run i)))))).K/ℚ) → Matrix
        (q2 (q5.run (q12.run (q20.run (q34.run (q43.run i)))))).L (q2 (q5.run (q12.run (q20.run (q34.run (q43.run i)))))).L (q2 (q5.run (q12.run (q20.run (q34.run (q43.run i)))))).K) q49 q68 :); have q71 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q70 :); have q192 := (fun (q72 : Reidx q43.stage) (q73 : (i : ShelfModel.Sample) → Fin (q7 (q12.run (q20.run (q34.run (q43.run (q72.run i)))))) → Gal((q2 (q5.run (q12.run (q20.run (q34.run (q43.run
        (q72.run i))))))).K/ℚ) → Matrix (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run i))))))).L (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run i))))))).L (q2 (q5.run (q12.run (q20.run (q34.run (q43.run
        (q72.run i))))))).K) (q74 : Rep q72.stage a q73) => have q116 := (fun (q75 : Obj.El Quota) (q76 : Reidx q72.stage) (q77 : (i : ShelfModel.Sample) → Fin (q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run i))))))))
        (q78 : Rep q76.stage q75 q77) => have q79 := (Rep.reidx (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q20) q34) q43) q72) q76 :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run i)))))))) (@Transfer.Prog.models_empty q76.stage) q79 :);
        have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q27 _ q24 _ (fun i => (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run
        (q76.run i)))))))).toScenery) (@Transfer.Prog.models_empty q76.stage) q81 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q24) _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q53 _ q55 _ (fun i => (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run i)))))))).toStationField) (@Transfer.Prog.models_empty q76.stage) q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Gal(ρ.2.K/ℚ)) _ _ q84 :); have q114 := (fun (q86 : Obj.El q58) (q87 : Reidx q76.stage) (q88 : (i : ShelfModel.Sample) → Gal((q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).K/ℚ))
        (q89 : Rep q87.stage q86 q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q27 _ q24 _ (fun i => (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).toScenery)
        (@Transfer.Prog.models_empty q87.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q27 (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q87.stage)
        (@Rep.reidx _ q4 _ z.p _ q79 q87))) :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q24) _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => StationField) q53 _ q55 _ (fun i => (q2 (q5.run (q12.run
        (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).toStationField) (@Transfer.Prog.models_empty q87.stage) q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q60 _ (fun i => (q2 (q5.run (q12.run
        (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).L) q92 (@Transfer.Prog.rep_readType _ _ _ _ _ q90) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q60 _ (fun i => (q2 (q5.run (q12.run (q20.run
        (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).L) q93 (@Transfer.Prog.rep_readType _ _ _ _ _ q90) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q60 _ (fun i => (q2 (q5.run (q12.run (q20.run (q34.run
        (q43.run (q72.run (q76.run (q87.run i))))))))).L) (@Transfer.Prog.models_empty q87.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q90) :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q90 :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q60 _ (fun i => (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).L) q95 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q53 _ q55 _ (fun i => (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).toStationField) q97 q91 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q58 _ (fun i => Gal((q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).K/ℚ))
        (@Transfer.Prog.models_empty q87.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q92) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q66 _ (fun i => Matrix (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run
        (q76.run (q87.run i))))))))).L (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).L (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).K) q100 q99 :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i)))))))) (@Transfer.Prog.models_empty q87.stage) (@Rep.reidx _ _ _ q9 _
        (@Rep.reidx _ _ _ q9 _ (@Rep.reidx _ _ _ q9 _ q45 q72) q76) q87) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ Quota _ (fun i => Fin
        (q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))) (@Transfer.Prog.models_empty q87.stage) q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q69 _ (fun i => Gal((q2 (q5.run (q12.run
        (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).K/ℚ) → Matrix (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).L (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run
        (q87.run i))))))))).L (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).K) q104 (@Transfer.Prog.rep_readType _ _ _ _ _ q101) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
        (Arr Quota q69) _ a _ (fun i => q73 (q76.run (q87.run i))) q105 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q73 q74 q76) q87) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Quota _ q75 _ (fun i => q77
        (q87.run i)) q106 (@Rep.reidx _ _ _ q75 q77 q78 q87) :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Quota q69 a q75) _ q107 :); have q109 := (@Transfer.Prog.models_push q87.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q58 q66) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q48 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q48 Transfer.Prog.empty q58) q66)
        (ieval a q75) (fun i => ⟨⟨PUnit.unit, Gal((q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).K/ℚ)⟩, Matrix (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).L
        (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).L (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).K⟩) (fun i => q73 (q76.run (q87.run i)) (q77
        (q87.run i))) q101 q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q58 _ q86 _ q88 q109 q89 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q58 q66 (ieval a q75) q86) _ q110 :);
        have q112 := (@Transfer.Prog.models_push q87.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (NF.mat q55 q60 q60) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) q48 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q48 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q53 Transfer.Prog.empty q55) q60) q60)
        (ieval (ieval a q75) q86) (fun i => ⟨⟨⟨PUnit.unit, (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).toStationField⟩, (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run
        (q87.run i))))))))).L⟩, (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run (q87.run i))))))))).L⟩) (fun i => q73 (q76.run (q87.run i)) (q77 (q87.run i)) (q88 i)) q94 q111 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
        Integral ρ.2) _ _ q112 :) :); (@Transfer.tr_all q76.stage q58 (fun i => Gal((q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q76.run i)))))))).K/ℚ)) (fun σ => Params.OK q54 (ieval (ieval a q75) σ)) (fun i σ => Integral (q73
        (q76.run i) (q77 i) σ)) q85 q114 :) :); have q117 := (Transfer.tr_all Quota _ (fun i => Params.OkB q54 (ieval a i)) (fun i i_1 => ∀ (σ : Gal((q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run i))))))).K/ℚ)), Integral
        (q73 i i_1 σ)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q9 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ q9 _ q45 q72))) q116 :); have q191 := (fun (q118 : Reidx q72.stage)
        (q119 : ∀ (i : ShelfModel.Sample) (i_1 : Fin (q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run i)))))))) (σ : Gal((q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run i)))))))).K/ℚ)), Integral (q73
        (q118.run i) i_1 σ)) => have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run i))))))) (@Transfer.Prog.models_empty q118.stage)
        (@Rep.reidx _ _ _ q9 _ (@Rep.reidx _ _ _ q9 _ q45 q72) q118) :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q120 :); have q128 := (Rep.reidx (Rep.reidx (Rep.reidx q37 q43) q72) q118 :); have q136 := (Rep.reidx
        (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q20) q34) q43) q72) q118 :);
        have q166 : (∀ (q122 : Obj.El Quota) (q123 : Reidx q118.stage) (q124 : (i : ShelfModel.Sample) → Fin (q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))), Rep q123.stage (α := fun
          (i : ShelfModel.Sample) => Fin (q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))) q122 q124 → Transfer.Tr q123.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun
          (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q22
          (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q22 Transfer.Prog.empty (Quote.x c + Params.htB q54 (ieval a q122))) (Quote.y c))) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst
          (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () ((q36 (q43.run (q72.run (q118.run (q123.run i))))).x + HDiv.hDiv (α := ℝ) (⨆ (i_1 : Gal((q2 (q5.run
          (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).K/ℚ)), rowHt (q73 (q118.run (q123.run i)) (q124 i) i_1)) (Nat.cast (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run
          (q123.run i))))))))).dial.n))) (q36 (q43.run (q72.run (q118.run (q123.run i))))).y)) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () ((q36
          (q43.run (q72.run (q118.run (q123.run i))))).x + HDiv.hDiv (α := ℝ) (⨆ (i_1 : Gal((q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).K/ℚ)), rowHt (q73 (q118.run (q123.run i)) (q124 i) i_1))
          (Nat.cast (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).dial.n))) (q36 (q43.run (q72.run (q118.run (q123.run i))))).y) : ℝ)) := (fun (q122 : Obj.El Quota) (q123 : Reidx q118.stage)
        (q124 : (i : ShelfModel.Sample) → Fin (q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))) (q125 : Rep q123.stage q122 q124) => let q126 := (Params.htB q54 (ieval a q122) :);
        have q127 := (@instAddHy._proof_1 ℝ Real.instAdd (Quote.x c) q126 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) (fixed QuoteData) _ c _ (fun i => q36 (q43.run (q72.run (q118.run (q123.run i)))))
        (@Transfer.Prog.models_empty q123.stage) (Rep.reidx q128 q123) :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (Quote.x._proof_1 c) _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q22 _ (Quote.x c) _ (fun i =>
        (q36 (q43.run (q72.run (q118.run (q123.run i))))).x) (@Transfer.Prog.models_empty q123.stage) q130 :); have q132 := (Params.htB._proof_1 q54 (ieval a q122) :); let q133 := (Transfer.Prog.read
        ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => ℝ) (fun ρ => ⨆ i, rowHt (ρ.2 i)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ =>
        Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) q69 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q48 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q53 Transfer.Prog.empty q55) q60)
        (ieval a q122)) q22 q132 :); have q135 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q133 (hnatCast q134) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q12.run (q20.run
        (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))) (@Transfer.Prog.models_empty q123.stage) (Rep.reidx q136 q123) :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q137 :);
        have q139 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q27 _ q24 _ (fun i => (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).toScenery) (@Transfer.Prog.models_empty q123.stage) q138 :);
        have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q24) _ q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => StationField) q53 _ q54.k _ (fun i => (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run
        (q118.run (q123.run i))))))))).toStationField) (@Transfer.Prog.models_empty q123.stage) q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q54.L _ (fun i => (q2 (q5.run (q12.run (q20.run (q34.run (q43.run
        (q72.run (q118.run (q123.run i))))))))).L) q141 (@Transfer.Prog.rep_readType _ _ _ _ _ q139) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q7 (q12.run (q20.run (q34.run (q43.run (q72.run
        (q118.run (q123.run i)))))))) (@Transfer.Prog.models_empty q123.stage) (@Rep.reidx _ _ _ q9 _ (@Rep.reidx _ _ _ q9 _ (@Rep.reidx _ _ _ q9 _ q45 q72) q118) q123) :); have q144 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ Quota _ (fun i => Fin (q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i)))))))))
        (@Transfer.Prog.models_empty q123.stage) q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q60 _ (fun i => (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).L)
        (@Transfer.Prog.models_empty q123.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q139) :); have q147 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q139 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q60 _
        (fun i => (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).L) q146 q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => StationField) q53 _ q55 _ (fun i => (q2 (q5.run (q12.run (q20.run
        (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).toStationField) q148 q140 :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q149 :); have q151 := (Transfer.Prog.models_push _
        (fun ρ => Type) q48 _ q58 _ (fun i => Gal((q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).K/ℚ)) (@Transfer.Prog.models_empty q123.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q53 _ q55 _ _ (@Transfer.Prog.models_empty q123.stage) q140)) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q66 _ (fun i => Matrix (q2 (q5.run (q12.run (q20.run
        (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).L (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).L (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run
        (q123.run i))))))))).K) q151 q150 :); have q153 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q152 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q69 _ (fun i => Gal((q2 (q5.run (q12.run (q20.run
        (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).K/ℚ) → Matrix (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).L (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run
        (q123.run i))))))))).L (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).K) q145 q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Quota q69) _ a _ (fun i => q73
        (q118.run (q123.run i))) q154 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q73 q74 q118) q123) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Quota _ q122 _ q124 q155 q125 :);
        have q157 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Quota q69 a q122) _ q156 :); have q158 := (@Transfer.Prog.models_push q123.stage ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ =>
        Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) q69 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q48 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q53 Transfer.Prog.empty q55) q60) (ieval a q122) (fun i =>
        ⟨⟨PUnit.unit, (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).toStationField⟩, (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).L⟩) (fun i => q73
        (q118.run (q123.run i)) (q124 i)) q142 q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q22 _ q133 _ (fun i => ⨆ i_1, rowHt (q73 (q118.run (q123.run i)) (q124 i) i_1)) (@Transfer.Prog.models_empty q123.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q132 _ q158) :); have q160 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q134) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q134 _ _
        (@Transfer.Prog.models_empty q123.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q24) _ q139)) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q22 _ (hnatCast q134) _ (fun i => Nat.cast (q2 (q5.run
        (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).dial.n) q159 q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q22 _ q126 _ (fun i => (⨆ i_1, rowHt (q73 (q118.run (q123.run i))
        (q124 i) i_1)) / Nat.cast (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q123.run i))))))))).dial.n) q131 (Transfer.Prog.rep_read _ _ _ _ _ q135 _ q161) :); have q163 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q22 _ (Quote.x c + q126) _ (fun i => (q36 (q43.run (q72.run (q118.run (q123.run i))))).x + (⨆ i_1, rowHt (q73 (q118.run (q123.run i)) (q124 i) i_1)) / Nat.cast (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run
        (q123.run i))))))))).dial.n) (@Transfer.Prog.models_empty q123.stage) (Transfer.Prog.rep_read _ _ _ _ _ q127 _ q162) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q22 _ (Quote.y c) _ (fun i => (q36 (q43.run (q72.run
        (q118.run (q123.run i))))).y) q163 (@Transfer.Prog.rep_read _ _ _ _ _ q22 (Quote.y._proof_1 c) _ q129) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q164 :) :); have q167 := (@Transfer.tr_all q118.stage Quota (fun i =>
        Fin (q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run i)))))))) (fun i => Quote.x c + Params.htB q54 (ieval a i) ≤ Quote.y c) (fun i i_1 => (q36 (q43.run (q72.run (q118.run i)))).x + (⨆ i_2, rowHt (q73
        (q118.run i) i_1 i_2)) / Nat.cast (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run i)))))))).dial.n ≤ (q36 (q43.run (q72.run (q118.run i)))).y) q121 q166 :); have q190 := (fun (q168 : Reidx q118.stage)
        (q169 : ∀ (i : ShelfModel.Sample) (i_1 : Fin (q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run i))))))))), (q36 (q43.run (q72.run (q118.run (q168.run i))))).x + (⨆ i_2, rowHt (q73 (q118.run
        (q168.run i)) i_1 i_2)) / Nat.cast (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run i))))))))).dial.n ≤ (q36 (q43.run (q72.run (q118.run (q168.run i))))).y) => have q170 := (Transfer.tr_eq _ _ _ _ _ _
        (@Transfer.Prog.rep_read _ _ _ _ _ _ q14 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.p _ q136 q168))) (@Rep.reidx _ _ _ q9 _ (@Rep.reidx _ _ _ q9 _
        (@Rep.reidx _ _ _ q9 _ q45 q72) q118) q168) :); have q188 := (fun (q171 : Reidx q168.stage) (q172 : ∀ (i : ShelfModel.Sample), (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run
        (q171.run i)))))))))).pad = q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run (q171.run i))))))))) => have q173 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q12.run
        (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run (q171.run i)))))))))) (@Transfer.Prog.models_empty q171.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ q136 q168) q171) :); have q174 := (Transfer.Prog.models_push _
        (fun ρ => QuoteData) (fixed QuoteData) _ c _ (fun i => q36 (q43.run (q72.run (q118.run (q168.run (q171.run i)))))) q173 (Rep.reidx (Rep.reidx q128 q168) q171) :); have q175 := (Rep.reidx (@Rep.reidx _ _ _ q9 _ (@Rep.reidx _ _ _ q9 _
        (@Rep.reidx _ _ _ q9 _ q45 q72) q118) q168) q171 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run
        (q171.run i))))))))) q174 q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K) (Params.Cart q54) _ a _ (fun i => q73 (q118.run (q168.run (q171.run i)))) q176
        (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q73 q74 q118) q168) q171) :); have q178 := (@Transfer.Prog.models_assumeProof q171.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) × (Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K)) (fun ρ => ρ.1.1.1.2.pad = ρ.1.2) (q15 = q9) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) (fun ρ => Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K) (Params.Cart q54) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × QuoteData) (fun ρ =>
        ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => QuoteData) (fixed QuoteData) q16 c) q9) a) (OAI.NumberTheory.EllipticRank.Casting.Playhouse.ticketNo._proof_3 z) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run
        (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run (q171.run i)))))))))⟩, q36 (q43.run (q72.run (q118.run (q168.run (q171.run i)))))⟩, q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run
        (q171.run i))))))))⟩, q73 (q118.run (q168.run (q171.run i)))⟩) q172 q177 :); have q179 := (Transfer.Prog.rep_read _ _ _ _ _ (cart._proof_2 z c a) _ q178 :); have q180 := (@Transfer.Prog.models_push q171.stage
        ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Adverts z) q16 (cart z c a) (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run (q171.run i)))))))))⟩) (fun i =>
        { x := fun x => (q36 (q43.run (q72.run (q118.run (q168.run (q171.run i)))))).x, y := (q36 (q43.run (q72.run (q118.run (q168.run (q171.run i)))))).y, s := (q36 (q43.run (q72.run (q118.run (q168.run (q171.run i)))))).s, A := fun j =>
            q73 (q118.run (q168.run (q171.run i))) (Fin.cast (cart._proof_5 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run (q171.run i)))))))))⟩, q36 (q43.run (q72.run (q118.run (q168.run
        (q171.run i)))))⟩, q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run (q171.run i))))))))⟩, q73 (q118.run (q168.run (q171.run i)))⟩, q172 i⟩) j) }) q173 q179 :); have q181 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Flyer.room ρ.2 1 ρ.2.y) _ _ q180 :); have q186 : (∀ (q182 : ShelfModel.Sample), let π : Fin (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run (q171.run q182)))))))))).pad → Fin (q7 (q12.run (q20.run
                                                                                          (q34.run (q43.run (q72.run (q118.run (q168.run (q171.run q182))))))))) := Fin.cast (ticketNo._proof_1 ⟨Sigma.mk (β := fun
                                               (ρ : (_ : PUnit.{1}) × Production) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run
                                               (q171.run q182))))))))))) (q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run (q171.run q182))))))))), q13 (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run
                                               (q171.run q182)))))))⟩); Flyer.room { x := fun (x : Scenery.Pad (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run (q171.run q182)))))))))).toScenery) => (q36 (q43.run
                                                                                       (q72.run (q118.run (q168.run (q171.run q182)))))).x, y := (q36 (q43.run (q72.run (q118.run (q168.run (q171.run q182)))))).y, s := (q36 (q43.run (q72.run
                                                                                       (q118.run (q168.run (q171.run q182)))))).s, A := fun (j : Scenery.Pad (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run
                                                                                       (q171.run q182)))))))))).toScenery) => q73 (q118.run (q168.run (q171.run q182))) (Fin.cast (cart._proof_5 ⟨Sigma.mk (β := fun
                                               (ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) => Fin ρ.2 → Gal((Production.toProgram ρ.1.1.2).K/ℚ) → Matrix (Production.toProgram ρ.1.1.2).L (Production.toProgram ρ.1.1.2).L
                                               (Production.toProgram ρ.1.1.2).K) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => QuoteData) (Sigma.mk
                                               (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run (q171.run q182))))))))))) (q36 (q43.run (q72.run (q118.run
                                               (q168.run (q171.run q182))))))) (q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run (q171.run q182)))))))))) (q73 (q118.run (q168.run
                                               (q171.run q182)))), q172 q182⟩) j) } (OfNat.ofNat (nat_lit 1)) (Flyer.y (z := (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run
                                               (q171.run q182)))))))))).toScenery) { x := fun (x : Scenery.Pad (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run (q171.run q182)))))))))).toScenery) => (q36 (q43.run
                                                                                       (q72.run (q118.run (q168.run (q171.run q182)))))).x, y := (q36 (q43.run (q72.run (q118.run (q168.run (q171.run q182)))))).y, s := (q36 (q43.run (q72.run
                                                                                       (q118.run (q168.run (q171.run q182)))))).s, A := fun (j : Scenery.Pad (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run
                                                                                       (q171.run q182)))))))))).toScenery) => q73 (q118.run (q168.run (q171.run q182))) (Fin.cast (cart._proof_5 ⟨Sigma.mk (β := fun
                                               (ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) => Fin ρ.2 → Gal((Production.toProgram ρ.1.1.2).K/ℚ) → Matrix (Production.toProgram ρ.1.1.2).L (Production.toProgram ρ.1.1.2).L
                                               (Production.toProgram ρ.1.1.2).K) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => QuoteData) (Sigma.mk
                                               (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (q2 (q5.run (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run (q171.run q182))))))))))) (q36 (q43.run (q72.run (q118.run
                                               (q168.run (q171.run q182))))))) (q7 (q12.run (q20.run (q34.run (q43.run (q72.run (q118.run (q168.run (q171.run q182)))))))))) (q73 (q118.run (q168.run
                                               (q171.run q182)))), q172 q182⟩) j) })) := (fun (q182 : ShelfModel.Sample) => let q183 := (q43.run (q72.run (q118.run (q168.run (q171.run q182)))) :); have q184 := (q44 (q72.run (q118.run
        (q168.run (q171.run q182)))) :); (q0 _ _ (q13 (q20.run (q34.run q183))) (q35 q183) q184 (q119 (q168.run (q171.run q182))) (q169 (q171.run q182)) (q172 q182) :) :); have q187 := (Transfer.finish (Advert.AllClear
        (cart z c a)) _ q181 q186 :); (Transfer.doneBase q171.stage _ q187 :) :); (Transfer.dischargeProof _ _ _ (id (OAI.NumberTheory.EllipticRank.Casting.Playhouse.ticketNo._proof_3 z)) _ q170 q188 :) :);
        (Transfer.dischargeProof _ _ _ fit _ q167 q190 :) :); (Transfer.dischargeProof _ _ _ ok _ q117 q191 :) :); (Transfer.discharge _ _ (Params.Cart q54) _ _ q71 q192 :) :); (Transfer.dischargeProof _ _ _ y _ q42 q194 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34.stage Type QuoteData) q195 :) :); (Transfer.dischargeProof _ _ _ pn _ q33 q197 :) :); (Transfer.dischargeProof _ _ _ rfl _ q19 q198 :) :); (Transfer.dischargeProof _ _ _ (id
        (pad z)) _ (Transfer.tr_eq _ _ _ _ _ _ q11 q8) q199 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℕ) q201 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q203 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q205 :)
      exact Transfer.doneClose _ _ q207); rename_i qc0; clear c a cart_kind hc ha step qc0 h dyad l xy ok fit pn y; intro P capture capture pn c y a ok fit capture π)
  have short x : P.raw x ≤ P.n * x := by
    unfold Scenery.raw
    gcongr
    apply sub_le_self; unfold Scenery.fold; positivity
  refine ⟨⟨one_ne_zero,fun j σ => ?_⟩,mul_nonneg (Nat.cast_nonneg _) y,
    fun j σ => ?_,?_⟩
  · rw [show ((1:𝓞 P.K):P.K) = 1 from rfl,one_smul]
    exact ok _ σ
  · rw [show ((1:𝓞 P.K):P.K) = 1 from rfl,one_smul]
    change P.raw c.x + rowHt (a (π j) σ) ≤ _
    have f := fit (π j)
    rw [← le_sub_iff_add_le', div_le_iff₀' pn] at f
    refine (add_le_add (short _) ((le_ciSup
      (Set.finite_range (fun i => rowHt (a (π j) i))).bddAbove σ).trans f)).trans_eq ?_
    change P.n * c.x + P.n * (c.y - c.x) = P.n * c.y
    ring
  · rw [show ((1:𝓞 P.K):P.K) = 1 from rfl, house_one, add_zero]
    exact short _

set_option maxHeartbeats 4000000 in
lemma blur {p : HPrime} {m : ℕˢ} (hp : z.high.Has p) (mb : m ≤ z.high.booking)
    {A : z.Col} (b : z.high.Buys c A) :
    (Transfer.Prog.readProp ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Gal((delta% ρ.2).K/ℚ) → Matrix (delta% ρ.2).L (delta% ρ.2).L (delta% ρ.2).K)) × Nat.Primes) × ℕ) (fun ρ =>
       ∀ (σ : Gal((delta% (delta% (delta% (delta% ρ.1).1).1).2).K/ℚ)), Rect.Blurred ((delta% (delta% (delta% ρ.1).1).2) σ) ((delta% (delta% ρ.1).2).val ^ (delta% ρ.2))) (Transfer.Prog.push
      ((_ : (ρ : (_ : PUnit.{1}) × Production) × (Gal((delta% ρ.2).K/ℚ) → Matrix (delta% ρ.2).L (delta% ρ.2).L (delta% ρ.2).K)) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
      ((ρ : (_ : PUnit.{1}) × Production) × (Gal((delta% ρ.2).K/ℚ) → Matrix (delta% ρ.2).L (delta% ρ.2).L (delta% ρ.2).K)) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
      Gal((delta% ρ.2).K/ℚ) → Matrix (delta% ρ.2).L (delta% ρ.2).L (delta% ρ.2).K) (Col z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) A) p) m)) := by
  have dv : (Transfer.Prog.readProp ((_ : (_ : (_ : (_ : PUnit.{1}) × Nat.Primes) × ℕ) × Production) × ℝ) (fun ρ =>
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).val ^ (delta% (delta% (delta% ρ.1).1).2) ∣ ∏ p ∈ (delta% (delta% ρ.1).2).primes, p.val ^ ⌈(delta% ρ.2) * Nat.cast (delta% (delta% ρ.1).2).dial.n⌉₊) (Transfer.Prog.push
    ((_ : (_ : (_ : PUnit.{1}) × Nat.Primes) × ℕ) × Production) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Nat.Primes) × ℕ) (fun ρ => Production) (fixed Production) (Transfer.Prog.push ((_ : PUnit.{1}) × Nat.Primes)
    (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Nat.Primes) hPrimes Transfer.Prog.empty p) m) (delta% z.1)) (Params.floorWide (high z)))) := by
    (suffices q0 : ∀ (P : Production) {p : Nat.Primes}, p ∈ P.primes → ∀ {m : ℕ} (capture : ℝ), m ≤ ⌈capture * Nat.cast P.dial.n⌉₊ → p.val ^ m ∣ ∏ p ∈ P.primes, p.val ^ ⌈capture * Nat.cast P.dial.n⌉₊ from (by
        set_option backward.isDefEq.respectTransparency false in
        let q9 := sceneOf z.p
        let q14 := high z
        have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q50 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Type Nat.Primes) :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
          (sceneOf._proof_1 z.p) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q9 _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q11 :);
          have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q9) _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q14.primes _ (fun i => (q2 (q4.run i)).primes) q8 q13 :);
          have q48 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q4.stage p q6) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q6 q15 q7 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2 ∈ ρ.1.2) _ _ q16 :); have q47 := (fun (q18 : Reidx q4.stage) (q19 : ∀ (i : ShelfModel.Sample), q6 (q18.run i) ∈ (q2 (q4.run (q18.run i))).primes) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
          (fixed Scenery) _ q9 _ (fun i => (q2 (q4.run (q18.run i))).toScenery) (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q4) q18))) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q9) _ q26 :); have q45 := (fun (q20 : ShelfModel.Sample → ℕ)
          (q21 : Rep q18.stage m q20) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q20 (@Transfer.Prog.models_empty q18.stage) q21 :); have q43 := (fun (q22 : ShelfModel.Sample → ℝ) (q23 : Rep q18.stage
          (Params.floorWide q14) q22) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Params.floorWide q14) _ q22 (@Transfer.Prog.models_empty q18.stage) q23 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q14.n _ (fun i => (q2 (q4.run (q18.run i))).dial.n) q25 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.booking._proof_1 q14) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (Params.booking q14) _ (fun i => ⌈q22 i * Nat.cast (q2 (q4.run (q18.run i))).dial.n⌉₊) q24 q29 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q42 := (fun (q32 : Reidx q18.stage)
          (q33 : ∀ (i : ShelfModel.Sample), q20 (q32.run i) ≤ ⌈q22 (q32.run i) * Nat.cast (q2 (q4.run (q18.run (q32.run i)))).dial.n⌉₊) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q18.run
          (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q7 q18) q32) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q20 (q32.run i)) q34 (Rep.reidx q21 q32) :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q18.run (q32.run i)))) q35 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q18) q32) :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Params.floorWide q14) _ (fun i => q22 (q32.run i)) q36 (Rep.reidx q23 q32) :); have q38 := (Transfer.Prog.tr_readProp _ ((fun ρ =>
          ρ.1.1.1.2.val ^ ρ.1.1.2 ∣ ∏ p ∈ ρ.1.2.primes, p.val ^ ⌈ρ.2 * Nat.cast ρ.1.2.dial.n⌉₊ : ((_ : (_ : (_ : (_ : PUnit.{1}) × Nat.Primes) × ℕ) × Production) × ℝ → Prop)) :) _ _ q37 :); have q40 := (fun (q39 : ShelfModel.Sample) => q0 _
          (q19 (q32.run q39)) _ (q33 q39) :); (Transfer.doneBase q32.stage _ (Transfer.finish _ _ q38 q40) :) :); (Transfer.dischargeProof _ _ _ mb _ q31 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q18.stage Type ℝ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℕ) q45 :) :); (Transfer.dischargeProof _ _ _ hp _ q17 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q4.stage Type Nat.Primes) q48 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q52 :)
        exact Transfer.doneClose _ _ q54); clear p m hp mb; intro P p hp m capture mb)
    exact (pow_dvd_pow _ mb).trans (Finset.dvd_prod_of_mem (fun p => p.val ^ _) hp)
  rcases b with rfl | ⟨B,rfl,_,ok,_⟩
  · (suffices q0 : ∀ (P : Production), ∀ {x11 : Nat.Primes}, ∀ {x12 : ℕ}, ∀ (σ : @AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩)) (@DivisionRing.toRatAlgebra P.K _
       (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))), @Rect.Blurred P.K P.L _ (@OfNat.ofNat ((@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))
       (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))) → Matrix P.L P.L P.K) (nat_lit 0) _ σ) (x11.val ^ x12) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q11 := (high z).k
        have q12 := NF.instZeroElArrMat._proof_1 q11 (NF.Gal q11) ((high z).L)
        have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q33 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q13 :);
          have q15 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
          (snapshot._proof_1 (sceneOf z.p)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q11 _ (fun i => (q2 (q4.run i)).toStationField) (@Transfer.Prog.models_empty q4.stage) q16 :);
          have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal q11) _ (fun i => Gal((q2 (q4.run i)).K/ℚ))
          (@Transfer.Prog.models_empty q4.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q2 (q4.run i)).L) q19 (@Transfer.Prog.rep_readType _ _ _ _ _ q15) :);
          have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q11 _ (fun i => (q2 (q4.run i)).toStationField) q20 q16 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
          Gal(ρ.2.K/ℚ) → Matrix ρ.2.L ρ.2.L ρ.2.K) (Col z) _ 0 _ (fun i => 0) q10 (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q21) :); have q31 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q4.stage p q6) =>
          have q23 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q6 q22 q7 :); have q29 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q4.stage m q8) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ m _ q8 q23 q9 :); have q25 := (Transfer.Prog.tr_readProp _ ((fun ρ => ∀ (σ : Gal(ρ.1.1.1.2.K/ℚ)), Rect.Blurred (ρ.1.1.2 σ)
          (ρ.1.2.val ^ ρ.2) : ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Gal(ρ.2.K/ℚ) → Matrix ρ.2.L ρ.2.L ρ.2.K)) × Nat.Primes) × ℕ → Prop)) :) _ _ q24 :); have q27 := (fun (q26 : ShelfModel.Sample) => @q0 (q2 (q4.run q26)) (q6 q26)
          (q8 q26) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q25 q27) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q4.stage Type Nat.Primes) q31 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q35 :)
        exact Transfer.doneClose _ _ q37); clear p m hp mb dv; intro P p m); exact fun _ => Rect.blurred_zero _
  · (suffices q0 : ∀ (P : Production), ∀ (capture : ℝ), ∀ (x16 : (@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩)) (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1
       ⟨PUnit.unit, P.toStationField⟩))) → Matrix P.L P.L P.K), (∀ (σ : @AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩)) (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1
       ⟨PUnit.unit, P.toStationField⟩))), Integral
       (x16 σ)) → ∀ {x18 : Nat.Primes}, ∀ {x19 : ℕ}, (x18.val ^ x19 ∣ ∏ p ∈ P.primes, p.val ^ ⌈capture * Nat.cast P.dial.n⌉₊) → ∀ (x21 : Finite P.L), let d : Nat := ∏ p ∈ P.primes, @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@Subtype.val Nat (fun (p : Nat) => Nat.Prime p) p) (@Nat.ceil Real Real.semiring Real.partialOrder
       (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) capture (@Nat.cast Real Real.instNatCast P.dial.n)));
       ∀ (σ : @AlgEquiv Rat P.K P.K Rat.commSemiring (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))) (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K
       (@Field.toSemifield P.K P.field))) (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField)))
       (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField)))), @Rect.Blurred P.K P.L P.field (@HMul.hMul
       (@AlgEquiv Rat P.K P.K Rat.commSemiring (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))) (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K
       (@Field.toSemifield P.K P.field))) (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField)))
       (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField))) → Matrix P.L P.L P.K)
       (@AlgEquiv Rat P.K P.K Rat.commSemiring (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))) (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K
       (@Field.toSemifield P.K P.field))) (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField)))
       (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField))) → Matrix P.L P.L P.K)
       (@AlgEquiv Rat P.K P.K Rat.commSemiring (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))) (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K
       (@Field.toSemifield P.K P.field))) (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField)))
       (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField))) → Matrix P.L P.L P.K) (@instHMul
       (@AlgEquiv Rat P.K P.K Rat.commSemiring (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))) (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K
       (@Field.toSemifield P.K P.field))) (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField)))
       (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField))) → Matrix P.L P.L P.K) (@Pi.instMul
       (@AlgEquiv Rat P.K P.K Rat.commSemiring (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))) (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K
       (@Field.toSemifield P.K P.field))) (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField)))
       (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField)))) (fun (a : @AlgEquiv Rat P.K P.K Rat.commSemiring
       (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))) (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field)))
       (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField))) (@DivisionRing.toRatAlgebra P.K
       (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField)))) => Matrix P.L P.L P.K) fun (i : @AlgEquiv Rat P.K P.K Rat.commSemiring
       (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))) (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field)))
       (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField))) (@DivisionRing.toRatAlgebra P.K
       (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField)))) => @Matrix.instMulOfFintypeOfAddCommMonoid P.L P.K (@Fintype.ofFinite P.L
       (NF.instMulElArrMatOfHFinite._proof_1 (@Sigma.mk (@Sigma (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) => Finite ρ.1.2) fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField)
       fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) => Type) => StationField) => Finite ρ.1.2) => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun (ρ : @Sigma (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun
       (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) fun (ρ : @Sigma (@Sigma
       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) =>
       Type) => StationField) => Finite ρ.1.2) fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) => Finite ρ.1.2) => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) =>
       ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma
       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) => Finite ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma
       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) =>
       Type) => StationField) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun
       (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) => Finite ρ.1.2) => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun
       (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) (fun (ρ : @Sigma (@Sigma
       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) =>
       Type) => StationField) => Finite ρ.1.2) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type)
       fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) (@Sigma.mk PUnit.{1} (fun
       (ρ : PUnit.{1}) => Type) PUnit.unit (@AlgEquiv Rat P.K P.K Rat.commSemiring (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))) (@DivisionSemiring.toSemiring P.K
       (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))) (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit P.toStationField))) (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit P.toStationField))))) P.L) P.toStationField) x21) fun (x : @AlgEquiv Rat P.K P.K Rat.commSemiring (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field)))
       (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))) (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (Params.vert._proof_2 (@Sigma.mk (@Sigma
       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => StationField) => Type) => Matrix ρ.2 ρ.2 ρ.1.2.K) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (@Sigma.mk PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField) P.L) (@HSMul.hSMul P.K (Matrix P.L P.L P.K) (Matrix P.L P.L P.K) (@instHSMul P.K (Matrix P.L P.L P.K) (@Matrix.smul P.L P.L P.K P.K (@instSMulOfMul P.K (@Distrib.toMul P.K
       (@instDistribOfSemiring P.K (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field)))))))) (@Nat.cast P.K (@AddMonoidWithOne.toNatCast P.K (@AddGroupWithOne.toAddMonoidWithOne P.K
       (@Ring.toAddGroupWithOne P.K (@DivisionRing.toRing P.K (@Field.toDivisionRing P.K P.field))))) (∏ p ∈ P.primes, @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@Subtype.val Nat (fun
       (p : Nat) => Nat.Prime p) p) (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) capture
       (@Nat.cast Real Real.instNatCast P.dial.n))))) (@OfNat.ofNat (Matrix P.L P.L P.K) (nat_lit 1) (@One.toOfNat1 (Matrix P.L P.L P.K) (@Matrix.one P.L P.K (fun (a b : P.L) => Classical.propDecidable (@Eq P.L a b))
       (@MulZeroClass.toZero P.K (@instMulZeroClassOfSemiring P.K (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))))) (@AddMonoidWithOne.toOne P.K
       (@AddGroupWithOne.toAddMonoidWithOne P.K (@Ring.toAddGroupWithOne P.K (@DivisionRing.toRing P.K (@Field.toDivisionRing P.K P.field)))))))))))) (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (Params.vert._proof_2
       (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun
       (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) => Matrix ρ.2 ρ.2 ρ.1.2.K) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type)
       (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField) P.L) (@HSMul.hSMul P.K (Matrix P.L P.L P.K) (Matrix P.L P.L P.K) (@instHSMul P.K (Matrix P.L P.L P.K) (@Matrix.smul P.L P.L P.K P.K
       (@instSMulOfMul P.K (@Distrib.toMul P.K (@instDistribOfSemiring P.K (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field)))))))) (@Nat.cast P.K (@AddMonoidWithOne.toNatCast P.K
       (@AddGroupWithOne.toAddMonoidWithOne P.K (@Ring.toAddGroupWithOne P.K (@DivisionRing.toRing P.K (@Field.toDivisionRing P.K P.field))))) (∏ p ∈ P.primes, @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat
       (@Monoid.toNPow Nat Nat.instMonoid))) (@Subtype.val Nat (fun (p : Nat) => Nat.Prime p) p) (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing)
       (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) capture (@Nat.cast Real Real.instNatCast P.dial.n))))) (@OfNat.ofNat (Matrix P.L P.L P.K) (nat_lit 1) (@One.toOfNat1 (Matrix P.L P.L P.K) (@Matrix.one P.L P.K (fun
       (a b : P.L) => Classical.propDecidable (@Eq P.L a b)) (@MulZeroClass.toZero P.K (@instMulZeroClassOfSemiring P.K (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field)))))
       (@AddMonoidWithOne.toOne P.K (@AddGroupWithOne.toAddMonoidWithOne P.K (@Ring.toAddGroupWithOne P.K (@DivisionRing.toRing P.K (@Field.toDivisionRing P.K P.field))))))))))))) => @HSMul.hSMul P.K (Matrix P.L P.L P.K)
       (Matrix P.L P.L P.K) (@instHSMul P.K (Matrix P.L P.L P.K) (@Matrix.smul P.L P.L P.K P.K (@instSMulOfMul P.K (@Distrib.toMul P.K (@instDistribOfSemiring P.K (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K
       (@Field.toSemifield P.K P.field)))))))) (@Nat.cast P.K (@AddMonoidWithOne.toNatCast P.K (@AddGroupWithOne.toAddMonoidWithOne P.K (@Ring.toAddGroupWithOne P.K (@DivisionRing.toRing P.K (@Field.toDivisionRing P.K P.field)))))
       (∏ p ∈ P.primes, @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@Subtype.val Nat (fun (p : Nat) => Nat.Prime p) p) (@Nat.ceil Real Real.semiring Real.partialOrder
       (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) capture (@Nat.cast Real Real.instNatCast P.dial.n))))) (@OfNat.ofNat (Matrix P.L P.L P.K)
       (nat_lit 1) (@One.toOfNat1 (Matrix P.L P.L P.K) (@Matrix.one P.L P.K (fun (a b : P.L) => Classical.propDecidable (@Eq P.L a b)) (@MulZeroClass.toZero P.K (@instMulZeroClassOfSemiring P.K (@DivisionSemiring.toSemiring P.K
       (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))))) (@AddMonoidWithOne.toOne P.K (@AddGroupWithOne.toAddMonoidWithOne P.K (@Ring.toAddGroupWithOne P.K (@DivisionRing.toRing P.K
       (@Field.toDivisionRing P.K P.field))))))))) x16))) (@Distrib.toMul P.K (@instDistribOfSemiring P.K (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field)))))
       (@Semiring.toAddCommMonoid P.K (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field)))))) (fun (x : @AlgEquiv Rat P.K P.K Rat.commSemiring (@DivisionSemiring.toSemiring P.K
       (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))) (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))) (@DivisionRing.toRatAlgebra P.K
       (@Field.toDivisionRing P.K P.field) (Params.vert._proof_2 (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (fun (ρ : @Sigma
       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) => Matrix ρ.2 ρ.2 ρ.1.2.K) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun
       (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit P.toStationField) P.L) (@HSMul.hSMul P.K (Matrix P.L P.L P.K) (Matrix P.L P.L P.K)
       (@instHSMul P.K (Matrix P.L P.L P.K) (@Matrix.smul P.L P.L P.K P.K (@instSMulOfMul P.K (@Distrib.toMul P.K (@instDistribOfSemiring P.K (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K
       (@Field.toSemifield P.K P.field)))))))) (@Nat.cast P.K (@AddMonoidWithOne.toNatCast P.K (@AddGroupWithOne.toAddMonoidWithOne P.K (@Ring.toAddGroupWithOne P.K (@DivisionRing.toRing P.K (@Field.toDivisionRing P.K P.field)))))
       (∏ p ∈ P.primes, @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@Subtype.val Nat (fun (p : Nat) => Nat.Prime p) p) (@Nat.ceil Real Real.semiring Real.partialOrder
       (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) capture (@Nat.cast Real Real.instNatCast P.dial.n))))) (@OfNat.ofNat (Matrix P.L P.L P.K)
       (nat_lit 1) (@One.toOfNat1 (Matrix P.L P.L P.K) (@Matrix.one P.L P.K (fun (a b : P.L) => Classical.propDecidable (@Eq P.L a b)) (@MulZeroClass.toZero P.K (@instMulZeroClassOfSemiring P.K (@DivisionSemiring.toSemiring P.K
       (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))))) (@AddMonoidWithOne.toOne P.K (@AddGroupWithOne.toAddMonoidWithOne P.K (@Ring.toAddGroupWithOne P.K (@DivisionRing.toRing P.K
       (@Field.toDivisionRing P.K P.field)))))))))))) (@DivisionRing.toRatAlgebra P.K (@Field.toDivisionRing P.K P.field) (Params.vert._proof_2 (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun
       (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) =>
       Matrix ρ.2 ρ.2 ρ.1.2.K) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit P.toStationField) P.L) (@HSMul.hSMul P.K (Matrix P.L P.L P.K) (Matrix P.L P.L P.K) (@instHSMul P.K (Matrix P.L P.L P.K) (@Matrix.smul P.L P.L P.K P.K (@instSMulOfMul P.K (@Distrib.toMul P.K
       (@instDistribOfSemiring P.K (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field)))))))) (@Nat.cast P.K (@AddMonoidWithOne.toNatCast P.K (@AddGroupWithOne.toAddMonoidWithOne P.K
       (@Ring.toAddGroupWithOne P.K (@DivisionRing.toRing P.K (@Field.toDivisionRing P.K P.field))))) (∏ p ∈ P.primes, @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@Subtype.val Nat (fun
       (p : Nat) => Nat.Prime p) p) (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) capture
       (@Nat.cast Real Real.instNatCast P.dial.n))))) (@OfNat.ofNat (Matrix P.L P.L P.K) (nat_lit 1) (@One.toOfNat1 (Matrix P.L P.L P.K) (@Matrix.one P.L P.K (fun (a b : P.L) => Classical.propDecidable (@Eq P.L a b))
       (@MulZeroClass.toZero P.K (@instMulZeroClassOfSemiring P.K (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))))) (@AddMonoidWithOne.toOne P.K
       (@AddGroupWithOne.toAddMonoidWithOne P.K (@Ring.toAddGroupWithOne P.K (@DivisionRing.toRing P.K (@Field.toDivisionRing P.K P.field))))))))))))) => @HSMul.hSMul P.K (Matrix P.L P.L P.K) (Matrix P.L P.L P.K) (@instHSMul P.K
       (Matrix P.L P.L P.K) (@Matrix.smul P.L P.L P.K P.K (@instSMulOfMul P.K (@Distrib.toMul P.K (@instDistribOfSemiring P.K (@DivisionSemiring.toSemiring P.K (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))))))))
       (@Nat.cast P.K (@AddMonoidWithOne.toNatCast P.K (@AddGroupWithOne.toAddMonoidWithOne P.K (@Ring.toAddGroupWithOne P.K (@DivisionRing.toRing P.K (@Field.toDivisionRing P.K P.field))))) (∏ p ∈ P.primes, @HPow.hPow Nat Nat Nat
       (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@Subtype.val Nat (fun (p : Nat) => Nat.Prime p) p) (@Nat.ceil Real Real.semiring Real.partialOrder
       (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) capture (@Nat.cast Real Real.instNatCast P.dial.n))))) (@OfNat.ofNat (Matrix P.L P.L P.K)
       (nat_lit 1) (@One.toOfNat1 (Matrix P.L P.L P.K) (@Matrix.one P.L P.K (fun (a b : P.L) => Classical.propDecidable (@Eq P.L a b)) (@MulZeroClass.toZero P.K (@instMulZeroClassOfSemiring P.K (@DivisionSemiring.toSemiring P.K
       (@Semifield.toDivisionSemiring P.K (@Field.toSemifield P.K P.field))))) (@AddMonoidWithOne.toOne P.K (@AddGroupWithOne.toAddMonoidWithOne P.K (@Ring.toAddGroupWithOne P.K (@DivisionRing.toRing P.K
       (@Field.toDivisionRing P.K P.field))))))))) x16 σ) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@Subtype.val Nat (fun (p : Nat) => Nat.Prime p) x18) x19) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q8 := high z
        let q9 := sceneOf z.p
        let q12 := fixed Scenery
        let q20 := Params.bookingNum q8
        let q25 := fixed StationField
        let q26 := q8.k
        let q29 := GermKit.U.standard Type
        let q30 := NF.Gal q26
        let q32 := q8.L
        let q38 := Params.mat q8
        let q69 := NF.mat q26 q32 q32
        let q94 := Params.natMat q8 q20
        let q95 := Params.vert q8 q94
        have q96 := @NF.instMulElArrMatOfHFinite._proof_2 q26 q30 _ (Params.booked._proof_1 q8) q95 B
        let q106 := NF.nn q26 q20
        let q126 := Arr q30 q69
        have q127 := Params.booked._proof_1 q8
        have q157 := fun (q1 : ShelfModel.Stage) => have q155 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q153 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
          (sceneOf._proof_1 z.p) _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q12 _ q9 _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q11 :);
          have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q9) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset Nat.Primes) (HFinset hPrimes) _ q8.primes _ (fun i => (q2 (q4.run i)).primes)
          (@Transfer.Prog.models_empty q4.stage) q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q9) _ q13 :); have q151 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q4.stage (Params.floorWide q8) q6) =>
          have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Params.floorWide q8) _ q6 q15 q7 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8.n _ (fun i => (q2 (q4.run i)).dial.n) q16 q17 :);
          have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.bookingNum._proof_1 q8) _ q18 :); have q149 := (fun (q21 : Reidx q4.stage) (q22 : (∀ (i : ShelfModel.Sample), ∏ p ∈ (q2 (q4.run (q21.run i))).primes, p.val ^ ⌈q6
          (q21.run i) * Nat.cast (q2 (q4.run (q21.run i))).dial.n⌉₊ = ∏ p ∈ (q2 (q4.run (q21.run i))).primes, p.val ^ ⌈q6 (q21.run i) * Nat.cast (q2 (q4.run (q21.run i))).dial.n⌉₊ :)) => have q23 := (Transfer.Prog.models_push _ (fun ρ =>
          Scenery) q12 _ q9 _ (fun i => (q2 (q4.run (q21.run i))).toScenery) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q12 (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q4) q21))) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q9) _ q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) q25 _ q26 _ (fun i => (q2 (q4.run (q21.run i))).toStationField) (@Transfer.Prog.models_empty q21.stage) q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q27 :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q30 _ (fun i => Gal((q2 (q4.run (q21.run i))).K/ℚ)) (@Transfer.Prog.models_empty q21.stage) q28 :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q29 _ q32 _ (fun i => (q2 (q4.run (q21.run i))).L) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q23) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q23 :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q32 _ (fun i => (q2 (q4.run (q21.run i))).L) q33 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q25 _ q26 _ (fun i => (q2 (q4.run
          (q21.run i))).toStationField) q35 q24 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q38 _ (fun i => Matrix (q2
          (q4.run (q21.run i))).L (q2 (q4.run (q21.run i))).L (q2 (q4.run (q21.run i))).K) q31 q37 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q147 := (fun (q41 : Reidx q21.stage)
          (q42 : (i : ShelfModel.Sample) → Gal((q2 (q4.run (q21.run (q41.run i)))).K/ℚ) → Matrix (q2 (q4.run (q21.run (q41.run i)))).L (q2 (q4.run (q21.run (q41.run i)))).L (q2 (q4.run (q21.run (q41.run i)))).K)
          (q43 : Rep q41.stage B q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q21.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q21) q41) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q12 _ q9 _ (fun i => (q2 (q4.run (q21.run
          (q41.run i)))).toScenery) (@Transfer.Prog.models_empty q41.stage) q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q9) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) q25 _ q26 _
          (fun i => (q2 (q4.run (q21.run (q41.run i)))).toStationField) (@Transfer.Prog.models_empty q41.stage) q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q48 :); have q72 := (fun (q50 : Obj.El q30)
          (q51 : Reidx q41.stage) (q52 : (i : ShelfModel.Sample) → Gal((q2 (q4.run (q21.run (q41.run (q51.run i))))).K/ℚ)) (q53 : Rep q51.stage q50 q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q12 _ q9 _ (fun i => (q2
          (q4.run (q21.run (q41.run (q51.run i))))).toScenery) (@Transfer.Prog.models_empty q51.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q12 (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q21) q41) q51))) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q9) _ q54 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) q25 _ q26 _ (fun i => (q2 (q4.run (q21.run (q41.run (q51.run i))))).toStationField) (@Transfer.Prog.models_empty q51.stage) q55 :);
          have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q32 _ (fun i => (q2 (q4.run (q21.run (q41.run (q51.run i))))).L) q56 (@Transfer.Prog.rep_readType _ _ _ _ _ q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q29 _ q32 _ (fun i => (q2 (q4.run (q21.run (q41.run (q51.run i))))).L) q57 (@Transfer.Prog.rep_readType _ _ _ _ _ q54) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q32 _ (fun i => (q2 (q4.run (q21.run
          (q41.run (q51.run i))))).L) (@Transfer.Prog.models_empty q51.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q54) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q54 :); have q61 := (Transfer.Prog.models_push _
          (fun ρ => Type) q29 _ q32 _ (fun i => (q2 (q4.run (q21.run (q41.run (q51.run i))))).L) q59 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => StationField) q25 _ q26 _ (fun i => (q2 (q4.run (q21.run (q41.run
          (q51.run i))))).toStationField) q61 q55 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q30 _ (fun i => Gal((q2 (q4.run
          (q21.run (q41.run (q51.run i))))).K/ℚ)) (@Transfer.Prog.models_empty q51.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q56) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q38 _ (fun i => Matrix (q2 (q4.run
          (q21.run (q41.run (q51.run i))))).L (q2 (q4.run (q21.run (q41.run (q51.run i))))).L (q2 (q4.run (q21.run (q41.run (q51.run i))))).K) q64 q63 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q30 q38) _ B _
          (fun i => q42 (q51.run i)) q65 (@Rep.reidx _ _ _ B q42 q43 q51) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q30 _ q50 _ q52 q66 q53 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q30 q38 B q50) _ q67 :); have q70 := (@Transfer.Prog.models_push q51.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q69 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) q29 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q29 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q25 Transfer.Prog.empty q26) q32) q32) (ieval B q50) (fun i => ⟨⟨⟨PUnit.unit, (q2 (q4.run (q21.run (q41.run (q51.run i))))).toStationField⟩, (q2 (q4.run (q21.run (q41.run (q51.run i))))).L⟩, (q2 (q4.run (q21.run
          (q41.run (q51.run i))))).L⟩) (fun i => q42 (q51.run i) (q52 i)) q58 q68 :); (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q70 :) :); have q73 := (@Transfer.tr_all q41.stage q30 (fun i => Gal((q2 (q4.run (q21.run
          (q41.run i)))).K/ℚ)) (fun σ => Params.OK q8 (ieval B σ)) (fun i σ => Integral (q42 i σ)) q49 q72 :); have q146 := (fun (q74 : Reidx q41.stage) (q75 : ∀ (i : ShelfModel.Sample) (σ : Gal((q2 (q4.run (q21.run (q41.run
          (q74.run i))))).K/ℚ)), Integral (q42 (q74.run i) σ)) => have q80 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q21) q41) q74 :); have q144 := (fun (q76 : ShelfModel.Sample → Nat.Primes) (q77 : Rep q74.stage p q76) =>
          have q81 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q76 (@Transfer.Prog.models_empty q74.stage) q77 :); have q142 := (fun (q78 : ShelfModel.Sample → ℕ) (q79 : Rep q74.stage m q78) =>
          have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q78 q81 q79 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q21.run (q41.run
          (q74.run i))))) q82 q80 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Params.floorWide q8) _ (fun i => q6 (q21.run (q41.run (q74.run i)))) q83 (Rep.reidx (Rep.reidx (Rep.reidx q7 q21) q41) q74) :);
          have q85 := (Transfer.Prog.tr_readProp _ ((fun ρ =>
          ρ.1.1.1.2.val ^ ρ.1.1.2 ∣ ∏ p ∈ ρ.1.2.primes, p.val ^ ⌈ρ.2 * Nat.cast ρ.1.2.dial.n⌉₊ : ((_ : (_ : (_ : (_ : PUnit.{1}) × Nat.Primes) × ℕ) × Production) × ℝ → Prop)) :) _ _ q84 :); have q141 := (fun (q86 : Reidx q74.stage)
          (q87 : (∀ (i : ShelfModel.Sample), (q76 (q86.run i)).val ^ q78 (q86.run i) ∣ ∏ p ∈ (q2 (q4.run (q21.run (q41.run (q74.run (q86.run i)))))).primes, p.val ^ ⌈q6 (q21.run (q41.run (q74.run (q86.run i)))) * Nat.cast (q2 (q4.run
          (q21.run (q41.run (q74.run (q86.run i)))))).dial.n⌉₊ :)) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q12 _ q9 _ (fun i => (q2 (q4.run (q21.run (q41.run (q74.run (q86.run i)))))).toScenery)
          (@Transfer.Prog.models_empty q86.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q12 (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q86.stage)
          (@Rep.reidx _ _ _ z.p _ q80 q86))) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q32 _ (fun i => (q2 (q4.run (q21.run (q41.run (q74.run
          (q86.run i)))))).L) (@Transfer.Prog.models_empty q86.stage) q89 :); have q91 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q90 :); have q108 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q21) q41) q74) q86 :);
          have q139 := (fun (q92 : Reidx q86.stage) (q93 : ∀ (i : ShelfModel.Sample), Finite (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L) => have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q92.stage) (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ q80 q86) q92)) :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
          Scenery) q12 _ q9 _ (fun i => (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).toScenery) (@Transfer.Prog.models_empty q92.stage) q97 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _
          (snapshot._proof_1 q9) _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => StationField) q25 _ q26 _ (fun i => (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).toStationField)
          (@Transfer.Prog.models_empty q92.stage) q99 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q30 _ (fun i => Gal((q2 (q4.run
          (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K/ℚ)) (@Transfer.Prog.models_empty q92.stage) q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q32 _ (fun i => (q2 (q4.run (q21.run (q41.run (q74.run
          (q86.run (q92.run i))))))).L) q102 (@Transfer.Prog.rep_readType _ _ _ _ _ q98) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => StationField) q25 _ q26 _ (fun i => (q2 (q4.run (q21.run (q41.run (q74.run (q86.run
          (q92.run i))))))).toStationField) q103 q99 :); have q105 := (@Transfer.Prog.models_assumeProof q92.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q29 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q29 Transfer.Prog.empty q30) q32) q26)
          (Params.booked._proof_1 q8) (fun i => ⟨⟨⟨PUnit.unit, Gal((q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K/ℚ)⟩, (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L⟩, (q2 (q4.run (q21.run (q41.run
          (q74.run (q86.run (q92.run i))))))).toStationField⟩) q93 q104 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Finset Nat.Primes) (HFinset hPrimes) _ q8.primes _ (fun i => (q2 (q4.run (q21.run (q41.run (q74.run (q86.run
          (q92.run i))))))).primes) (@Transfer.Prog.models_empty q92.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_7 q9) _ q98) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Params.floorWide q8) _
          (fun i => q6 (q21.run (q41.run (q74.run (q86.run (q92.run i)))))) q107 (Rep.reidx q108 q92) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q9) _ q98 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q8.n _ (fun i => (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).dial.n) q109 q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.bookingNum._proof_1 q8) _ q111 :);
          have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => ∏ p ∈ (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).primes, p.val ^ ⌈q6 (q21.run (q41.run (q74.run (q86.run
          (q92.run i))))) * Nat.cast (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).dial.n⌉₊ :) q100 q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q26 q20) _ q113 :);
          have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q32 _ (fun i => (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L) q100 (@Transfer.Prog.rep_readType _ _ _ _ _ q98) :);
          have q116 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q98 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q32 _ (fun i => (q2 (q4.run (q21.run (q41.run (q74.run (q86.run
          (q92.run i))))))).L) q115 q116 :); have q118 := (@Transfer.Prog.models_push q92.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K) (NF.K q26) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) q29 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q29 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q25 Transfer.Prog.empty q26) q32) q32) q106 (fun i => ⟨⟨⟨PUnit.unit, (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).toStationField⟩, (q2 (q4.run (q21.run (q41.run (q74.run (q86.run
          (q92.run i))))))).L⟩, (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L⟩) ((fun i => Nat.cast (∏ p ∈ (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).primes, p.val ^ ⌈q6 (q21.run (q41.run
          (q74.run (q86.run (q92.run i))))) * Nat.cast (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).dial.n⌉₊) : ((i : ShelfModel.Sample) → (q2 (q4.run (q21.run (q41.run (q74.run (q86.run
          (q92.run i))))))).K)) :) q117 q114 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q26 q32) _ (@Transfer.Prog.models_push _ _ _ q25 _ q26 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q29 _ q32 _ _
          (@Transfer.Prog.models_empty q92.stage) q116) q99) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q69 _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix (q2 (q4.run (q21.run
          (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 (q4.run
          (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (@Matrix.one ((q2 (q4.run (q21.run
          (q41.run (q74.run (q86.run (q92.run i))))))).L) ((q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (fun a b => Classical.propDecidable (a = b)) _ _))) q118 q119 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _
          (NF.instSMulElKMat._proof_1 q26 q32 q32 q106 1) _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => StationField) q25 _ q8.k _ (fun i => (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).toStationField)
          (@Transfer.Prog.models_empty q92.stage) q99 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q8.L _ (fun i => (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L) q122 q116 :);
          have q124 := (@Transfer.Prog.models_push q92.stage ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) q38 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q29
          (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q25 Transfer.Prog.empty q26) q32) q94 (fun i => ⟨⟨PUnit.unit, (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).toStationField⟩, (q2 (q4.run (q21.run (q41.run
          (q74.run (q86.run (q92.run i))))))).L⟩) (fun (i : ShelfModel.Sample) => @HSMul.hSMul ((q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (Matrix (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L
          (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (Matrix (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run
          (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) _ (Nat.cast (∏ p ∈ (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).primes, p.val ^ ⌈q6
          (q21.run (q41.run (q74.run (q86.run (q92.run i))))) * Nat.cast (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).dial.n⌉₊)) (@OfNat.ofNat (Matrix (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L
          (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 (q4.run (q21.run (q41.run (q74.run (q86.run
          (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (@Matrix.one ((q2 (q4.run (q21.run (q41.run (q74.run (q86.run
          (q92.run i))))))).L) ((q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (fun a b => Classical.propDecidable (a = b)) _ _))) :) q123 q121 :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _
          (Params.vert._proof_1 q8 q94) _ q124 :); have q128 := (@Transfer.Prog.models_push q92.stage ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
          ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q126 (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (HFinite q32) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
          (fun ρ => StationField) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q29 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q29 Transfer.Prog.empty q30) q32) q26) q127) q95 (fun i => ⟨⟨⟨⟨PUnit.unit, Gal((q2 (q4.run
          (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K/ℚ)⟩, (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L⟩, (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).toStationField⟩, q93 i⟩) (fun
          (i : ShelfModel.Sample) => fun (x121 : Gal((q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K/ℚ)) => @HSMul.hSMul ((q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (Matrix (q2 (q4.run (q21.run
          (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (Matrix (q2 (q4.run (q21.run (q41.run (q74.run
          (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) _ (Nat.cast (∏ p ∈ (q2 (q4.run (q21.run (q41.run (q74.run
          (q86.run (q92.run i))))))).primes, p.val ^ ⌈q6 (q21.run (q41.run (q74.run (q86.run (q92.run i))))) * Nat.cast (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).dial.n⌉₊)) (@OfNat.ofNat (Matrix (q2 (q4.run (q21.run
          (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 (q4.run
          (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (@Matrix.one ((q2 (q4.run (q21.run
          (q41.run (q74.run (q86.run (q92.run i))))))).L) ((q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (fun a b => Classical.propDecidable (a = b)) _ _))) :) q105 q125 :); have q129 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q126 _ B _ (fun i => q42 (q74.run (q86.run (q92.run i)))) q128 (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q42 q43 q74) q86) q92) :);
          have q130 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))) (@Transfer.Prog.models_empty q92.stage) (@Rep.reidx _ _ _ z.p _
          (@Rep.reidx _ _ _ z.p _ q80 q86) q92) :); have q131 := (@Transfer.Prog.models_push q92.stage ((_ : PUnit.{1}) × Production) (fun ρ => Gal(ρ.2.K/ℚ) → Matrix ρ.2.L ρ.2.L ρ.2.K) (Col z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Production) (fixed Production) Transfer.Prog.empty z.p) (Params.booked q8 B) (fun i => ⟨PUnit.unit, q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))⟩) (fun (i : ShelfModel.Sample) => @HMul.hMul (Gal((q2 (q4.run
          (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K/ℚ) → Matrix (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run
          (q41.run (q74.run (q86.run (q92.run i))))))).K) (Gal((q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K/ℚ) → Matrix (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run
          (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (Gal((q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K/ℚ) → Matrix (q2 (q4.run (q21.run (q41.run (q74.run
          (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) _ (fun (x124 : Gal((q2 (q4.run (q21.run (q41.run (q74.run
          (q86.run (q92.run i))))))).K/ℚ)) => @HSMul.hSMul ((q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (Matrix (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run
          (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (Matrix (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run
          (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) _ (Nat.cast (∏ p ∈ (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).primes, p.val ^ ⌈q6 (q21.run (q41.run (q74.run (q86.run
          (q92.run i))))) * Nat.cast (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).dial.n⌉₊)) (@OfNat.ofNat (Matrix (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run
          (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run
          (q41.run (q74.run (q86.run (q92.run i))))))).L (q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).K) (@Matrix.one ((q2 (q4.run (q21.run (q41.run (q74.run (q86.run (q92.run i))))))).L) ((q2 (q4.run (q21.run (q41.run
          (q74.run (q86.run (q92.run i))))))).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) (q42 (q74.run (q86.run (q92.run i)))) :) q130 (Transfer.Prog.rep_read _ _ _ _ _ q96 _ q129) :); have q132 := (Transfer.Prog.models_push _
          (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q76 (q86.run (q92.run i))) q131 (Rep.reidx (Rep.reidx q77 q86) q92) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q78 (q86.run (q92.run i))) q132
          (Rep.reidx (Rep.reidx q79 q86) q92) :); have q134 := (Transfer.Prog.tr_readProp _ ((fun ρ => ∀ (σ : Gal(ρ.1.1.1.2.K/ℚ)), Rect.Blurred (ρ.1.1.2 σ)
          (ρ.1.2.val ^ ρ.2) : ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Gal(ρ.2.K/ℚ) → Matrix ρ.2.L ρ.2.L ρ.2.K)) × Nat.Primes) × ℕ → Prop)) :) _ _ q133 :); have q137 := (fun (q135 : ShelfModel.Sample) => q0 _ _ _ (q75 (q86.run
          (q92.run q135))) (q87 (q92.run q135)) (q93 q135) :); (Transfer.doneBase q92.stage _ (Transfer.finish _ _ q134 q137) :) :); (Transfer.dischargeProof _ _ _ (id (Params.booked._proof_1 q8)) _ (Transfer.tr_fact
          (IsHFinite q32) _ q91) q139 :) :); (Transfer.dischargeProof _ _ _ dv _ q85 q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74.stage Type ℕ) q142 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q74.stage Type Nat.Primes) q144 :) :); (Transfer.dischargeProof _ _ _ ok _ q73 q146 :) :); (Transfer.discharge _ _ (Params.branch q8) _ _ q40 q147 :) :); (Transfer.dischargeProof _ _ _ rfl _
          (Transfer.tr_eq _ _ q20 q20 _ _ q19 q19) q149 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q151 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q153 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q155 :)
        exact Transfer.doneClose _ _ q157); rename_i qc0; clear p m hp mb dv B ok qc0; intro P capture B ok p m dv capture d)
    classical
    intro σ
    convert Rect.blurred_multiple (ok σ) dv using 1
    change ((d : P.K) • (1 : Matrix P.L P.L P.K)) * B σ = _
    rw [smul_mul_assoc,one_mul]

set_option maxHeartbeats 4000000 in
lemma cart_coupon (hc : z.high.Client c) (ha : z.high.Filled c a)
    {p : HPrime} (hp : z.high.Has p) {r : ℝˢ} (cp : z.coupon c.s p r) :
    (z.cart c a).Saves p r := by
  obtain ⟨m,g,mb,l⟩ := cp
  have f := l.trans (mul_le_mul_of_nonneg_left (hc.wide rfl).2.2 z.np.le)
  have b i := blur hp mb (ha i)
  (suffices q0 : ∀ (P : Production) {c : QuoteData} {p : Nat.Primes} (m : ℕ) {r : ℝ}, Scenery.sale P.toScenery c.s p m r → Nat.cast m * Real.log
     (Nat.cast p.val) ≤ Nat.cast P.dial.n * c.y → ∀ (capture : ℕ) {a : Fin capture → Gal(P.K/ℚ) → Matrix P.L P.L P.K}, (∀ (i : Fin capture) (σ : Gal(P.K/ℚ)), Rect.Blurred (a i σ)
     (p.val ^ m)) → ∀ (capture_1 : P.pad = capture), Flyer.cash { x := fun x => c.x, y := c.y, s := c.s, A := fun j => a (Fin.cast (cart._proof_5 ⟨⟨⟨⟨⟨PUnit.unit, P⟩, c⟩, capture⟩, a⟩, capture_1⟩) j) } p r from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q16 := fixed ℝ
      have q27 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast m) (HPrime.log p)
      have q31 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
      have q39 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (n z)) (Quote.y c)
      let q40 := sceneOf z.p
      let q57 := EjN 14
      let q58 := GermKit.U.standard Type
      let q64 := fixed StationField
      let q65 := high z
      let q66 := q65.k
      let q77 := Params.branch q65
      have q131 := ticketNo._proof_2 z
      have q165 := fun (q1 : ShelfModel.Stage) => have q163 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) =>
        have q161 : (∀ (q5 : Reidx q1), (∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) → Transfer.Need q5.stage (Transfer.charge (Transfer.charge (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first
          (std ℕ) q57) (std ℝ) r) (std ℕ) m) (std Nat.Primes) p) (std QuoteData) c) (Advert.Saves (cart z c a) p r)) := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) => let q7 := (q5.stage :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q7) (Rep.reidx q3 q5) :); have q159 := (fun (q8 : ShelfModel.Sample → QuoteData) (q9 : Rep q7 c q8) =>
        have q18 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) (fixed QuoteData) _ c _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Quote.s._proof_1 c) _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (Quote.s c) _ (fun i => (q8 i).s) q17 q19 :); have q157 := (fun (q10 : ShelfModel.Sample → Nat.Primes) (q11 : Rep q7 p q10) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q10 q20 q11 :); have q155 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q7 m q12) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ m _ q12 q21 q13 :); have q153 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q7 r q14) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ r _ q14 q22 q15 :); have q24 := (Transfer.Prog.tr_readProp _
        (fun ρ => Scenery.sale ρ.1.1.1.1.2.toScenery ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q23 :); have q152 := (fun (q25 : Reidx q7) (q26 : ∀ (i : ShelfModel.Sample), Scenery.sale (q2 (q5.run (q25.run i))).toScenery (q8 (q25.run i)).s (q10
        (q25.run i)) (q12 (q25.run i)) (q14 (q25.run i))) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q12 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q13 q25) :);
        have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (hnatCast m) _ (fun i => Nat.cast (q12 (q25.run i)))
        (@Transfer.Prog.models_empty q25.stage) q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q10 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q11 q25) :);
        have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q10 (q25.run i)).val)
        (@Transfer.Prog.models_empty q25.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (HPrime.num p) _ (fun i => Nat.cast (q10 (q25.run i)).val) (@Transfer.Prog.models_empty q25.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q34) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (HPrime.log p) _ (fun i => Real.log
        (Nat.cast (q10 (q25.run i)).val)) q30 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (hnatCast m * HPrime.log p) _ (fun i => Nat.cast (q12 (q25.run i)) * Real.log (Nat.cast (q10 (q25.run i)).val))
        (@Transfer.Prog.models_empty q25.stage) (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q25.run i)))
        (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q5) q25) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
        (fixed Scenery) _ q40 _ (fun i => (q2 (q5.run (q25.run i))).toScenery) (@Transfer.Prog.models_empty q25.stage) q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q40) _ q43 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n z) _ (fun i => (q2 (q5.run (q25.run i))).dial.n) (@Transfer.Prog.models_empty q25.stage) q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (n z)) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (hnatCast (n z)) _ (fun i => Nat.cast (q2 (q5.run (q25.run i))).dial.n)
        (@Transfer.Prog.models_empty q25.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) (fixed QuoteData) _ c _ (fun i => q8 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q9 q25) :);
        have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Quote.y._proof_1 c) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Quote.y c) _ (fun i => (q8 (q25.run i)).y) q47 q49 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (hnatCast (n z) * Quote.y c) _ (fun i => Nat.cast (q2 (q5.run (q25.run i))).dial.n * (q8 (q25.run i)).y) q38 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q50) :);
        have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q51 :); have q151 := (fun (q53 : Reidx q25.stage) (q54 : ∀ (i : ShelfModel.Sample), Nat.cast (q12 (q25.run (q53.run i))) * Real.log (Nat.cast (q10 (q25.run
        (q53.run i))).val) ≤ Nat.cast (q2 (q5.run (q25.run (q53.run i)))).dial.n * (q8 (q25.run (q53.run i))).y) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q40 _ (fun i => (q2 (q5.run (q25.run
        (q53.run i)))).toScenery) (@Transfer.Prog.models_empty q53.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q53.stage)
        (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx q3 q5) q25) q53))) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q40) _ q62 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => StationField) q64 _ q66 _
        (fun i => (q2 (q5.run (q25.run (q53.run i)))).toStationField) (@Transfer.Prog.models_empty q53.stage) q63 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q67 :); have q69 := (Transfer.Prog.models_push _
        (fun ρ => Type) q58 _ (NF.Gal q66) _ (fun i => Gal((q2 (q5.run (q25.run (q53.run i)))).K/ℚ)) (@Transfer.Prog.models_empty q53.stage) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q65.L _ (fun i => (q2
        (q5.run (q25.run (q53.run i)))).L) (@Transfer.Prog.models_empty q53.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q62) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q62 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q65.L _ (fun i => (q2 (q5.run (q25.run (q53.run i)))).L) q70 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => StationField) q64 _ q66 _ (fun i => (q2 (q5.run
        (q25.run (q53.run i)))).toStationField) q72 q63 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ (Params.mat q65) _
        (fun i => Matrix (q2 (q5.run (q25.run (q53.run i)))).L (q2 (q5.run (q25.run (q53.run i)))).L (q2 (q5.run (q25.run (q53.run i)))).K) q69 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q75 :);
        have q149 := (fun (q55 : ShelfModel.Sample → ℕ) (q56 : Rep q53.stage q57 q55) => have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q57 _ q55 (@Transfer.Prog.models_empty q53.stage) q56 :);
        have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ Quota _ (fun i => Fin (q55 i)) (@Transfer.Prog.models_empty q53.stage) q60 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q77 _ (fun i => Gal((q2 (q5.run (q25.run (q53.run i)))).K/ℚ) → Matrix (q2 (q5.run (q25.run (q53.run i)))).L (q2 (q5.run (q25.run (q53.run i)))).L (q2 (q5.run (q25.run
        (q53.run i)))).K) q61 q76 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q78 :); have q147 := (fun (q80 : Reidx q53.stage) (q81 : (i : ShelfModel.Sample) → Fin (q55 (q80.run i)) → Gal((q2 (q5.run (q25.run
        (q53.run (q80.run i))))).K/ℚ) → Matrix (q2 (q5.run (q25.run (q53.run (q80.run i))))).L (q2 (q5.run (q25.run (q53.run (q80.run i))))).L (q2 (q5.run (q25.run (q53.run (q80.run i))))).K) (q82 : Rep q80.stage a q81) =>
        have q110 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q25) q53) q80 :); have q112 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q25) q53) q80 :); have q115 := (fun (q83 : Obj.El Quota) (q84 : Reidx q80.stage)
        (q85 : (i : ShelfModel.Sample) → Fin (q55 (q80.run (q84.run i)))) (q86 : Rep q84.stage q83 q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q25.run (q53.run (q80.run
        (q84.run i)))))) (@Transfer.Prog.models_empty q84.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx q3 q5) q25) q53) q80) q84) :); have q88 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q57 _ (fun i => q55 (q80.run (q84.run i))) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx (Rep.reidx q56 q80) q84) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q88 :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ Quota _ (fun i => Fin (q55 (q80.run (q84.run i)))) (@Transfer.Prog.models_empty q84.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ z.p _ (fun i => q2 (q5.run (q25.run (q53.run (q80.run (q84.run i)))))) (@Transfer.Prog.models_empty q84.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx
        (Rep.reidx q3 q5) q25) q53) q80) q84) :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q40 _ (fun i => (q2 (q5.run
        (q25.run (q53.run (q80.run (q84.run i)))))).toScenery) (@Transfer.Prog.models_empty q84.stage) q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q40) _ q93 :); have q95 := (Transfer.Prog.models_push _
        (fun ρ => StationField) q64 _ q66 _ (fun i => (q2 (q5.run (q25.run (q53.run (q80.run (q84.run i)))))).toStationField) (@Transfer.Prog.models_empty q84.stage) q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Gal(ρ.2.K/ℚ)) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ (NF.Gal q66) _ (fun i => Gal((q2 (q5.run (q25.run (q53.run (q80.run (q84.run i)))))).K/ℚ)) (@Transfer.Prog.models_empty q84.stage) q96 :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q65.L _ (fun i => (q2 (q5.run (q25.run (q53.run (q80.run (q84.run i)))))).L) (@Transfer.Prog.models_empty q84.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q93) :);
        have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q93 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q65.L _ (fun i => (q2 (q5.run (q25.run (q53.run (q80.run (q84.run i)))))).L) q98 q99 :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => StationField) q64 _ q66 _ (fun i => (q2 (q5.run (q25.run (q53.run (q80.run (q84.run i)))))).toStationField) q100 q94 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ (Params.mat q65) _ (fun i => Matrix (q2 (q5.run (q25.run (q53.run (q80.run (q84.run i)))))).L (q2 (q5.run (q25.run (q53.run
        (q80.run (q84.run i)))))).L (q2 (q5.run (q25.run (q53.run (q80.run (q84.run i)))))).K) q97 q102 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q58 _ q77 _ (fun i => Gal((q2 (q5.run (q25.run (q53.run (q80.run (q84.run i)))))).K/ℚ) → Matrix (q2 (q5.run (q25.run (q53.run (q80.run (q84.run i)))))).L (q2 (q5.run (q25.run (q53.run (q80.run (q84.run i)))))).L (q2 (q5.run
        (q25.run (q53.run (q80.run (q84.run i)))))).K) q90 q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Quota q77) _ a _ (fun i => q81 (q84.run i)) q105 (@Rep.reidx _ _ _ a q81 q82 q84) :);
        have q107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Quota _ q83 _ q85 q106 q86 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Quota q77 a q83) _ q107 :);
        have q109 := (@Transfer.Prog.models_push q84.stage ((_ : PUnit.{1}) × Production) (fun ρ => Gal(ρ.2.K/ℚ) → Matrix ρ.2.L ρ.2.L ρ.2.K) (Col z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p)
        (ieval a q83) (fun i => ⟨PUnit.unit, q2 (q5.run (q25.run (q53.run (q80.run (q84.run i)))))⟩) (fun i => q81 (q84.run i) (q85 i)) q87 q108 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q10
        (q25.run (q53.run (q80.run (q84.run i))))) q109 (Rep.reidx q110 q84) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q12 (q25.run (q53.run (q80.run (q84.run i))))) q111 (Rep.reidx q112 q84) :);
        (Transfer.Prog.tr_readProp _ ((fun ρ => ∀ (σ : Gal(ρ.1.1.1.2.K/ℚ)), Rect.Blurred (ρ.1.1.2 σ)
        (ρ.1.2.val ^ ρ.2) : ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Gal(ρ.2.K/ℚ) → Matrix ρ.2.L ρ.2.L ρ.2.K)) × Nat.Primes) × ℕ → Prop)) :) _ _ q113 :) :); have q116 := (Transfer.tr_all Quota _ (fun i => Transfer.Prog.readProp
        ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Gal(ρ.2.K/ℚ) → Matrix ρ.2.L ρ.2.L ρ.2.K)) × Nat.Primes) × ℕ) (fun ρ => ∀ (σ : Gal(ρ.1.1.1.2.K/ℚ)), Rect.Blurred (ρ.1.1.2 σ) (ρ.1.2.val ^ ρ.2)) (Transfer.Prog.push
        ((_ : (ρ : (_ : PUnit.{1}) × Production) × (Gal(ρ.2.K/ℚ) → Matrix ρ.2.L ρ.2.L ρ.2.K)) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × (Gal(ρ.2.K/ℚ) → Matrix ρ.2.L ρ.2.L ρ.2.K))
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Gal(ρ.2.K/ℚ) → Matrix ρ.2.L ρ.2.L ρ.2.K) (Col z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p)
        (ieval a i)) p) m) :) (fun i i_1 => ∀ (σ : Gal((q2 (q5.run (q25.run (q53.run (q80.run i))))).K/ℚ)), Rect.Blurred (q81 i i_1 σ) ((q10 (q25.run (q53.run (q80.run i)))).val ^ q12 (q25.run (q53.run (q80.run i)))) :)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q57 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ q57 q55 q56 q80))) q115 :); have q136 := (Rep.reidx (Rep.reidx
        (Rep.reidx q15 q25) q53) q80 :); have q146 := (fun (q117 : Reidx q80.stage) (q118 : (∀ (i : ShelfModel.Sample) (i_1 : Fin (q55 (q80.run (q117.run i)))) (σ : Gal((q2 (q5.run (q25.run (q53.run (q80.run
        (q117.run i)))))).K/ℚ)), Rect.Blurred (q81 (q117.run i) i_1 σ) ((q10 (q25.run (q53.run (q80.run (q117.run i))))).val ^ q12 (q25.run (q53.run (q80.run (q117.run i))))) :)) => have q119 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ z.p _ (fun i => q2 (q5.run (q25.run (q53.run (q80.run (q117.run i)))))) (@Transfer.Prog.models_empty q117.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx
        (Rep.reidx q3 q5) q25) q53) q80) q117) :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (ticketNo._proof_2 z) _ q119 :); have q121 := (Transfer.tr_eq _ _ _ _ _ _ q120 (Rep.reidx (Rep.reidx q56 q80) q117) :);
        have q126 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q25) q53) q80) q117 :); have q144 := (fun (q122 : Reidx q117.stage) (q123 : ∀ (i : ShelfModel.Sample), (q2 (q5.run (q25.run (q53.run (q80.run (q117.run
        (q122.run i))))))).pad = q55 (q80.run (q117.run (q122.run i)))) => have q124 := (Rep.reidx (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx q3 q5) q25) q53) q80) q117) q122 :);
        have q125 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q25.run (q53.run (q80.run (q117.run (q122.run i))))))) (@Transfer.Prog.models_empty q122.stage) q124 :);
        have q127 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) (fixed QuoteData) _ c _ (fun i => q8 (q25.run (q53.run (q80.run (q117.run (q122.run i)))))) q125 (Rep.reidx q126 q122) :); have q128 := (Rep.reidx (Rep.reidx
        (Rep.reidx q56 q80) q117) q122 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q57 _ (fun i => q55 (q80.run (q117.run (q122.run i)))) q127 q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K) (Params.Cart q65) _ a _ (fun i => q81 (q117.run (q122.run i))) q129 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q81 q82 q117) q122) :);
        have q132 := (@Transfer.Prog.models_assumeProof q122.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) × (Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K)) (fun ρ => ρ.1.1.1.2.pad = ρ.1.2)
        (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => ρ.2.pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (fixed ℕ) q131 = q57) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) (fun ρ => Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K) (Params.Cart q65) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × QuoteData) (fun ρ =>
        ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => QuoteData) (fixed QuoteData) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) c) q57) a)
        (OAI.NumberTheory.EllipticRank.Casting.Playhouse.ticketNo._proof_3 z) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q25.run (q53.run (q80.run (q117.run (q122.run i))))))⟩, q8 (q25.run (q53.run (q80.run (q117.run (q122.run i)))))⟩, q55
        (q80.run (q117.run (q122.run i)))⟩, q81 (q117.run (q122.run i))⟩) q123 q130 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (cart._proof_2 z c a) _ q132 :); have q134 := (@Transfer.Prog.models_push q122.stage
        ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (cart z c a) (fun i => ⟨PUnit.unit, q2 (q5.run (q25.run (q53.run (q80.run
        (q117.run (q122.run i))))))⟩) (fun i => { x := fun x => (q8 (q25.run (q53.run (q80.run (q117.run (q122.run i)))))).x, y := (q8 (q25.run (q53.run (q80.run (q117.run (q122.run i)))))).y, s := (q8 (q25.run (q53.run (q80.run (q117.run
                                                    (q122.run i)))))).s, A := fun j => q81 (q117.run (q122.run i)) (Fin.cast (cart._proof_5 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q25.run (q53.run (q80.run (q117.run (q122.run i))))))⟩, q8 (q25.run
        (q53.run (q80.run (q117.run (q122.run i)))))⟩, q55 (q80.run (q117.run (q122.run i)))⟩, q81 (q117.run (q122.run i))⟩, q123 i⟩) j) }) q125 q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
        (fun i => q10 (q25.run (q53.run (q80.run (q117.run (q122.run i)))))) q134 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ q110 q117) q122) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ r _ (fun i => q14 (q25.run
        (q53.run (q80.run (q117.run (q122.run i)))))) q135 (Rep.reidx (Rep.reidx q136 q117) q122) :); have q138 := (Transfer.Prog.tr_readProp _ (fun ρ => Flyer.cash ρ.1.1.2 ρ.1.2 ρ.2) _ _ q137 :); have q142 := (fun
        (q139 : ShelfModel.Sample) => have q140 := (q26 (q53.run (q80.run (q117.run (q122.run q139)))) :); (q0 _ _ q140 (q54 (q80.run (q117.run (q122.run q139)))) _ (q118 (q122.run q139)) (q123 q139) :) :); have q143 := (Transfer.finish
        (Advert.Saves (cart z c a) p r) _ q138 q142 :); (Transfer.doneBase q122.stage _ q143 :) :); (Transfer.dischargeProof _ _ _ (id (OAI.NumberTheory.EllipticRank.Casting.Playhouse.ticketNo._proof_3 z)) _ q121 q144 :) :);
        (Transfer.dischargeProof _ _ _ b _ q116 q146 :) :); (Transfer.discharge _ _ (Params.Cart q65) _ _ q79 q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53.stage Type ℕ) q149 :) :);
        (Transfer.dischargeProof _ _ _ f _ q52 q151 :) :); (Transfer.dischargeProof _ _ _ g _ q24 q152 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q153 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q7 Type ℕ) q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Nat.Primes) q157 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type QuoteData) q159 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q163 :)
      exact Transfer.doneClose _ _ q165); clear c a cart_coupon hc ha p hp r m g mb l f b; intro P c p m r g f capture a b capture)
  exact ⟨m,g,f,fun _ => b _⟩

lemma cart_cash : (z.cart c a).cash = z.high.cashBound c := by
  rw [Advert.cash,cart_y,cart_s,z.coeff_eq]
  rfl

theorem cart_stock [z.OffBook] [PrismAPI] (sale : z.NilSale)
    (hc : z.high.Client c) (ha : z.high.Filled c a) :
    (z.cart c a).Stock (z.cart c a).earn (z.high.cashBound c) := by
  rw [← cart_cash (a := a)]
  have y := (hc.wide rfl).2.2
  have fit := z.cart_fit hc ha
  rcases cart_kind hc ha with clear | ⟨d,ok⟩
  · refine Advert.direct fit clear ?_
    rw [cart_y]; exact z.high.gaps_floorWide.1.le.trans y
  · obtain ⟨save,cp,due⟩ := sale _ hc.live d
    refine Advert.clearance fit ?_ ?_ ok
      (d := hsumOn z.primes (fun p => save p)) ?_ ?_
    · rw [cart_s,cart_y]; exact hc.live.lt.le.trans y
    · rw [cart_s]; exact d
    · have b p hp := cart_coupon hc ha hp (cp p hp)
      (suffices q0 : ∀ (P : Production) {c : QuoteData} (capture : ℕ) {a : Fin capture → Gal(P.K/ℚ) → Matrix P.L P.L P.K} (capture_1 : P.pad = capture)
         (save : Nat.Primes → ℝ), (∀ p ∈ P.primes, Flyer.cash { x := fun (x : Scenery.Pad P.toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad P.toScenery) => a (Fin.cast (cart._proof_5
         ⟨⟨⟨⟨⟨PUnit.unit, P⟩, c⟩, capture⟩, a⟩, capture_1⟩) j) } p
         (save p)) → ∃ (save_1 : Nat.Primes → ℝ), (∀ p ∈ P.primes, Flyer.cash { x := fun (x : Scenery.Pad P.toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad P.toScenery) => a (Fin.cast (cart._proof_5
         ⟨⟨⟨⟨⟨PUnit.unit, P⟩, c⟩, capture⟩, a⟩, capture_1⟩) j) } p (save_1 p)) ∧ ((FMeasure.count P.primes).eval fun (p : Nat.Primes) => save p) = ∑ p ∈ P.primes, save_1 p from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed Production
          let q11 := EjN 14
          let q15 := sceneOf z.p
          let q20 := (high z).k
          let q36 := Params.Cart (high z)
          let q47 := Arr hPrimes (fixed ℝ)
          have q67 := ticketNo._proof_2 z
          let q68 := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => ρ.2.pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (fixed ℕ) q67
          let q69 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) (fun ρ => Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K) q36 (Transfer.Prog.push
            ((_ : (_ : PUnit.{1}) × Production) × QuoteData) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => QuoteData) (fixed QuoteData) (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Production) q4 Transfer.Prog.empty z.p) c) q11) a
          let q72 := cart z c a
          let q97 := HMeasure.count (primes z)
          let q98 := opackOn (HFinset.pred (HMeasure.supp q97)) fun p => ieval save p
          have q135 := fun (q1 : ShelfModel.Stage) => have q133 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q131 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
            have q16 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
            (sceneOf._proof_1 z.p) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q15 _ (fun i => (q2 (q5.run i)).toScenery) (@Transfer.Prog.models_empty q5.stage) q17 :);
            have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q15) _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q20 _ (fun i => (q2 (q5.run i)).toStationField)
            (@Transfer.Prog.models_empty q5.stage) q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal q20) _
            (fun i => Gal((q2 (q5.run i)).K/ℚ)) (@Transfer.Prog.models_empty q5.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q2 (q5.run i)).L)
            (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q18) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q18 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q2 (q5.run i)).L) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q20 _ (fun i => (q2
            (q5.run i)).toStationField) q26 q19 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat
            (high z)) _ (fun i => Matrix (q2 (q5.run i)).L (q2 (q5.run i)).L (q2 (q5.run i)).K) q23 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q129 := (fun (q7 : ShelfModel.Sample → QuoteData)
            (q8 : Rep q5.stage c q7) => have q127 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q5.stage q11 q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ q9 (@Transfer.Prog.models_empty q5.stage) q10 :);
            have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Quota _ (fun i => Fin (q9 i))
            (@Transfer.Prog.models_empty q5.stage) q13 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.branch (high z)) _ (fun i => Gal((q2 (q5.run i)).K/ℚ) → Matrix (q2 (q5.run i)).L (q2
            (q5.run i)).L (q2 (q5.run i)).K) q14 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q126 := (fun (q33 : Reidx q5.stage) (q34 : (i : ShelfModel.Sample) → Fin (q9 (q33.run i)) → Gal((q2
            (q5.run (q33.run i))).K/ℚ) → Matrix (q2 (q5.run (q33.run i))).L (q2 (q5.run (q33.run i))).L (q2 (q5.run (q33.run i))).K) (q35 : Rep q33.stage a q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _
            (fun i => q2 (q5.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q3 q5) q33) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (ticketNo._proof_2 z) _ q37 :);
            have q39 := (Transfer.tr_eq _ _ _ _ _ _ q38 (Rep.reidx q10 q33) :); have q124 := (fun (q40 : Reidx q33.stage) (q41 : ∀ (i : ShelfModel.Sample), (q2 (q5.run (q33.run (q40.run i)))).pad = q9 (q33.run (q40.run i))) =>
            have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q40.stage) (@Transfer.tr_std q40.stage Type Nat.Primes) :);
            have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q42 (@Transfer.tr_std q40.stage Type ℝ) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 → ρ.2) _ _ q43 :); have q123 := (fun (q45 : ShelfModel.Sample → Nat.Primes → ℝ) (q46 : Rep q40.stage save q45) => have q82 := (fun (q48 : HPrime) (q49 : Reidx q40.stage) (q50 : ShelfModel.Sample → Nat.Primes)
            (q51 : Rep q49.stage q48 q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q49.stage)
            (@Transfer.tr_std q49.stage Type Nat.Primes) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q49.stage)
            (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx q3 q5) q33) q40) q49)) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q15 _ (fun i => (q2 (q5.run (q33.run (q40.run
            (q49.run i))))).toScenery) (@Transfer.Prog.models_empty q49.stage) q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q15) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
            (HFinset hPrimes) _ ((high z).primes) _ (fun i => (q2 (q5.run (q33.run (q40.run (q49.run i))))).primes) q52 q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ q48 _ q50 q56 q51 :);
            have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q57 :); have q60 := (fun (q59 : ShelfModel.Sample) => q41 (q49.run q59) :); have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q33) q40) q49 :);
            have q62 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q33.run (q40.run (q49.run i))))) (@Transfer.Prog.models_empty q49.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
            QuoteData) (fixed QuoteData) _ c _ (fun i => q7 (q33.run (q40.run (q49.run i)))) q62 (Rep.reidx (Rep.reidx (Rep.reidx q8 q33) q40) q49) :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q33) q40) q49 :);
            have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => q9 (q33.run (q40.run (q49.run i)))) q63 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
            Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K) q36 _ a _ (fun i => q34 (q40.run (q49.run i))) q65 (@Rep.reidx _ q36 _ a _ (@Rep.reidx _ q36 _ a q34 q35 q40) q49) :);
            have q70 := (@Transfer.Prog.models_assumeProof q49.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) × (Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K)) (fun ρ => ρ.1.1.1.2.pad = ρ.1.2)
            (q68 = q11) q69 (OAI.NumberTheory.EllipticRank.Casting.Playhouse.ticketNo._proof_3 z) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q33.run (q40.run (q49.run i))))⟩, q7 (q33.run (q40.run (q49.run i)))⟩, q9 (q33.run (q40.run
            (q49.run i)))⟩, q34 (q40.run (q49.run i))⟩) q60 q66 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (cart._proof_2 z c a) _ q70 :); have q73 := (@Transfer.Prog.models_push q49.stage ((_ : PUnit.{1}) × Production) (fun ρ =>
            Flyer ρ.2.toScenery) (Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q72 (fun i => ⟨PUnit.unit, q2 (q5.run (q33.run (q40.run (q49.run i))))⟩) (fun i =>
            { x := fun x => (q7 (q33.run (q40.run (q49.run i)))).x, y := (q7 (q33.run (q40.run (q49.run i)))).y, s := (q7 (q33.run (q40.run (q49.run i)))).s, A := fun j => q34 (q40.run (q49.run i)) (Fin.cast (cart._proof_5
            ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q33.run (q40.run (q49.run i))))⟩, q7 (q33.run (q40.run (q49.run i)))⟩, q9 (q33.run (q40.run (q49.run i)))⟩, q34 (q40.run (q49.run i))⟩, q41 (q49.run i)⟩) j) }) q62 q71 :);
            have q74 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ q48 _ q50 q73 q51 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q52
            (@Transfer.tr_std q49.stage Type ℝ) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q47 _ save _ (fun i => q45 (q49.run i)) q75 (Rep.reidx q46 q49) :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2) hPrimes _ q48 _ q50 q76 q51 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 hPrimes (fixed ℝ) save q48) _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval save q48) _
            (fun i => q45 (q49.run i) (q50 i)) q74 q78 :); have q80 := (Transfer.Prog.tr_readProp _ (fun ρ => Flyer.cash ρ.1.1.2 ρ.1.2 ρ.2) _ _ q79 :); (Transfer.tr_arrow _ (Advert.Saves q72 q48 (ieval save q48)) _ _ q58 q80 :) :);
            have q83 := (Transfer.tr_all _ _ (fun p => Settings.Has (high z).toSettings p → Advert.Saves q72 p (ieval save p)) (fun i p => p ∈ (q2 (q5.run (q33.run
            (q40.run i)))).primes → Flyer.cash { x := fun x => (q7 (q33.run (q40.run i))).x, y := (q7 (q33.run (q40.run i))).y, s := (q7 (q33.run (q40.run i))).s, A := fun j => q34 (q40.run i) (Fin.cast (cart._proof_5 ⟨⟨⟨⟨⟨PUnit.unit, q2
            (q5.run (q33.run (q40.run i)))⟩, q7 (q33.run (q40.run i))⟩, q9 (q33.run (q40.run i))⟩, q34 (q40.run i)⟩, q41 i⟩) j) } p (q45 i p)) (@Transfer.tr_std q40.stage Type Nat.Primes) q82 :); have q122 := (fun (q84 : Reidx q40.stage)
            (q85 : ∀ (i : ShelfModel.Sample), ∀ p ∈ (q2 (q5.run (q33.run (q40.run
            (q84.run i))))).primes, Flyer.cash { x := fun x => (q7 (q33.run (q40.run (q84.run i)))).x, y := (q7 (q33.run (q40.run (q84.run i)))).y, s := (q7 (q33.run (q40.run (q84.run i)))).s, A := fun j => q34 (q40.run (q84.run i))
                                                   (Fin.cast (cart._proof_5 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q33.run (q40.run (q84.run i))))⟩, q7 (q33.run (q40.run (q84.run i)))⟩, q9 (q33.run (q40.run (q84.run i)))⟩, q34 (q40.run
            (q84.run i))⟩, q41 (q84.run i)⟩) j) } p (q45 (q84.run i) p)) => have q87 := (fun (q86 : ShelfModel.Sample) => q41 (q84.run q86) :); have q88 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q33) q40) q84 :); have q89 := (Rep.reidx
            (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q33) q40) q84 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q33.run (q40.run (q84.run i)))))
            (@Transfer.Prog.models_empty q84.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) (fixed QuoteData) _ c _ (fun i => q7 (q33.run (q40.run (q84.run i)))) q90 (Rep.reidx (Rep.reidx
            (Rep.reidx q8 q33) q40) q84) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => q9 (q33.run (q40.run (q84.run i)))) q91 q88 :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
            Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K) q36 _ a _ (fun i => q34 (q40.run (q84.run i))) q92 (@Rep.reidx _ q36 _ a _ (@Rep.reidx _ q36 _ a q34 q35 q40) q84) :);
            have q94 := (@Transfer.Prog.models_assumeProof q84.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) × (Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K)) (fun ρ => ρ.1.1.1.2.pad = ρ.1.2)
            (q68 = q11) q69 (OAI.NumberTheory.EllipticRank.Casting.Playhouse.ticketNo._proof_3 z) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q33.run (q40.run (q84.run i))))⟩, q7 (q33.run (q40.run (q84.run i)))⟩, q9 (q33.run (q40.run
            (q84.run i)))⟩, q34 (q40.run (q84.run i))⟩) q87 q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (cart._proof_2 z c a) _ q94 :); have q96 := (@Transfer.Prog.models_push q84.stage ((_ : PUnit.{1}) × Production) (fun ρ =>
            Flyer ρ.2.toScenery) (Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q72 (fun i => ⟨PUnit.unit, q2 (q5.run (q33.run (q40.run (q84.run i))))⟩) (fun i =>
            { x := fun x => (q7 (q33.run (q40.run (q84.run i)))).x, y := (q7 (q33.run (q40.run (q84.run i)))).y, s := (q7 (q33.run (q40.run (q84.run i)))).s, A := fun j => q34 (q40.run (q84.run i)) (Fin.cast (cart._proof_5
            ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q33.run (q40.run (q84.run i))))⟩, q7 (q33.run (q40.run (q84.run i)))⟩, q9 (q33.run (q40.run (q84.run i)))⟩, q34 (q40.run (q84.run i))⟩, q41 (q84.run i)⟩) j) }) q90 q95 :);
            have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q84.stage) (@Transfer.tr_std q84.stage Type Nat.Primes) :);
            have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q15) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q15 _ _ (@Transfer.Prog.models_empty q84.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
            (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q84.stage) q89))) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ (primes z) _
            (fun i => (q2 (q5.run (q33.run (q40.run (q84.run i))))).primes) q99 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 hPrimes (primes z)) _ q101 :);
            have q103 := (@Transfer.Prog.models_push q84.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) q97
            (fun i => ⟨PUnit.unit, Nat.Primes⟩) (fun i => FMeasure.count (q2 (q5.run (q33.run (q40.run (q84.run i))))).primes) q99 q102 :); have q113 := (fun (q104 : Obj.El hPrimes) (q105 : Reidx q84.stage)
            (q106 : ShelfModel.Sample → Nat.Primes) (q107 : Rep q105.stage q104 q106) => have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes)
            (@Transfer.Prog.models_empty q105.stage) (@Transfer.tr_std q105.stage Type Nat.Primes) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q108
            (@Transfer.tr_std q105.stage Type ℝ) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q47 _ save _ (fun i => q45 (q84.run (q105.run i))) q109 (Rep.reidx (Rep.reidx q46 q84) q105) :);
            have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) hPrimes _ q104 _ q106 q110 q107 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 hPrimes (fixed ℝ) save q104) _ q111 :) :); have q114 := (opackOn_rep _ _
            (fun p => ieval save p) _ _ (fun i p => q45 (q84.run i) p) (@Transfer.tr_std q84.stage Type Nat.Primes) (@Transfer.tr_std q84.stage Type ℝ) q113 (HFinset.pred (HMeasure.supp q97)) :); have q115 := (Transfer.Prog.models_push _
            (fun ρ => ρ.1.2 → ℝ) q47 _ q98 _ (fun i p => q45 (q84.run i) p) q103 q114 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 hPrimes q97 q98) _ q115 :); have q117 := (Transfer.Prog.models_push _
            (fun ρ => ℝ) (fixed ℝ) _ (hsumOn (primes z) fun p => ieval save p) _ (fun i => (FMeasure.count (q2 (q5.run (q33.run (q40.run (q84.run i))))).primes).eval fun p => q45 (q84.run i) p) q96 q116 :);
            have q118 := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × ℝ) => ∃ (save : Nat.Primes → ℝ), (∀ p ∈ ρ.1.1.2.primes, Flyer.cash ρ.1.2 p
            (save p)) ∧ ρ.2 = ∑ p ∈ ρ.1.1.2.primes, save p) _ _ q117 :); have q120 := (fun (q119 : ShelfModel.Sample) => q0 _ _ (q41 (q84.run q119)) _ (q85 q119) :); have q121 := (Transfer.finish (Advert.Discount q72 (hsumOn (primes z)
            fun p => ieval save p)) _ q118 q120 :); (Transfer.doneBase q84.stage _ q121 :) :); (Transfer.dischargeProof _ _ _ b _ q83 q122 :) :); (Transfer.dischargeFixed _ _ q47 _ _ q44 q123 :) :); (Transfer.dischargeProof _ _ _ (id
            (OAI.NumberTheory.EllipticRank.Casting.Playhouse.ticketNo._proof_3 z)) _ q39 q124 :) :); (Transfer.discharge _ _ q36 _ _ q32 q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℕ) q127 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type QuoteData) q129 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q131 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q133 :)
          exact Transfer.doneClose _ _ q135); clear c a cart_stock hc ha y fit d ok save cp due b; intro P c capture a capture save b)
      exact ⟨save,b,rfl⟩
    · rwa [cart_s]

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
