-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Tags
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Seated
public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Ration

/-!
# Pruning on Sonar in Palette coordinates

Strengthens Ambient.Radio.Ration's sonar_prune using the selectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
set_option synthInstance.maxSize 4096
open scoped Performance

namespace Run

set_option allowUnsafeReducibility true in
attribute [local reducible] snapshot sceneOf

open Filter

variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook]
    {p : HPrime} {o : Obs z.G} (hp : z.cfg.Has p)
    {I : Type} [Nonempty I] [Fintype I] {e : fixed I ⟶ᵢ z.cfg.k.fin p}
    {c : Palette z.H I}

set_option maxHeartbeats 4000000 in
lemma seat_signal [z.Starry] (he : (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × (I → FinEmb (delta% (delta% ρ.1).2).K (delta% ρ.2))) (fun ρ => Function.Bijective (delta% ρ.2)) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => I → FinEmb (delta% (delta% ρ.1).2).K (delta% ρ.2)) (Arr (fixed I) (NF.fin (cfg z).k p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Nat.Primes) hPrimes
  (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) p) e)))
    (cfit : z.press.toPlant.Fits (z.label z.v p) (z.seatTag hp e) c) (j : I)
    {U : z.H.Zone z.String} {i : z.Bit o}
    (l : U ≤ z.fleet p) (hi : i ∈ₕ U) :
    ∃ y, y ∈ₕ c.pick {j} U ∧ i - y ∈ₕ c.pick {j}ᶜ U ∧
      ∀ᶠ ω in z.sonar p o, Same z.cfg.sea
        ((z.cfg.prune (z.cfg.placeFlag (seatPoint (e (std j))))).hit (ω.color i)) (ω.color y) := by
  obtain ⟨x,hx,rfl⟩ := (z.anchor p).lift (l hi)
  let W := (z.flood p z.mast).whereIn z.pull U
  have fwd : W.image z.pull ≤ U := by
    intro o y h
    obtain ⟨a,ha,rfl⟩ := Zone.mem_image.mp h
    exact (Zone.mem_whereIn.mp ha).2
  let m (s : Set I) : z.Mask := @Transfer.Prog.read ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes }) × (I → FinEmb (delta% (delta% (delta% ρ.1).1).2).K (delta% ρ.1).2))
    (fun ρ => (Production.frame (delta% (delta% (delta% (delta% ρ.1).1).1).2)).K.V → Prop) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes }) × (I → FinEmb
    (delta% (delta% (delta% ρ.1).1).2).K (delta% ρ.1).2)) => fun (v : (Production.frame (delta% (delta% (delta% (delta% ρ.1).1).1).2)).K.V) => @Not (@Membership.mem I (Set I) _ s (@Function.invFun I ((Production.frame
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)).K.V) _ (DFunLike.coe (Scenery.emb (delta% (delta% (delta% (delta% ρ.1).1).1).2).toScenery (((fun hpb0 => (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q1 := @Subtype.property ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => ρ.2 ∈ ρ.1.2.primes) hpb0.fst
                                     exact @seatTag._proof_1 I (⟨⟨⟨⟨PUnit.unit, hpb0.fst.val.fst.snd⟩, hpb0.fst.val.snd⟩, q1⟩, hpb0.snd⟩)))) : ∀ (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (Production.toProgram (delta% ρ.1).2).primes }) × (I → FinEmb (Production.toProgram (delta% (delta% (delta% ρ.1).1).2)).K (delta% ρ.1).2)), (delta% (delta% (delta% (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (Production.toProgram (delta% ρ.1).2).primes }) => I → FinEmb (Production.toProgram (delta% (delta% (delta% ρ.1).1).2)).K (delta% ρ.1).2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2), (delta% ρ.1).2⟩ (delta% ρ.2)).1).1).2) ∈ (Production.toProgram (delta% (delta% (delta% (delta% (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (Production.toProgram (delta% ρ.1).2).primes }) => I → FinEmb (Production.toProgram (delta% (delta% (delta% ρ.1).1).2)).K (delta% ρ.1).2) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2), (delta% ρ.1).2⟩ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (Production.toProgram (delta% ρ.1).2).primes }) (delta% ρ.2)).1).1).1).2)).primes) ρ)) ∘ (delta% ρ.2)) v))) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes }) => I → FinEmb (delta% (delta% (delta% ρ.1).1).2).K (delta% ρ.1).2) (Arr (fixed I) (NF.fin (cfg z).k p)) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes) (Settings.Has (cfg z).toSettings p) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) p) hp) e) (Mask z) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1 _ _
                                     let q7 := sceneOf z.p
                                     let q20 := (cfg z).k
                                     let q29 := Arr (fixed I) (NF.fin q20 p)
                                     have q36 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
                                     have q43 := @seatTag._proof_1 I
                                     have q51 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q1)
                                       (@Transfer.tr_std q1 Type Nat.Primes) :); have q49 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                       (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Scenery) (fixed Scenery) _ q7 _ (fun i => (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q7) _ q10 :);
                                       have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ ((cfg z).primes) _ (fun i => (q2 i).primes) q6 q11 :); have q47 := (fun (q4 : ShelfModel.Sample → Nat.Primes)
                                       (q5 : Rep q1 p q4) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q4 q12 q5 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q13 :); have q46 := (fun
                                       (q15 : Reidx q1) (q16 : ∀ (i : ShelfModel.Sample), q4 (q15.run i) ∈ (q2 (q15.run i)).primes) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed I) _
                                       (fun i => I) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage Type I) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q7 _ (fun i => (q2
                                       (q15.run i)).toScenery) (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                       (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx q1 _ _ _ q2 q3 q15))) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q7) _ q18 :); have q21 := (Transfer.Prog.models_push _
                                       (fun ρ => StationField) (fixed StationField) _ q20 _ (fun i => (q2 (q15.run i)).toStationField) (@Transfer.Prog.models_empty q15.stage) q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q4 (q15.run i)) q21 (Rep.reidx q5 q15) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q22 :);
                                       have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.fin q20 p) _ (fun i => FinEmb (q2 (q15.run i)).K (q4 (q15.run i))) q17 q23 :);
                                       have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q45 := (fun (q26 : Reidx q15.stage) (q27 : (i : ShelfModel.Sample) → I → FinEmb (q2 (q15.run (q26.run i))).K (q4
                                       (q15.run (q26.run i)))) (q28 : Rep q26.stage e q27) => have q31 := (fun (q30 : ShelfModel.Sample) => q16 (q26.run q30) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                       (fixed Production) _ z.p _ (fun i => q2 (q15.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q15) q26) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q26.run i))) q32 (Rep.reidx (Rep.reidx q5 q15) q26) :); have q34 := (@Transfer.Prog.models_assumeProof q26.stage
                                       ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => ρ.2 ∈ ρ.1.2.primes) (Settings.Has (cfg z).toSettings p) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Nat.Primes) hPrimes
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) p) hp (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q26.run i))⟩, q4 (q15.run (q26.run i))⟩) q31 q33 :);
                                       have q35 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.1.2.K ρ.1.2) q29 _ e _ q27 q34 q28 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ q36 _ (@Transfer.Prog.models_push _
                                       (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q15) q26)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _
                                       (fun i => Production.frame (q2 (q15.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q38 :);
                                       have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc (feed z)) _ (fun i => (Production.frame (q2 (q15.run (q26.run i)))).K.V)
                                       (@Transfer.Prog.models_empty q26.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q40
                                       (@Transfer.tr_std q26.stage Type Prop) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q44 := (@Transfer.Prog.fits q26.stage
                                       ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × (I → FinEmb ρ.1.1.2.K ρ.1.2)) (fun ρ => (Production.frame ρ.1.1.1.2).K.V → Prop) (fun ρ v => Function.invFun
                                       (DFunLike.coe (Scenery.emb ρ.1.1.1.2.toScenery (q43 ⟨⟨⟨⟨PUnit.unit, ρ.1.1.1.2⟩, ρ.1.1.2⟩, ρ.1.2⟩, ρ.2⟩)) ∘ ρ.2) v ∉ s)
                                       (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) =>
                                       I → FinEmb ρ.1.1.2.K ρ.1.2) q29 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) => ρ.2 ∈ ρ.1.2.primes)
                                       (Settings.Has (cfg z).toSettings p) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun
                                       (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) p) hp) e) (Mask z) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q26.run i))⟩, q4 (q15.run (q26.run i))⟩, q16
                                       (q26.run i)⟩, q27 i⟩) q35 q42 :); (Transfer.doneBase q26.stage _ q44 :) :); (Transfer.discharge _ _ q29 _ _ q25 q45 :) :); (Transfer.dischargeProof _ _ _ hp _ q14 q46 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q49 :)
                                     exact Transfer.doneClose _ _ q51))
  have step (s : Set I) {a} (ha : a ∈ₕ c.pick s W) :
      z.H.act z.pull a ∈ₕ c.pick s U ∧
      ∀ᶠ ω in z.sonar p o, z.morse hp ω.cell ∈ m s →
        ω.color (z.H.act z.pull a) ∈ₗ z.cfg.sea := by
    refine ⟨c.mono s fwd (c.sends s W z.pull (Zone.mem_image.mpr ⟨_,ha,rfl⟩)), ?_⟩
    have g : c.pick s (z.flood p z.mast) = z.hood p (m s) :=
      cfit.veil s z.aboard.listen (m s) (by (suffices q0 : ∀ (capture : Production) {p : Nat.Primes} (hp : p ∈ capture.primes) {e : I → FinEmb capture.K p}, ∀ v ∈ (Production.frame capture).group p, (fun v => Function.invFun (DFunLike.coe
                                               (Scenery.emb capture.toScenery (seatTag._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, p⟩, hp⟩, e⟩)) ∘ e) v ∉ s) v ↔ Function.invFun (DFunLike.coe (Scenery.emb capture.toScenery (seatTag._proof_1
                                               ⟨⟨⟨⟨PUnit.unit, capture⟩, p⟩, hp⟩, e⟩)) ∘ e) v ∉ s from (by
                                                rename_i qi1 _ _
                                                set_option backward.isDefEq.respectTransparency false in
                                                let q4 := fixed Production
                                                let q5 := z.toPlayhouse
                                                let q8 := GermKit.U.standard Type
                                                let q10 := sceneOf q5.p
                                                let q15 := (cfg z).toSettings
                                                let q24 := (cfg z).k
                                                let q28 := NF.fin q24 p
                                                let q34 := Arr (fixed I) q28
                                                let q36 := Playhouse.input q5 z.v
                                                let q69 := Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q5.p) p
                                                have q77 := @seatTag._proof_1 I
                                                have q85 := fun (q41 : ShelfModel.Stage) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q41)
                                                  (@Transfer.tr_std q41 Type Nat.Primes) :); have q83 := (fun (q42 : ShelfModel.Sample → Production) (q43 : Rep q41 q5.p q42) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
                                                  (fixed Scenery) _ q10 _ (fun i => (q42 i).toScenery) (@Transfer.Prog.models_empty q41) (@Transfer.Prog.rep_read q41 _ _ _ _ _ (sceneOf._proof_1 q5.p) _ (@Transfer.Prog.models_push q41
                                                  (PUnit.{1}) _ q4 _ _ _ q42 (@Transfer.Prog.models_empty q41) q43)) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q10) _ q47 :);
                                                  have q49 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q15.primes _ (fun i => (q42 i).primes) q46 q48 :); have q81 := (fun (q44 : ShelfModel.Sample → Nat.Primes)
                                                  (q45 : Rep q41 p q44) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q44 q49 q45 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q50 :);
                                                  have q80 := (fun (q52 : Reidx q41) (q53 : ∀ (i : ShelfModel.Sample), q44 (q52.run i) ∈ (q42 (q52.run i)).primes) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed I) _
                                                  (fun i => I) (@Transfer.Prog.models_empty q52.stage) (@Transfer.tr_std q52.stage Type I) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q10 _ (fun i =>
                                                  (q42 (q52.run i)).toScenery) (@Transfer.Prog.models_empty q52.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 q5.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                                                  (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx q41 q4 _ _ q42 q43 q52))) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q10) _ q55 :);
                                                  have q57 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q24 _ (fun i => (q42 (q52.run i)).toStationField) (@Transfer.Prog.models_empty q52.stage) q56 :);
                                                  have q58 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q44 (q52.run i)) q57 (Rep.reidx q45 q52) :); have q59 := (Transfer.Prog.rep_readType _
                                                  (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q28 _ (fun i => FinEmb (q42 (q52.run i)).K (q44 (q52.run i))) q54 q59 :);
                                                  have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q79 := (fun (q62 : Reidx q52.stage) (q63 : (i : ShelfModel.Sample) → I → FinEmb (q42 (q52.run
                                                  (q62.run i))).K (q44 (q52.run (q62.run i)))) (q64 : Rep q62.stage e q63) => have q66 := (fun (q65 : ShelfModel.Sample) => q53 (q62.run q65) :); have q67 := (Transfer.Prog.models_push _
                                                  (fun ρ => Production) q4 _ q5.p _ (fun i => q42 (q52.run (q62.run i))) (@Transfer.Prog.models_empty q62.stage) (Rep.reidx (Rep.reidx q43 q52) q62) :);
                                                  have q68 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q44 (q52.run (q62.run i))) q67 (Rep.reidx (Rep.reidx q45 q52) q62) :);
                                                  have q70 := (@Transfer.Prog.models_assumeProof q62.stage ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => ρ.2 ∈ ρ.1.2.primes) (Settings.Has q15 p) q69 hp (fun i =>
                                                  ⟨⟨PUnit.unit, q42 (q52.run (q62.run i))⟩, q44 (q52.run (q62.run i))⟩) q66 q68 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.1.2.K ρ.1.2) q34 _ e _ q63 q70 q64 :);
                                                  have q72 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q42 (q52.run (q62.run i)))) (@Transfer.Prog.models_empty q62.stage)
                                                  (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q62.stage)
                                                  (Rep.reidx (Rep.reidx q43 q52) q62))) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Input.loc
                                                  (feed z)) _ (fun i => (Production.frame (q42 (q52.run (q62.run i)))).K.V) (@Transfer.Prog.models_empty q62.stage) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
                                                  (fixed Prop) _ (fun i => Prop) q74 (@Transfer.tr_std q62.stage Type Prop) :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q75 :);
                                                  have q78 := (@Transfer.Prog.fits q62.stage ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × (I → FinEmb ρ.1.1.2.K ρ.1.2)) (fun ρ =>
                                                  (Production.frame ρ.1.1.1.2).K.V → Prop) (fun ρ v => Function.invFun (DFunLike.coe (Scenery.emb ρ.1.1.1.2.toScenery (q77 ⟨⟨⟨⟨PUnit.unit, ρ.1.1.1.2⟩, ρ.1.1.2⟩, ρ.1.2⟩, ρ.2⟩)) ∘ ρ.2) v ∉ s)
                                                  (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) =>
                                                  I → FinEmb ρ.1.1.2.K ρ.1.2) q34 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) => ρ.2 ∈ ρ.1.2.primes)
                                                  (Settings.Has q15 p) q69 hp) e) (Mask z) (fun i => ⟨⟨⟨⟨PUnit.unit, q42 (q52.run (q62.run i))⟩, q44 (q52.run (q62.run i))⟩, q53 (q62.run i)⟩, q63 i⟩) q71 q76 :);
                                                  (Transfer.doneBase q62.stage _ q78 :) :); (Transfer.discharge _ _ q34 _ _ q61 q79 :) :); (Transfer.dischargeProof _ _ _ hp _ q51 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                  (@Transfer.tr_std q41 Type Nat.Primes) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 (Type 2) Production) q83 :)
                                                have q106 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q1)
                                                  (@Transfer.tr_std q1 Type Nat.Primes) :); have q104 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q5.p q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  Production) q4 _ q5.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5.p) _ q11 :); have q13 := (Transfer.Prog.models_push _
                                                  (fun ρ => Scenery) (fixed Scenery) _ q10 _ (fun i => (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (snapshot._proof_7 q10) _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q15.primes _ (fun i => (q2 i).primes) q9 q14 :); have q102 := (fun
                                                  (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q6 q16 q7 :); have q18 := (Transfer.Prog.tr_readProp _
                                                  (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q17 :); have q101 := (fun (q19 : Reidx q1) (q20 : ∀ (i : ShelfModel.Sample), q6 (q19.run i) ∈ (q2 (q19.run i)).primes) => have q21 := (Transfer.Prog.models_push _
                                                  (fun ρ => Type) q8 _ (fixed I) _ (fun i => I) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage Type I) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
                                                  (fixed Scenery) _ q10 _ (fun i => (q2 (q19.run i)).toScenery) (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 q5.p) _
                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q19))) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (snapshot._proof_1 q10) _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q24 _ (fun i => (q2 (q19.run i)).toStationField)
                                                  (@Transfer.Prog.models_empty q19.stage) q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q6 (q19.run i)) q25 (Rep.reidx q7 q19) :);
                                                  have q27 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q28 _ (fun i => FinEmb (q2 (q19.run i)).K
                                                  (q6 (q19.run i))) q21 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q100 := (fun (q31 : Reidx q19.stage)
                                                  (q32 : (i : ShelfModel.Sample) → I → FinEmb (q2 (q19.run (q31.run i))).K (q6 (q19.run (q31.run i)))) (q33 : Rep q31.stage e q32) => have q35 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ _ _
                                                  (@Rep.reidx q1 q4 _ _ q2 q3 q19) q31)) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ q36.f _ (fun i => Production.frame (q2 (q19.run (q31.run i))))
                                                  (@Transfer.Prog.models_empty q31.stage) q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q19.run (q31.run i)))
                                                  (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q7 q19) q31) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.label._proof_1 q5 z.v p) _ q38 :);
                                                  have q40 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.Label) (Input.P q36) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                  (fixed Frame) Transfer.Prog.empty q36.f) (Playhouse.label q5 z.v p) (fun i => ⟨PUnit.unit, Production.frame (q2 (q19.run (q31.run i)))⟩) (fun i => q6 (q19.run (q31.run i))) q37 q39 :);
                                                  have q87 := (fun (q86 : ShelfModel.Sample) => q20 (q31.run q86) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q19.run (q31.run i)))
                                                  (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q19) q31) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q19.run
                                                  (q31.run i))) q88 (Rep.reidx (Rep.reidx q7 q19) q31) :); have q90 := (@Transfer.Prog.models_assumeProof q31.stage ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ =>
                                                  ρ.2 ∈ ρ.1.2.primes) (Settings.Has q15 p) q69 hp (fun i => ⟨⟨PUnit.unit, q2 (q19.run (q31.run i))⟩, q6 (q19.run (q31.run i))⟩) q87 q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  I → FinEmb ρ.1.1.2.K ρ.1.2) q34 _ e _ q32 q90 q33 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q85) _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  ρ.1.2.K.V → Prop) (IPred (Input.loc q36)) _ (m s) _ (fun i v => Function.invFun (DFunLike.coe (Scenery.emb (q2 (q19.run (q31.run i))).toScenery (q77 ⟨⟨⟨⟨PUnit.unit, q2 (q19.run
                                                  (q31.run i))⟩, q6 (q19.run (q31.run i))⟩, q20 (q31.run i)⟩, q32 i⟩)) ∘ q32 i) v ∉ s) q40 q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@seatTag._proof_2 _ _ hp _ qi1 e) _ q91 :);
                                                  have q95 := (@Transfer.Prog.models_push q31.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.Label) × (ρ.1.2.K.V → Prop)) (fun ρ => ρ.1.1.2.K.V → I) (Arr (Input.loc q36) (fixed I))
                                                  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × ρ.2.Label) (fun ρ => ρ.1.2.K.V → Prop) (IPred (Input.loc q36)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.Label)
                                                  (Input.P q36) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty q36.f) (Playhouse.label q5 z.v p)) (m s)) (seatTag z hp e) (fun i =>
                                                  ⟨⟨⟨PUnit.unit, Production.frame (q2 (q19.run (q31.run i)))⟩, q6 (q19.run (q31.run i))⟩, fun v => Function.invFun (DFunLike.coe (Scenery.emb (q2 (q19.run (q31.run i))).toScenery (q77
                                                  ⟨⟨⟨⟨PUnit.unit, q2 (q19.run (q31.run i))⟩, q6 (q19.run (q31.run i))⟩, q20 (q31.run i)⟩, q32 i⟩)) ∘ q32 i) v ∉ s⟩) (fun i => Function.invFun (DFunLike.coe (Scenery.emb (q2 (q19.run
                                                  (q31.run i))).toScenery (q77 ⟨⟨⟨⟨PUnit.unit, q2 (q19.run (q31.run i))⟩, q6 (q19.run (q31.run i))⟩, q20 (q31.run i)⟩, q32 i⟩)) ∘ q32 i)) q93 q94 :); have q96 := (Transfer.Prog.tr_readProp _
                                                  (fun ρ => ∀ v ∈ ρ.1.1.1.2.group ρ.1.1.2, ρ.1.2 v ↔ ρ.2 v ∉ s) _ _ q95 :); have q98 := (fun (q97 : ShelfModel.Sample) => @q0 _ _ (q20 (q31.run q97)) (q32 q97) :);
                                                  (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q96 q98) :) :); (Transfer.discharge _ _ q34 _ _ q30 q100 :) :); (Transfer.dischargeProof _ _ _ hp _ q18 q101 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q104 :)
                                                exact Transfer.doneClose _ _ q106); clear p hp e seat_signal he cfit l hx W fwd m ha; intro capture p hp e); intros; rfl)
    have hl : W ≤ z.flood p z.mast := fun {_} _ h => (Zone.mem_whereIn.mp h).1
    exact z.sonar_blind hp (hl (c.pick_le s W ha)) (g.le (c.mono s hl ha))
  have hxw : x ∈ₕ c.pick {j}ᶜ W ⊔ c.pick {j} W := by
    rw [sup_comm,c.split]; exact Zone.mem_whereIn.mpr ⟨hx,hi⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Zone.mem_sup.mp hxw
  obtain ⟨ha',fa⟩ := step _ ha
  obtain ⟨hb',fb⟩ := step _ hb
  rw [HX.act_add]
  refine ⟨_,hb',by simpa using ha',?_⟩
  filter_upwards [z.sonar_add hp (l (c.pick_le _ _ ha')) (l (c.pick_le _ _ hb')), fa, fb]
    with ω add pa pb
  have eq : ω.cell ∈ z.cfg.placeFlag (seatPoint (e (std j))) ↔
      z.seatTag hp e (z.morse hp ω.cell) = (std j) := by
    (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S) {p : Nat.Primes} (capture : (p : Nat.Primes) → Atlas P.toStationField p P.dial.n P.bar)
       (hp : p ∈ P.primes) {e : I → FinEmb P.K p}, Function.Bijective e → ∀ (capture_1 : Atlas.Chip (capture p)), let A : Atlas P.toStationField p P.dial.n P.bar := capture p;
       (fun (c : Atlas.Chip (capture p)) => ((fun (x : FinEmb P.K p) => x = e j) c.v : Prop)) capture_1 ↔ Function.invFun (β := (Production.frame P).K.V) (DFunLike.coe (F := FinEmb P.K p ↪ ↥(Scenery.retain P.toScenery)) (β := fun
       (x : FinEmb P.K p) => ↥(Scenery.retain P.toScenery)) (Scenery.emb P.toScenery (seatTag._proof_1 (I := I) (Sigma.mk (β := fun
       (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) => I → FinEmb (Production.toProgram ρ.1.1.2).K ρ.1.2) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes)
       (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
       Production) PUnit.unit P) p, hp⟩ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) e)) : FinEmb P.K p ↪ ↥(Scenery.retain P.toScenery)) ∘ e : I → (Production.frame P).K.V)
       (DFunLike.coe (F := FinEmb P.K p ↪ ↥(Scenery.retain P.toScenery)) (β := fun (x : FinEmb P.K p) => ↥(Scenery.retain P.toScenery)) (Scenery.emb P.toScenery (morse._proof_1 (Sigma.mk (β := fun
       (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) × ((p : Nat.Primes) → Atlas (Production.toProgram ρ.1.1.2).toStationField p (Production.toProgram ρ.1.1.2).dial.n
       (Production.toProgram ρ.1.1.2).bar)) => Atlas.Chip (k₀ := (Production.toProgram ρ.1.1.1.2).toStationField) (p := ρ.1.1.2) (n := (Production.toProgram ρ.1.1.1.2).dial.n) (b := (Production.toProgram ρ.1.1.1.2).bar) (ρ.2 ρ.1.1.2))
       (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) => (p : Nat.Primes) → Atlas (Production.toProgram ρ.1.1.2).toStationField p
       (Production.toProgram ρ.1.1.2).dial.n (Production.toProgram ρ.1.1.2).bar) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
       Production) PUnit.unit P) p, hp⟩ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) capture) capture_1)) : FinEmb P.K p ↪ ↥(Scenery.retain P.toScenery)) capture_1.v : ↥(Scenery.retain P.toScenery)) = j from
       (by
        rename_i qi1 _ qi2 _ _
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Production
        let q5 := z.toPlayhouse
        let q6 := q5.p
        have q23 := thePanel._proof_3 q5 z.v
        have q24 := piPresent q5 z.v
        have q25 := thePanel._proof_6 q5 z.v
        let q30 := sceneOf q6
        let q32 := fixed Scenery
        let q35 := fixed StationField
        let q58 := GermKit.U.standard Type
        let q77 := NF.fin (cfg z).k p
        let q83 := Arr (fixed I) q77
        let q104 := ω.cell
        let q105 := Params.chip (cfg z) p
        let q106 := seatPoint (ieval e (std j))
        let q107 := Params.placeFlag (cfg z) q106
        have q141 := @ieval._proof_1 (Input.loc (feed z)) (fixed I) (seatTag z hp e) (morse z hp q104)
        have q151 := @seatTag._proof_1 I
        have q183 := fun (q1 : ShelfModel.Stage) => have q181 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q6 q2) => have q179 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) = q2 (q7.run i)) =>
          have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q7)) :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q9 :);
          have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q177 := (fun (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q12.run i)))).g) (q14 : Rep q12.stage
          (String z).val q13) => have q175 := (fun (q15 : Reidx q12.stage) (q16 : ∀ (i : ShelfModel.Sample), q13 (q15.run i) = q13 (q15.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2
          (q7.run (q12.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) (Input.shapes
          (Playhouse.input q5 z.v)) _ ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q13 (q15.run i)) q17 (@Rep.reidx _ _ _ _ q13 q14 q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q18 :);
          have q174 := (fun (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → Production.Panel (q2 (q7.run (q12.run (q15.run (q20.run i))))) (q13 (q15.run (q20.run i)))) (q22 : @Rep (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q7) q12) q15) q20) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
          (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
          (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q2 (@Reidx.run q1 q7 (@Reidx.run
          (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q15 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q15) q20 i))))) (q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q15
          (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q15) q20 i)))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
          Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
          (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
          (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2
          (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
          (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
          (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
          (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
          (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q23) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
          (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
          (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
          (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
          (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
          (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g)
          (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq
          (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) =>
          Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
          (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2
          (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
          (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production)
          (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
          (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))))
          (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12)
          (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
          (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q24) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
          Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes
          (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
          (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q25) q21) => have q172 := (fun (q26 : Reidx q20.stage)
          (q27 : ∀ (i : ShelfModel.Sample), q21 (q26.run i) = q21 (q26.run i)) => have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _
          (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q15) q20) q26)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q32 _ q30 _
          (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run i)))))).toScenery) (@Transfer.Prog.models_empty q26.stage) q31 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q30) _ q33 :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q35 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run i)))))).toStationField) (@Transfer.Prog.models_empty q26.stage) q34 :);
          have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q30) _ q33 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run
          (q26.run i)))))).dial.n) q36 q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q30) _ q33 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q2 (q7.run (q12.run
          (q15.run (q20.run (q26.run i)))))).bar) q38 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q40 :); have q170 := (fun (q28 : ShelfModel.Sample → Nat.Primes)
          (q29 : Rep q26.stage p q28) => have q168 := (fun (q42 : Reidx q26.stage) (q43 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run i))))))).toStationField p (q2 (q7.run
          (q12.run (q15.run (q20.run (q26.run (q42.run i))))))).dial.n (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run i))))))).bar) (q44 : Rep q42.stage (Params.maps (cfg z)) q43) => have q45 := (Transfer.Prog.models_push _
          (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run i))))))) (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q7) q12) q15) q20) q26) q42) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q32 _ q30 _ (fun i => (q2 (q7.run
          (q12.run (q15.run (q20.run (q26.run (q42.run i))))))).toScenery) (@Transfer.Prog.models_empty q42.stage) q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q30) _ q47 :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => StationField) q35 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run i))))))).toStationField) (@Transfer.Prog.models_empty q42.stage) q48 :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run i))))))).dial.n) q49 (@Transfer.Prog.rep_read _ _ _ _ _ _
          (snapshot._proof_5 q30) _ q47) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run i))))))).bar) q50
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q30) _ q47) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (Params.atlases (cfg z)) _ (Params.maps
          (cfg z)) _ q43 q51 q44 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q28 (q42.run i)) q52 (Rep.reidx q29 q42) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Params.atlas._proof_1 qi1 (cfg z) p) _ q53 :); have q55 := (Transfer.tr_eq _ _ (Params.atlas (cfg z) p) (Params.atlas (cfg z) p) _ _ q54 q54 :); have q167 := (fun (q56 : Reidx q42.stage) (q57 : ∀ (i : ShelfModel.Sample), q43
          (q56.run i) (q28 (q42.run (q56.run i))) = q43 (q56.run i) (q28 (q42.run (q56.run i)))) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q56.stage)
          (@Transfer.tr_std q56.stage Type Nat.Primes) :); have q60 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q15) q20) q26) q42) q56 :);
          have q61 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run i)))))))) (@Transfer.Prog.models_empty q56.stage) q60 :);
          have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q32 _ q30 _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run
          (q56.run i)))))))).toScenery) (@Transfer.Prog.models_empty q56.stage) q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q30) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
          (HFinset hPrimes) _ ((cfg z).primes) _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run i)))))))).primes) q59 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ (fun i => q28
          (q42.run (q56.run i))) q65 (Rep.reidx (Rep.reidx q29 q42) q56) :); have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q66 :); have q166 := (fun (q68 : Reidx q56.stage) (q69 : ∀ (i : ShelfModel.Sample), q28
          (q42.run (q56.run (q68.run i))) ∈ (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run i))))))))).primes) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ (fixed I) _ (fun i => I)
          (@Transfer.Prog.models_empty q68.stage) (@Transfer.tr_std q68.stage Type I) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q32 _ q30 _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run
          (q68.run i))))))))).toScenery) (@Transfer.Prog.models_empty q68.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q32 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q68.stage)
          (@Rep.reidx _ q4 _ _ _ q60 q68))) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q30) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => StationField) q35 _ ((cfg z).k) _ (fun i => (q2 (q7.run
          (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run i))))))))).toStationField) (@Transfer.Prog.models_empty q68.stage) q72 :); have q74 := (Rep.reidx (Rep.reidx (Rep.reidx q29 q42) q56) q68 :);
          have q75 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q28 (q42.run (q56.run (q68.run i)))) q73 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q75 :);
          have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q77 _ (fun i => FinEmb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run i))))))))).K (q28 (q42.run (q56.run (q68.run i))))) q70 q76 :);
          have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q78 :); have q165 := (fun (q80 : Reidx q68.stage) (q81 : (i : ShelfModel.Sample) → I → FinEmb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run
          (q68.run (q80.run i)))))))))).K (q28 (q42.run (q56.run (q68.run (q80.run i)))))) (q82 : Rep q80.stage e q81) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q15.run
          (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run i)))))))))) (@Transfer.Prog.models_empty q80.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q60 q68) q80) :); have q85 := (Transfer.Prog.models_push _ (fun ρ =>
          Nat.Primes) hPrimes _ p _ (fun i => q28 (q42.run (q56.run (q68.run (q80.run i))))) q84 (Rep.reidx q74 q80) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.2.K ρ.2) q83 _ e _ q81 q85 q82 :);
          have q87 := (Transfer.Prog.tr_readProp _ (fun ρ => Function.Bijective ρ.2) _ _ q86 :); have q164 := (fun (q88 : Reidx q80.stage) (q89 : ∀ (i : ShelfModel.Sample), Function.Bijective (q81 (q88.run i))) =>
          have q90 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run i))))))))))) (@Transfer.Prog.models_empty q88.stage)
          (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q60 q68) q80) q88) :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
          Scenery) q32 _ q30 _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run i))))))))))).toScenery) (@Transfer.Prog.models_empty q88.stage) q91 :);
          have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q30) _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => StationField) q35 _ ((base z).k) _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run
          (q42.run (q56.run (q68.run (q80.run (q88.run i))))))))))).toStationField) (@Transfer.Prog.models_empty q88.stage) q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q28 (q42.run (q56.run
          (q68.run (q80.run (q88.run i)))))) q94 (@Rep.reidx _ _ _ p _ (Rep.reidx q74 q80) q88) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((base z).n) _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run
          (q42.run (q56.run (q68.run (q80.run (q88.run i))))))))))).dial.n) q95 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q30) _ q92) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((base z).bar) _
          (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run i))))))))))).bar) q96 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q30) _ q92) :); have q98 := (Rep.reidx
          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q43 q44 q56) q68) q80) q88 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Params.atlases (base z).toParams) _
          (Params.maps (base z).toParams) _ (fun i => q43 (q56.run (q68.run (q80.run (q88.run i))))) q97 q98 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q99 :); have q162 := (fun
          (q101 : Reidx q88.stage) (q102 : (i : ShelfModel.Sample) → Atlas.Chip (q43 (q56.run (q68.run (q80.run (q88.run (q101.run i))))) (q28 (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))))
          (q103 : Rep q101.stage q104 q102) => have q108 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q60 q68) q80) q88) q101 :); have q109 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))))))) (@Transfer.Prog.models_empty q101.stage) q108 :);
          have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q32 _ q30 _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run
          (q68.run (q80.run (q88.run (q101.run i)))))))))))).toScenery) (@Transfer.Prog.models_empty q101.stage) q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q30) _ q111 :);
          have q113 := (Transfer.Prog.models_push _ (fun ρ => StationField) q35 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))))))).toStationField)
          (@Transfer.Prog.models_empty q101.stage) q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q28 (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i))))))) q113
          (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx q74 q80) q88) q101) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run
          (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))))))).dial.n) q114 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q30) _ q111) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _
          (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))))))).bar) q115 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q30) _ q111) :);
          have q117 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Params.atlases (cfg z)) _ (Params.maps (cfg z)) _ (fun i => q43 (q56.run (q68.run (q80.run (q88.run (q101.run i)))))) q116
          (@Rep.reidx _ _ _ _ _ q98 q101) :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q105 _ (fun i => Atlas.Chip (q43
          (q56.run (q68.run (q80.run (q88.run (q101.run i))))) (q28 (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i))))))))) (@Transfer.Prog.models_empty q101.stage) q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q58 _ (fixed Prop) _ (fun i => Prop) q119 (@Transfer.tr_std q101.stage Type Prop) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => StationField) q35 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run
          (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))))))).toStationField) (@Transfer.Prog.models_empty q101.stage) q112 :); have q122 := (Rep.reidx (@Rep.reidx _ _ _ p _ (Rep.reidx q74 q80) q88) q101 :);
          have q123 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q28 (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i))))))) q121 q122 :); have q124 := (Transfer.Prog.rep_readType _
          (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q77 _ (fun i => FinEmb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run
          (q101.run i)))))))))))).K (q28 (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))) (@Transfer.Prog.models_empty q101.stage) q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ (fixed I) _
          (fun i => I) (@Transfer.Prog.models_empty q101.stage) (@Transfer.tr_std q101.stage Type I) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q77 _ (fun i => FinEmb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run
          (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))))))).K (q28 (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))) q126 q124 :); have q128 := (Rep.reidx (@Rep.reidx _ q83 _ e q81 q82 q88) q101 :);
          have q129 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q83 _ e _ (fun i => q81 (q88.run (q101.run i))) q127 q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed I) _ (std j) _ (fun i => j) q129
          (@Transfer.tr_std q101.stage I j) :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed I) q77 e (std j)) _ q130 :); have q132 := (@Transfer.Prog.models_push q101.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
          ρ.2) q77 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q58 Transfer.Prog.empty q77) (ieval e (std j)) (fun i => ⟨PUnit.unit, FinEmb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run
          (q101.run i)))))))))))).K (q28 (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))⟩) (fun i => q81 (q88.run (q101.run i)) j) q125 q131 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@seatPoint._proof_1 q77
          (ieval e (std j))) _ q132 :); have q134 := (@Transfer.Prog.models_push q101.stage ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ =>
          FinEmb ρ.1.1.1.1.2.K ρ.1.1.1.2 → Prop) (IPred q77) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Params.atlases (cfg z))
          (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
          ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q35 Transfer.Prog.empty (cfg z).k) p) (cfg z).n) (cfg z).bar) (Params.maps (cfg z))) q106 (fun i =>
          ⟨⟨⟨⟨⟨PUnit.unit, (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))))))).toStationField⟩, q28 (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i))))))⟩, (q2
          (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))))))).dial.n⟩, (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run
          (q101.run i)))))))))))).bar⟩, q43 (q56.run (q68.run (q80.run (q88.run (q101.run i)))))⟩) (fun i x => x = q81 (q88.run (q101.run i)) j) q117 q133 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@Params.placeFlag._proof_1 qi1
          (cfg z) p q106) _ q134 :); have q136 := (@Transfer.Prog.models_push q101.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q105 (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q58
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q58 Transfer.Prog.empty q105) (fixed Prop)) q107 (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q43 (q56.run (q68.run (q80.run (q88.run (q101.run i))))) (q28 (q42.run (q56.run (q68.run (q80.run
          (q88.run (q101.run i))))))))⟩, Prop⟩) (fun i c => c.v = q81 (q88.run (q101.run i)) j) q120 q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q105 _ q104 _ q102 q136 q103 :);
          have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q105 (fixed Prop) q107 q104) _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q107 q104) _ (fun i => (q102 i).v = q81
          (q88.run (q101.run i)) j) (@Transfer.Prog.models_empty q101.stage) q138 :); have q140 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q139 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _
          ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i))))))))))))) (@Transfer.Prog.models_empty q101.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q101.stage) q108)) :);
          have q143 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ (Input.loc (feed z)) _ (fun i => (Production.frame (q2 (q7.run (q12.run (q15.run (q20.run
          (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i))))))))))))).K.V) (@Transfer.Prog.models_empty q101.stage) q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ (fixed I) _ (fun i => I) q144
          (@Transfer.tr_std q101.stage Type I) :); have q147 := (fun (q146 : ShelfModel.Sample) => q69 (q80.run (q88.run (q101.run q146))) :); have q148 := (@Transfer.Prog.models_assumeProof q101.stage
          ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => ρ.2 ∈ ρ.1.2.primes) (Settings.Has (cfg z).toSettings p) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Nat.Primes) hPrimes
          (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) p) hp (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))))))⟩, q28
          (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i))))))⟩) q147 (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q101.stage) q108) q122) :);
          have q149 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.1.2.K ρ.1.2) q83 _ e _ (fun i => q81 (q88.run (q101.run i))) q148 q128 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _
          (@seatTag._proof_2 _ _ hp _ qi2 e) _ q149 :); have q152 := (@Transfer.Prog.models_push q101.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Input.loc (feed z)) (fixed I)) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q58 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q58 Transfer.Prog.empty (Input.loc (feed z))) (fixed I)) (seatTag z hp e) (fun i => ⟨⟨PUnit.unit, (Production.frame (q2 (q7.run (q12.run
          (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i))))))))))))).K.V⟩, I⟩) (fun i => Function.invFun (DFunLike.coe (Scenery.emb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run
          (q68.run (q80.run (q88.run (q101.run i)))))))))))).toScenery (q151 ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))))))⟩, q28 (q42.run (q56.run (q68.run
          (q80.run (q88.run (q101.run i))))))⟩, q69 (q80.run (q88.run (q101.run i)))⟩, q81 (q88.run (q101.run i))⟩)) ∘ q81 (q88.run (q101.run i)))) q145 q150 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _
          (@morse._proof_2 _ qi1 _ hp q104) _ (@Transfer.Prog.models_push _ _ _ q105 _ q104 _ q102 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q148 (@Rep.reidx _ _ _ _ _ q98 q101)) q103) :);
          have q154 := (@Transfer.Prog.models_push q101.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (Input.loc (feed z)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) (Arr (Input.loc (feed z)) (fixed I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q58 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q58 Transfer.Prog.empty (Input.loc (feed z))) (fixed I))
          (seatTag z hp e)) (morse z hp q104) (fun i => ⟨⟨⟨PUnit.unit, (Production.frame (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i))))))))))))).K.V⟩, I⟩, Function.invFun
          (DFunLike.coe (Scenery.emb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))))))).toScenery (q151 ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run (q15.run (q20.run (q26.run
          (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))))))⟩, q28 (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i))))))⟩, q69 (q80.run (q88.run (q101.run i)))⟩, q81 (q88.run (q101.run i))⟩)) ∘ q81 (q88.run
          (q101.run i)))⟩) (fun i => DFunLike.coe (Scenery.emb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))))))).toScenery (morse._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run
          (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i)))))))))))⟩, q28 (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run i))))))⟩, q69 (q80.run (q88.run (q101.run i)))⟩, q43 (q56.run
          (q68.run (q80.run (q88.run (q101.run i)))))⟩, q102 i⟩)) (q102 i).v) q152 q153 :); have q155 := (Transfer.tr_eq _ _ (ieval (seatTag z hp e) (morse z hp q104)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q141 _ q154)
          (@Transfer.tr_std q101.stage I j) :); have q160 : (∀ (q156 : ShelfModel.Sample), let A := q43 (q56.run (q68.run (q80.run (q88.run (q101.run q156))))) (q28 (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run q156)))))));
                                                  (fun c => (fun x => x = q81 (q88.run (q101.run q156)) j) c.v) (q102 q156) ↔ Function.invFun (DFunLike.coe (Scenery.emb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run
                                                  (q68.run (q80.run (q88.run (q101.run q156)))))))))))).toScenery (q151 ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run
                                                  (q101.run q156)))))))))))⟩, q28 (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run q156))))))⟩, q69 (q80.run (q88.run (q101.run q156)))⟩, q81 (q88.run (q101.run q156))⟩)) ∘ q81 (q88.run
                                                  (q101.run q156))) (DFunLike.coe (Scenery.emb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run q156)))))))))))).toScenery (morse._proof_1
                                                  ⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q42.run (q56.run (q68.run (q80.run (q88.run (q101.run q156)))))))))))⟩, q28 (q42.run (q56.run (q68.run (q80.run (q88.run
                                                  (q101.run q156))))))⟩, q69 (q80.run (q88.run (q101.run q156)))⟩, q43 (q56.run (q68.run (q80.run (q88.run (q101.run q156)))))⟩, q102 q156⟩)) (q102 q156).v) = j) := (fun
          (q156 : ShelfModel.Sample) => let q157 := (q56.run (q68.run (q80.run (q88.run (q101.run q156)))) :); let q158 := (q26.run (q42.run q157) :); (q0 _ (q13 (q15.run (q20.run q158))) (q21 q158) (q43 q157) (q69 (q80.run (q88.run
          (q101.run q156)))) (q89 (q101.run q156)) (q102 q156) :) :); have q161 := (Transfer.finish _ _ (Transfer.tr_iff (q104 ∈ q107) _ _ _ q140 q155) q160 :); (Transfer.doneBase q101.stage _ q161 :) :); (Transfer.discharge _ _
          (Params.chip (base z).toParams p) _ _ q100 q162 :) :); (Transfer.dischargeProof _ _ _ he _ q87 q164 :) :); (Transfer.discharge _ _ q83 _ _ q79 q165 :) :); (Transfer.dischargeProof _ _ _ hp _ q67 q166 :) :);
          (Transfer.dischargeProof _ _ _ rfl _ q55 q167 :) :); (Transfer.discharge _ _ (Params.atlases (cfg z)) _ _ q41 q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26.stage Type Nat.Primes) q170 :) :);
          (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q21 q21 q22 q22) q172 :) :); (Transfer.discharge _ _ _ _ _ q19 q174 :) :); (Transfer.dischargeProof _ _ _ rfl _
          (@Transfer.tr_eq _ _ _ _ _ q13 q13 q14 q14) q175 :) :); (Transfer.discharge _ _ (Input.shapes (Playhouse.input q5 z.v)) _ _ q11 q177 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q179 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q181 :)
        exact Transfer.doneClose _ _ q183); clear p hp e seat_signal he cfit l W fwd m step ha hb hx hxw fa fb ω add pa pb; intro P S F p capture hp e he capture A)
    suffices ∀ v, v = e j ↔ Function.invFun (P.emb hp ∘ e) (P.emb hp v) = j from this _
    rintro v
    obtain ⟨k,rfl⟩ := he.2 v
    have h : Function.invFun (P.emb hp ∘ e) (P.emb hp (e k)) = k :=
      Function.leftInverse_invFun ((P.emb hp).injective.comp he.1) k
    rw [h, he.1.eq_iff]
  by_cases k : ω.cell ∈ z.cfg.placeFlag (seatPoint (e (std j)))
  · rw [z.cfg.prune_on k]
    apply add.trans
    rw [Same,add_sub_cancel_right]
    rw [eq] at k
    exact pa (by (suffices q0 : ∀ (capture : Production), ∀ {x40 : Nat.Primes}, ∀ (x41 : x40 ∈ capture.primes), ∀ {x42 : I → FinEmb capture.K x40}, ∀ (x43 : (p : Nat.Primes) → Atlas capture.toStationField p capture.dial.n capture.bar), ∀ (x44 : Atlas.Chip
                    (x43 x40)), (@Eq I (@Function.invFun I ((Production.frame capture).K.V) _ (DFunLike.coe (Scenery.emb capture.toScenery (seatTag._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x40⟩, x41⟩, x42⟩)) ∘ x42) (DFunLike.coe
                    (Scenery.emb capture.toScenery (morse._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x40⟩, x41⟩, x43⟩, x44⟩)) x44.v)) j) → @Not (@Membership.mem I (Set I) _ ({j}ᶜ) (@Function.invFun I ((Production.frame capture).K.V) _
                    (DFunLike.coe (Scenery.emb capture.toScenery (seatTag._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x40⟩, x41⟩, x42⟩)) ∘ x42) (DFunLike.coe (Scenery.emb capture.toScenery (morse._proof_1
                    ⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x40⟩, x41⟩, x43⟩, x44⟩)) x44.v))) from (by
                     rename_i qi1 _ qi2 _ _
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := fixed Production
                     let q5 := z.p
                     let q8 := GermKit.U.standard Type
                     let q10 := sceneOf q5
                     let q13 := fixed Scenery
                     let q16 := (cfg z).toSettings
                     let q25 := fixed StationField
                     let q26 := (cfg z).k
                     let q30 := NF.fin q26 p
                     let q36 := Arr (fixed I) q30
                     let q61 := Input.loc (feed z)
                     let q62 := morse z hp ω.cell
                     have q63 := @ieval._proof_1 q61 (fixed I) (seatTag z hp e) q62
                     have q64 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
                     let q76 := Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q5) p
                     have q80 := @seatTag._proof_1 I
                     let q87 := m {j}ᶜ
                     have q134 := fun (q92 : ShelfModel.Stage) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q92) (@Transfer.tr_std q92 Type Nat.Primes) :);
                       have q132 := (fun (q93 : ShelfModel.Sample → Production) (q94 : Rep q92 q5 q93) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q13 _ q10 _ (fun i => (q93 i).toScenery) (@Transfer.Prog.models_empty q92)
                       (@Transfer.Prog.rep_read q92 _ _ _ _ q13 (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push q92 (PUnit.{1}) _ q4 _ q5 _ q93 (@Transfer.Prog.models_empty q92) q94)) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _
                       (snapshot._proof_7 q10) _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q16.primes _ (fun i => (q93 i).primes) q97 q99 :); have q130 := (fun
                       (q95 : ShelfModel.Sample → Nat.Primes) (q96 : Rep q92 p q95) => have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q95 q100 q96 :); have q102 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                       ρ.2 ∈ ρ.1.2) _ _ q101 :); have q129 := (fun (q103 : Reidx q92) (q104 : ∀ (i : ShelfModel.Sample), q95 (q103.run i) ∈ (q93 (q103.run i)).primes) => have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
                       (fixed I) _ (fun i => I) (@Transfer.Prog.models_empty q103.stage) (@Transfer.tr_std q103.stage Type I) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q13 _ q10 _ (fun i => (q93
                       (q103.run i)).toScenery) (@Transfer.Prog.models_empty q103.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q13 (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
                       (@Transfer.Prog.models_empty q103.stage) (@Rep.reidx q92 q4 _ _ q93 q94 q103))) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q10) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
                       StationField) q25 _ q26 _ (fun i => (q93 (q103.run i)).toStationField) (@Transfer.Prog.models_empty q103.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _
                       (fun i => q95 (q103.run i)) q108 (Rep.reidx q96 q103) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q30 _
                       (fun i => FinEmb (q93 (q103.run i)).K (q95 (q103.run i))) q105 q110 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q111 :); have q128 := (fun (q113 : Reidx q103.stage)
                       (q114 : (i : ShelfModel.Sample) → I → FinEmb (q93 (q103.run (q113.run i))).K (q95 (q103.run (q113.run i)))) (q115 : Rep q113.stage e q114) => have q117 := (fun (q116 : ShelfModel.Sample) => q104 (q113.run q116) :);
                       have q118 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q93 (q103.run (q113.run i))) (@Transfer.Prog.models_empty q113.stage) (Rep.reidx (Rep.reidx q94 q103) q113) :);
                       have q119 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q95 (q103.run (q113.run i))) q118 (Rep.reidx (Rep.reidx q96 q103) q113) :);
                       have q120 := (@Transfer.Prog.models_assumeProof q113.stage ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => ρ.2 ∈ ρ.1.2.primes) (Settings.Has q16 p) q76 hp (fun i => ⟨⟨PUnit.unit, q93 (q103.run
                       (q113.run i))⟩, q95 (q103.run (q113.run i))⟩) q117 q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.1.2.K ρ.1.2) q36 _ e _ q114 q120 q115 :); have q122 := (Transfer.Prog.models_push _
                       (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q93 (q103.run (q113.run i)))) (@Transfer.Prog.models_empty q113.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q64 _
                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q113.stage) (Rep.reidx (Rep.reidx q94 q103) q113))) :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q122 :);
                       have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q61 _ (fun i => (Production.frame (q93 (q103.run (q113.run i)))).K.V) (@Transfer.Prog.models_empty q113.stage) q123 :);
                       have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed Prop) _ (fun i => Prop) q124 (@Transfer.tr_std q113.stage Type Prop) :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ =>
                       ρ.1.2 → ρ.2) _ _ q125 :); have q127 := (@Transfer.Prog.fits q113.stage ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × (I → FinEmb ρ.1.1.2.K ρ.1.2)) (fun ρ =>
                       (Production.frame ρ.1.1.1.2).K.V → Prop) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × (I → FinEmb ρ.1.1.2.K ρ.1.2)) => fun (v : (Production.frame ρ.1.1.1.2).K.V) =>
                       @Not (@Membership.mem I (Set I) _ ({j}ᶜ) (Function.invFun (DFunLike.coe (Scenery.emb ρ.1.1.1.2.toScenery (q80 ⟨⟨⟨⟨PUnit.unit, ρ.1.1.1.2⟩, ρ.1.1.2⟩, ρ.1.2⟩, ρ.2⟩)) ∘ ρ.2) v)))
                       (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) =>
                       I → FinEmb ρ.1.1.2.K ρ.1.2) q36 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) => ρ.2 ∈ ρ.1.2.primes)
                       (Settings.Has q16 p) q76 hp) e) (Mask z) (fun i => ⟨⟨⟨⟨PUnit.unit, q93 (q103.run (q113.run i))⟩, q95 (q103.run (q113.run i))⟩, q104 (q113.run i)⟩, q114 i⟩) q121 q126 :); (Transfer.doneBase q113.stage _ q127 :) :);
                       (Transfer.discharge _ _ q36 _ _ q112 q128 :) :); (Transfer.dischargeProof _ _ _ hp _ q102 q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type Nat.Primes) q130 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 (Type 2) Production) q132 :)
                     have q163 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Nat.Primes) :);
                       have q161 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q5 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                       have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5) _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q13 _ q10 _ (fun i => (q2 i).toScenery)
                       (@Transfer.Prog.models_empty q1) q12 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q10) _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q16.primes _
                       (fun i => (q2 i).primes) q9 q15 :); have q159 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q6 q17 q7 :);
                       have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q18 :); have q158 := (fun (q20 : Reidx q1) (q21 : ∀ (i : ShelfModel.Sample), q6 (q20.run i) ∈ (q2 (q20.run i)).primes) =>
                       have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed I) _ (fun i => I) (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage Type I) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                       Scenery) q13 _ q10 _ (fun i => (q2 (q20.run i)).toScenery) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q13 (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
                       (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q20))) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q10) _ q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                       StationField) q25 _ q26 _ (fun i => (q2 (q20.run i)).toStationField) (@Transfer.Prog.models_empty q20.stage) q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q6
                       (q20.run i)) q27 (Rep.reidx q7 q20) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q30 _ (fun i => FinEmb (q2
                       (q20.run i)).K (q6 (q20.run i))) q22 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q157 := (fun (q33 : Reidx q20.stage) (q34 : (i : ShelfModel.Sample) → I → FinEmb (q2
                       (q20.run (q33.run i))).K (q6 (q20.run (q33.run i)))) (q35 : Rep q33.stage e q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ (fun i => q2 (q20.run (q33.run i)))
                       (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q3 q20) q33) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                       Scenery) q13 _ q10 _ (fun i => (q2 (q20.run (q33.run i))).toScenery) (@Transfer.Prog.models_empty q33.stage) q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q10) _ q39 :);
                       have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) q25 _ ((cfg z).k) _ (fun i => (q2 (q20.run (q33.run i))).toStationField) (@Transfer.Prog.models_empty q33.stage) q40 :);
                       have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q10) _ q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => (q2 (q20.run (q33.run i))).dial.n) q41 q42 :);
                       have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q10) _ q39 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q16.bar _ (fun i => (q2 (q20.run (q33.run i))).bar) q43 q44 :);
                       have q46 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q45 :); have q155 := (fun (q47 : Reidx q33.stage) (q48 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2
                       (q20.run (q33.run (q47.run i)))).toStationField p (q2 (q20.run (q33.run (q47.run i)))).dial.n (q2 (q20.run (q33.run (q47.run i)))).bar) (q49 : Rep q47.stage (Params.maps (cfg z)) q48) =>
                       have q50 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q13 _ q10 _ (fun i => (q2 (q20.run (q33.run (q47.run i)))).toScenery) (@Transfer.Prog.models_empty q47.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q13
                       (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q47.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q20) q33) q47))) :);
                       have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q10) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => StationField) q25 _ ((base z).k) _ (fun i => (q2 (q20.run (q33.run
                       (q47.run i)))).toStationField) (@Transfer.Prog.models_empty q47.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q20.run (q33.run (q47.run i)))) q52 (Rep.reidx
                       (Rep.reidx (Rep.reidx q7 q20) q33) q47) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((base z).n) _ (fun i => (q2 (q20.run (q33.run (q47.run i)))).dial.n) q53
                       (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q10) _ q50) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((base z).bar) _ (fun i => (q2 (q20.run (q33.run (q47.run i)))).bar) q54
                       (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q10) _ q50) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Params.atlases (base z).toParams) _
                       (Params.maps (base z).toParams) _ q48 q55 q49 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q56 :); have q153 := (fun (q58 : Reidx q47.stage)
                       (q59 : (i : ShelfModel.Sample) → Atlas.Chip (q48 (q58.run i) (q6 (q20.run (q33.run (q47.run (q58.run i))))))) (q60 : Rep q58.stage ω.cell q59) => have q65 := (Transfer.Prog.rep_read _ _ _ _ _ q64 _
                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q20) q33) q47) q58)) :);
                       have q66 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q20.run (q33.run (q47.run (q58.run i)))))) (@Transfer.Prog.models_empty q58.stage) q65 :);
                       have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q61 _ (fun i => (Production.frame (q2 (q20.run (q33.run (q47.run
                       (q58.run i)))))).K.V) (@Transfer.Prog.models_empty q58.stage) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed I) _ (fun i => I) q68 (@Transfer.tr_std q58.stage Type I) :); have q71 := (fun
                       (q70 : ShelfModel.Sample) => q21 (q33.run (q47.run (q58.run q70))) :); have q72 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q20) q33) q47) q58 :); have q73 := (Rep.reidx (Rep.reidx (Rep.reidx
                       (Rep.reidx q3 q20) q33) q47) q58 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q20.run (q33.run (q47.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q73 :);
                       have q75 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q20.run (q33.run (q47.run (q58.run i))))) q74 q72 :); have q77 := (@Transfer.Prog.models_assumeProof q58.stage
                       ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => ρ.2 ∈ ρ.1.2.primes) (Settings.Has q16 p) q76 hp (fun i => ⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run i))))⟩, q6 (q20.run (q33.run (q47.run
                       (q58.run i))))⟩) q71 q75 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.1.2.K ρ.1.2) q36 _ e _ (fun i => q34 (q47.run (q58.run i))) q77 (@Rep.reidx _ q36 _ e _
                       (@Rep.reidx _ q36 _ e q34 q35 q47) q58) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@seatTag._proof_2 _ _ hp _ qi2 e) _ q78 :); have q81 := (@Transfer.Prog.models_push q58.stage
                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q61 (fixed I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                       Type) q8 Transfer.Prog.empty q61) (fixed I)) (seatTag z hp e) (fun i => ⟨⟨PUnit.unit, (Production.frame (q2 (q20.run (q33.run (q47.run (q58.run i)))))).K.V⟩, I⟩) (fun i => Function.invFun (DFunLike.coe (Scenery.emb
                       (q2 (q20.run (q33.run (q47.run (q58.run i))))).toScenery (q80 ⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run i))))⟩, q6 (q20.run (q33.run (q47.run (q58.run i))))⟩, q21 (q33.run (q47.run (q58.run i)))⟩, q34
                       (q47.run (q58.run i))⟩)) ∘ q34 (q47.run (q58.run i)))) q69 q79 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@morse._proof_2 _ qi1 _ hp ω.cell) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q59
                       (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q77 (@Rep.reidx _ _ _ _ q48 q49 q58)) q60) :); have q83 := (@Transfer.Prog.models_push q58.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
                       ρ.1.1.2) q61 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q61 (fixed I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                       Type) q8 Transfer.Prog.empty q61) (fixed I)) (seatTag z hp e)) q62 (fun i => ⟨⟨⟨PUnit.unit, (Production.frame (q2 (q20.run (q33.run (q47.run (q58.run i)))))).K.V⟩, I⟩, Function.invFun (DFunLike.coe (Scenery.emb (q2
                       (q20.run (q33.run (q47.run (q58.run i))))).toScenery (q80 ⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run i))))⟩, q6 (q20.run (q33.run (q47.run (q58.run i))))⟩, q21 (q33.run (q47.run (q58.run i)))⟩, q34
                       (q47.run (q58.run i))⟩)) ∘ q34 (q47.run (q58.run i)))⟩) (fun i => DFunLike.coe (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run i))))).toScenery (morse._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run
                       (q58.run i))))⟩, q6 (q20.run (q33.run (q47.run (q58.run i))))⟩, q21 (q33.run (q47.run (q58.run i)))⟩, q48 (q58.run i)⟩, q59 i⟩)) (q59 i).v) q81 q82 :); have q84 := (Transfer.tr_eq _ _ (ieval
                       (seatTag z hp e) q62) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q83) (@Transfer.tr_std q58.stage I j) :); have q152 := (fun (q85 : Reidx q58.stage) (q86 : ∀ (i : ShelfModel.Sample), Function.invFun (DFunLike.coe
                       (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))).toScenery (q80 ⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run
                       (q85.run i)))))⟩, q21 (q33.run (q47.run (q58.run (q85.run i))))⟩, q34 (q47.run (q58.run (q85.run i)))⟩)) ∘ q34 (q47.run (q58.run (q85.run i)))) (DFunLike.coe (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run
                       (q85.run i)))))).toScenery (morse._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q21 (q33.run (q47.run (q58.run
                       (q85.run i))))⟩, q48 (q58.run (q85.run i))⟩, q59 (q85.run i)⟩)) (q59 (q85.run i)).v) = j) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2
                       (q20.run (q33.run (q47.run (q58.run (q85.run i))))))) (@Transfer.Prog.models_empty q85.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q64 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                       (@Transfer.Prog.models_empty q85.stage) (@Rep.reidx _ q4 _ _ _ q73 q85))) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
                       Type) q8 _ q61 _ (fun i => (Production.frame (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i))))))).K.V) (@Transfer.Prog.models_empty q85.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
                       (fixed Prop) _ (fun i => Prop) q90 (@Transfer.tr_std q85.stage Type Prop) :); have q136 := (fun (q135 : ShelfModel.Sample) => q21 (q33.run (q47.run (q58.run (q85.run q135)))) :);
                       have q137 := (@Transfer.Prog.models_assumeProof q85.stage ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => ρ.2 ∈ ρ.1.2.primes) (Settings.Has q16 p) q76 hp (fun i => ⟨⟨PUnit.unit, q2 (q20.run (q33.run
                       (q47.run (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩) q136 (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                       (@Transfer.Prog.models_empty q85.stage) (@Rep.reidx _ q4 _ _ _ q73 q85)) (@Rep.reidx _ _ _ p _ q72 q85)) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.1.2.K ρ.1.2) q36 _ e _ (fun i => q34
                       (q47.run (q58.run (q85.run i)))) q137 (@Rep.reidx _ q36 _ e _ (@Rep.reidx _ q36 _ e _ (@Rep.reidx _ q36 _ e q34 q35 q47) q58) q85) :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _
                       (Transfer.doneClose _ _ q134) _ q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q61 (fixed Prop)) _ q87 _ (fun (i : ShelfModel.Sample) => fun (v : (Production.frame (q2 (q20.run (q33.run
                       (q47.run (q58.run (q85.run i))))))).K.V) => @Not (@Membership.mem I (Set I) _ ({j}ᶜ) (Function.invFun (DFunLike.coe (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))).toScenery (q80
                       ⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q21 (q33.run (q47.run (q58.run (q85.run i))))⟩, q34 (q47.run (q58.run
                       (q85.run i)))⟩)) ∘ q34 (q47.run (q58.run (q85.run i)))) v))) q91 q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar)
                       (Params.atlases (cfg z)) _ (Params.maps (cfg z)) _ (fun i => q48 (q58.run (q85.run i))) q137 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q48 q49 q58) q85) :); have q142 := (Transfer.Prog.models_push _ (fun ρ =>
                       Atlas.Chip (ρ.2 ρ.1.1.2)) (Params.chip (cfg z) p) _ ω.cell _ (fun i => q59 (q85.run i)) q141 (Rep.reidx q60 q85) :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@morse._proof_2 _ qi1 _ hp ω.cell) _ q142 :);
                       have q144 := (@Transfer.Prog.models_push q85.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q61 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                       (Arr q61 (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q61) (fixed Prop)) q87) q62 (fun (i : ShelfModel.Sample) =>
                       @Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (⟨⟨PUnit.unit, (Production.frame (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i))))))).K.V⟩, Prop⟩) (fun (v : (Production.frame (q2 (q20.run
                       (q33.run (q47.run (q58.run (q85.run i))))))).K.V) => @Not (@Membership.mem I (Set I) _ ({j}ᶜ) (Function.invFun (DFunLike.coe (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))).toScenery (q80
                       ⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q21 (q33.run (q47.run (q58.run (q85.run i))))⟩, q34 (q47.run (q58.run
                       (q85.run i)))⟩)) ∘ q34 (q47.run (q58.run (q85.run i)))) v)))) (fun i => DFunLike.coe (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))).toScenery (morse._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q20.run
                       (q33.run (q47.run (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q21 (q33.run (q47.run (q58.run (q85.run i))))⟩, q48 (q58.run (q85.run i))⟩, q59 (q85.run i)⟩)) (q59
                       (q85.run i)).v) q140 q143 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q61 (fixed Prop) q87 q62) _ q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _
                       (ieval q87 q62) _ (fun (i : ShelfModel.Sample) => @Not (@Membership.mem I (Set I) _ ({j}ᶜ) (Function.invFun (DFunLike.coe (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))).toScenery (q80
                       ⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q21 (q33.run (q47.run (q58.run (q85.run i))))⟩, q34 (q47.run (q58.run
                       (q85.run i)))⟩)) ∘ q34 (q47.run (q58.run (q85.run i)))) (DFunLike.coe (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))).toScenery (morse._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run
                       (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q21 (q33.run (q47.run (q58.run (q85.run i))))⟩, q48 (q58.run (q85.run i))⟩, q59 (q85.run i)⟩)) (q59 (q85.run i)).v))))
                       (@Transfer.Prog.models_empty q85.stage) q145 :); have q147 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q146 :); have q150 := (fun (q148 : ShelfModel.Sample) => q0 _ (q21 (q33.run (q47.run (q58.run
                       (q85.run q148))))) _ _ (q86 q148) :); (Transfer.doneBase q85.stage _ (Transfer.finish (q62 ∈ q87) _ q147 q150) :) :); (Transfer.dischargeProof _ _ _ k _ q84 q152 :) :); (Transfer.discharge _ _ (Params.chip
                       (base z).toParams p) _ _ q57 q153 :) :); (Transfer.discharge _ _ (Params.atlases (cfg z)) _ _ q46 q155 :) :); (Transfer.discharge _ _ q36 _ _ q32 q157 :) :); (Transfer.dischargeProof _ _ _ hp _ q19 q158 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q161 :)
                     exact Transfer.doneClose _ _ q163); clear p hp e seat_signal he cfit l W fwd m step ha hb hx hxw fa fb ω add pa pb eq k; intro capture p hp e capture capture k); simpa)
  · rw [z.cfg.prune_off k]
    apply Same.symm
    rw [Same,sub_zero]
    rw [eq] at k
    exact pb (by (suffices q0 : ∀ (capture : Production), ∀ {x40 : Nat.Primes}, ∀ (x41 : x40 ∈ capture.primes), ∀ {x42 : I → FinEmb capture.K x40}, ∀ (x43 : (p : Nat.Primes) → Atlas capture.toStationField p capture.dial.n capture.bar), ∀ (x44 : Atlas.Chip
                    (x43 x40)), (@Not (@Eq I (@Function.invFun I ((Production.frame capture).K.V) _ (DFunLike.coe (Scenery.emb capture.toScenery (seatTag._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x40⟩, x41⟩, x42⟩)) ∘ x42) (DFunLike.coe
                    (Scenery.emb capture.toScenery (morse._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x40⟩, x41⟩, x43⟩, x44⟩)) x44.v)) j)) → @Not (@Membership.mem I (Set I) _ ({j}) (@Function.invFun I ((Production.frame capture).K.V) _
                    (DFunLike.coe (Scenery.emb capture.toScenery (seatTag._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x40⟩, x41⟩, x42⟩)) ∘ x42) (DFunLike.coe (Scenery.emb capture.toScenery (morse._proof_1
                    ⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x40⟩, x41⟩, x43⟩, x44⟩)) x44.v))) from (by
                     rename_i qi1 _ qi2 _ _
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := fixed Production
                     let q5 := z.p
                     let q8 := GermKit.U.standard Type
                     let q10 := sceneOf q5
                     let q13 := fixed Scenery
                     let q16 := (cfg z).toSettings
                     let q25 := fixed StationField
                     let q26 := (cfg z).k
                     let q30 := NF.fin q26 p
                     let q36 := Arr (fixed I) q30
                     let q61 := Input.loc (feed z)
                     let q62 := morse z hp ω.cell
                     have q63 := @ieval._proof_1 q61 (fixed I) (seatTag z hp e) q62
                     have q64 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
                     let q76 := Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q5) p
                     have q80 := @seatTag._proof_1 I
                     let q87 := m {j}
                     have q134 := fun (q92 : ShelfModel.Stage) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q92) (@Transfer.tr_std q92 Type Nat.Primes) :);
                       have q132 := (fun (q93 : ShelfModel.Sample → Production) (q94 : Rep q92 q5 q93) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q13 _ q10 _ (fun i => (q93 i).toScenery) (@Transfer.Prog.models_empty q92)
                       (@Transfer.Prog.rep_read q92 _ _ _ _ q13 (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push q92 (PUnit.{1}) _ q4 _ q5 _ q93 (@Transfer.Prog.models_empty q92) q94)) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _
                       (snapshot._proof_7 q10) _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q16.primes _ (fun i => (q93 i).primes) q97 q99 :); have q130 := (fun
                       (q95 : ShelfModel.Sample → Nat.Primes) (q96 : Rep q92 p q95) => have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q95 q100 q96 :); have q102 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                       ρ.2 ∈ ρ.1.2) _ _ q101 :); have q129 := (fun (q103 : Reidx q92) (q104 : ∀ (i : ShelfModel.Sample), q95 (q103.run i) ∈ (q93 (q103.run i)).primes) => have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
                       (fixed I) _ (fun i => I) (@Transfer.Prog.models_empty q103.stage) (@Transfer.tr_std q103.stage Type I) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q13 _ q10 _ (fun i => (q93
                       (q103.run i)).toScenery) (@Transfer.Prog.models_empty q103.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q13 (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
                       (@Transfer.Prog.models_empty q103.stage) (@Rep.reidx q92 q4 _ _ q93 q94 q103))) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q10) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
                       StationField) q25 _ q26 _ (fun i => (q93 (q103.run i)).toStationField) (@Transfer.Prog.models_empty q103.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _
                       (fun i => q95 (q103.run i)) q108 (Rep.reidx q96 q103) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q30 _
                       (fun i => FinEmb (q93 (q103.run i)).K (q95 (q103.run i))) q105 q110 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q111 :); have q128 := (fun (q113 : Reidx q103.stage)
                       (q114 : (i : ShelfModel.Sample) → I → FinEmb (q93 (q103.run (q113.run i))).K (q95 (q103.run (q113.run i)))) (q115 : Rep q113.stage e q114) => have q117 := (fun (q116 : ShelfModel.Sample) => q104 (q113.run q116) :);
                       have q118 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q93 (q103.run (q113.run i))) (@Transfer.Prog.models_empty q113.stage) (Rep.reidx (Rep.reidx q94 q103) q113) :);
                       have q119 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q95 (q103.run (q113.run i))) q118 (Rep.reidx (Rep.reidx q96 q103) q113) :);
                       have q120 := (@Transfer.Prog.models_assumeProof q113.stage ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => ρ.2 ∈ ρ.1.2.primes) (Settings.Has q16 p) q76 hp (fun i => ⟨⟨PUnit.unit, q93 (q103.run
                       (q113.run i))⟩, q95 (q103.run (q113.run i))⟩) q117 q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.1.2.K ρ.1.2) q36 _ e _ q114 q120 q115 :); have q122 := (Transfer.Prog.models_push _
                       (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q93 (q103.run (q113.run i)))) (@Transfer.Prog.models_empty q113.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q64 _
                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q113.stage) (Rep.reidx (Rep.reidx q94 q103) q113))) :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q122 :);
                       have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q61 _ (fun i => (Production.frame (q93 (q103.run (q113.run i)))).K.V) (@Transfer.Prog.models_empty q113.stage) q123 :);
                       have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed Prop) _ (fun i => Prop) q124 (@Transfer.tr_std q113.stage Type Prop) :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ =>
                       ρ.1.2 → ρ.2) _ _ q125 :); have q127 := (@Transfer.Prog.fits q113.stage ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × (I → FinEmb ρ.1.1.2.K ρ.1.2)) (fun ρ =>
                       (Production.frame ρ.1.1.1.2).K.V → Prop) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × (I → FinEmb ρ.1.1.2.K ρ.1.2)) => fun (v : (Production.frame ρ.1.1.1.2).K.V) =>
                       @Not (@Membership.mem I (Set I) _ ({j}) (Function.invFun (DFunLike.coe (Scenery.emb ρ.1.1.1.2.toScenery (q80 ⟨⟨⟨⟨PUnit.unit, ρ.1.1.1.2⟩, ρ.1.1.2⟩, ρ.1.2⟩, ρ.2⟩)) ∘ ρ.2) v)))
                       (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) =>
                       I → FinEmb ρ.1.1.2.K ρ.1.2) q36 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) => ρ.2 ∈ ρ.1.2.primes)
                       (Settings.Has q16 p) q76 hp) e) (Mask z) (fun i => ⟨⟨⟨⟨PUnit.unit, q93 (q103.run (q113.run i))⟩, q95 (q103.run (q113.run i))⟩, q104 (q113.run i)⟩, q114 i⟩) q121 q126 :); (Transfer.doneBase q113.stage _ q127 :) :);
                       (Transfer.discharge _ _ q36 _ _ q112 q128 :) :); (Transfer.dischargeProof _ _ _ hp _ q102 q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type Nat.Primes) q130 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 (Type 2) Production) q132 :)
                     have q164 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Nat.Primes) :);
                       have q162 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q5 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                       have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5) _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q13 _ q10 _ (fun i => (q2 i).toScenery)
                       (@Transfer.Prog.models_empty q1) q12 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q10) _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q16.primes _
                       (fun i => (q2 i).primes) q9 q15 :); have q160 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q6 q17 q7 :);
                       have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q18 :); have q159 := (fun (q20 : Reidx q1) (q21 : ∀ (i : ShelfModel.Sample), q6 (q20.run i) ∈ (q2 (q20.run i)).primes) =>
                       have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed I) _ (fun i => I) (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage Type I) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                       Scenery) q13 _ q10 _ (fun i => (q2 (q20.run i)).toScenery) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q13 (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
                       (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q20))) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q10) _ q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                       StationField) q25 _ q26 _ (fun i => (q2 (q20.run i)).toStationField) (@Transfer.Prog.models_empty q20.stage) q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q6
                       (q20.run i)) q27 (Rep.reidx q7 q20) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q30 _ (fun i => FinEmb (q2
                       (q20.run i)).K (q6 (q20.run i))) q22 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q158 := (fun (q33 : Reidx q20.stage) (q34 : (i : ShelfModel.Sample) → I → FinEmb (q2
                       (q20.run (q33.run i))).K (q6 (q20.run (q33.run i)))) (q35 : Rep q33.stage e q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ (fun i => q2 (q20.run (q33.run i)))
                       (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q3 q20) q33) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                       Scenery) q13 _ q10 _ (fun i => (q2 (q20.run (q33.run i))).toScenery) (@Transfer.Prog.models_empty q33.stage) q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q10) _ q39 :);
                       have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) q25 _ ((cfg z).k) _ (fun i => (q2 (q20.run (q33.run i))).toStationField) (@Transfer.Prog.models_empty q33.stage) q40 :);
                       have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q10) _ q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => (q2 (q20.run (q33.run i))).dial.n) q41 q42 :);
                       have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q10) _ q39 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q16.bar _ (fun i => (q2 (q20.run (q33.run i))).bar) q43 q44 :);
                       have q46 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q45 :); have q156 := (fun (q47 : Reidx q33.stage) (q48 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2
                       (q20.run (q33.run (q47.run i)))).toStationField p (q2 (q20.run (q33.run (q47.run i)))).dial.n (q2 (q20.run (q33.run (q47.run i)))).bar) (q49 : Rep q47.stage (Params.maps (cfg z)) q48) =>
                       have q50 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q13 _ q10 _ (fun i => (q2 (q20.run (q33.run (q47.run i)))).toScenery) (@Transfer.Prog.models_empty q47.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q13
                       (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q47.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q20) q33) q47))) :);
                       have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q10) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => StationField) q25 _ ((base z).k) _ (fun i => (q2 (q20.run (q33.run
                       (q47.run i)))).toStationField) (@Transfer.Prog.models_empty q47.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q20.run (q33.run (q47.run i)))) q52 (Rep.reidx
                       (Rep.reidx (Rep.reidx q7 q20) q33) q47) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((base z).n) _ (fun i => (q2 (q20.run (q33.run (q47.run i)))).dial.n) q53
                       (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q10) _ q50) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((base z).bar) _ (fun i => (q2 (q20.run (q33.run (q47.run i)))).bar) q54
                       (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q10) _ q50) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Params.atlases (base z).toParams) _
                       (Params.maps (base z).toParams) _ q48 q55 q49 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q56 :); have q154 := (fun (q58 : Reidx q47.stage)
                       (q59 : (i : ShelfModel.Sample) → Atlas.Chip (q48 (q58.run i) (q6 (q20.run (q33.run (q47.run (q58.run i))))))) (q60 : Rep q58.stage ω.cell q59) => have q65 := (Transfer.Prog.rep_read _ _ _ _ _ q64 _
                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q20) q33) q47) q58)) :);
                       have q66 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q20.run (q33.run (q47.run (q58.run i)))))) (@Transfer.Prog.models_empty q58.stage) q65 :);
                       have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q61 _ (fun i => (Production.frame (q2 (q20.run (q33.run (q47.run
                       (q58.run i)))))).K.V) (@Transfer.Prog.models_empty q58.stage) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed I) _ (fun i => I) q68 (@Transfer.tr_std q58.stage Type I) :); have q71 := (fun
                       (q70 : ShelfModel.Sample) => q21 (q33.run (q47.run (q58.run q70))) :); have q72 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q20) q33) q47) q58 :); have q73 := (Rep.reidx (Rep.reidx (Rep.reidx
                       (Rep.reidx q3 q20) q33) q47) q58 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q20.run (q33.run (q47.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q73 :);
                       have q75 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q20.run (q33.run (q47.run (q58.run i))))) q74 q72 :); have q77 := (@Transfer.Prog.models_assumeProof q58.stage
                       ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => ρ.2 ∈ ρ.1.2.primes) (Settings.Has q16 p) q76 hp (fun i => ⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run i))))⟩, q6 (q20.run (q33.run (q47.run
                       (q58.run i))))⟩) q71 q75 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.1.2.K ρ.1.2) q36 _ e _ (fun i => q34 (q47.run (q58.run i))) q77 (@Rep.reidx _ q36 _ e _
                       (@Rep.reidx _ q36 _ e q34 q35 q47) q58) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@seatTag._proof_2 _ _ hp _ qi2 e) _ q78 :); have q81 := (@Transfer.Prog.models_push q58.stage
                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q61 (fixed I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                       Type) q8 Transfer.Prog.empty q61) (fixed I)) (seatTag z hp e) (fun i => ⟨⟨PUnit.unit, (Production.frame (q2 (q20.run (q33.run (q47.run (q58.run i)))))).K.V⟩, I⟩) (fun i => Function.invFun (DFunLike.coe (Scenery.emb
                       (q2 (q20.run (q33.run (q47.run (q58.run i))))).toScenery (q80 ⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run i))))⟩, q6 (q20.run (q33.run (q47.run (q58.run i))))⟩, q21 (q33.run (q47.run (q58.run i)))⟩, q34
                       (q47.run (q58.run i))⟩)) ∘ q34 (q47.run (q58.run i)))) q69 q79 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@morse._proof_2 _ qi1 _ hp ω.cell) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q59
                       (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q77 (@Rep.reidx _ _ _ _ q48 q49 q58)) q60) :); have q83 := (@Transfer.Prog.models_push q58.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
                       ρ.1.1.2) q61 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q61 (fixed I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                       Type) q8 Transfer.Prog.empty q61) (fixed I)) (seatTag z hp e)) q62 (fun i => ⟨⟨⟨PUnit.unit, (Production.frame (q2 (q20.run (q33.run (q47.run (q58.run i)))))).K.V⟩, I⟩, Function.invFun (DFunLike.coe (Scenery.emb (q2
                       (q20.run (q33.run (q47.run (q58.run i))))).toScenery (q80 ⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run i))))⟩, q6 (q20.run (q33.run (q47.run (q58.run i))))⟩, q21 (q33.run (q47.run (q58.run i)))⟩, q34
                       (q47.run (q58.run i))⟩)) ∘ q34 (q47.run (q58.run i)))⟩) (fun i => DFunLike.coe (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run i))))).toScenery (morse._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run
                       (q58.run i))))⟩, q6 (q20.run (q33.run (q47.run (q58.run i))))⟩, q21 (q33.run (q47.run (q58.run i)))⟩, q48 (q58.run i)⟩, q59 i⟩)) (q59 i).v) q81 q82 :); have q84 := (Transfer.tr_eq _ _ (ieval
                       (seatTag z hp e) q62) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q83) (@Transfer.tr_std q58.stage I j) :); have q152 := (fun (q85 : Reidx q58.stage) (q86 : ∀ (i : ShelfModel.Sample), ¬Function.invFun (DFunLike.coe
                       (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))).toScenery (q80 ⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run
                       (q85.run i)))))⟩, q21 (q33.run (q47.run (q58.run (q85.run i))))⟩, q34 (q47.run (q58.run (q85.run i)))⟩)) ∘ q34 (q47.run (q58.run (q85.run i)))) (DFunLike.coe (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run
                       (q85.run i)))))).toScenery (morse._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q21 (q33.run (q47.run (q58.run
                       (q85.run i))))⟩, q48 (q58.run (q85.run i))⟩, q59 (q85.run i)⟩)) (q59 (q85.run i)).v) = j) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2
                       (q20.run (q33.run (q47.run (q58.run (q85.run i))))))) (@Transfer.Prog.models_empty q85.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q64 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                       (@Transfer.Prog.models_empty q85.stage) (@Rep.reidx _ q4 _ _ _ q73 q85))) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
                       Type) q8 _ q61 _ (fun i => (Production.frame (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i))))))).K.V) (@Transfer.Prog.models_empty q85.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
                       (fixed Prop) _ (fun i => Prop) q90 (@Transfer.tr_std q85.stage Type Prop) :); have q136 := (fun (q135 : ShelfModel.Sample) => q21 (q33.run (q47.run (q58.run (q85.run q135)))) :);
                       have q137 := (@Transfer.Prog.models_assumeProof q85.stage ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => ρ.2 ∈ ρ.1.2.primes) (Settings.Has q16 p) q76 hp (fun i => ⟨⟨PUnit.unit, q2 (q20.run (q33.run
                       (q47.run (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩) q136 (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                       (@Transfer.Prog.models_empty q85.stage) (@Rep.reidx _ q4 _ _ _ q73 q85)) (@Rep.reidx _ _ _ p _ q72 q85)) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.1.2.K ρ.1.2) q36 _ e _ (fun i => q34
                       (q47.run (q58.run (q85.run i)))) q137 (@Rep.reidx _ q36 _ e _ (@Rep.reidx _ q36 _ e _ (@Rep.reidx _ q36 _ e q34 q35 q47) q58) q85) :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _
                       (Transfer.doneClose _ _ q134) _ q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q61 (fixed Prop)) _ q87 _ (fun (i : ShelfModel.Sample) => fun (v : (Production.frame (q2 (q20.run (q33.run
                       (q47.run (q58.run (q85.run i))))))).K.V) => @Not (@Membership.mem I (Set I) _ ({j}) (Function.invFun (DFunLike.coe (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))).toScenery (q80
                       ⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q21 (q33.run (q47.run (q58.run (q85.run i))))⟩, q34 (q47.run (q58.run
                       (q85.run i)))⟩)) ∘ q34 (q47.run (q58.run (q85.run i)))) v))) q91 q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar)
                       (Params.atlases (cfg z)) _ (Params.maps (cfg z)) _ (fun i => q48 (q58.run (q85.run i))) q137 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q48 q49 q58) q85) :); have q142 := (Transfer.Prog.models_push _ (fun ρ =>
                       Atlas.Chip (ρ.2 ρ.1.1.2)) (Params.chip (cfg z) p) _ ω.cell _ (fun i => q59 (q85.run i)) q141 (Rep.reidx q60 q85) :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@morse._proof_2 _ qi1 _ hp ω.cell) _ q142 :);
                       have q144 := (@Transfer.Prog.models_push q85.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q61 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                       (Arr q61 (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q61) (fixed Prop)) q87) q62 (fun (i : ShelfModel.Sample) =>
                       @Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (⟨⟨PUnit.unit, (Production.frame (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i))))))).K.V⟩, Prop⟩) (fun (v : (Production.frame (q2 (q20.run
                       (q33.run (q47.run (q58.run (q85.run i))))))).K.V) => @Not (@Membership.mem I (Set I) _ ({j}) (Function.invFun (DFunLike.coe (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))).toScenery (q80
                       ⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q21 (q33.run (q47.run (q58.run (q85.run i))))⟩, q34 (q47.run (q58.run
                       (q85.run i)))⟩)) ∘ q34 (q47.run (q58.run (q85.run i)))) v)))) (fun i => DFunLike.coe (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))).toScenery (morse._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q20.run
                       (q33.run (q47.run (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q21 (q33.run (q47.run (q58.run (q85.run i))))⟩, q48 (q58.run (q85.run i))⟩, q59 (q85.run i)⟩)) (q59
                       (q85.run i)).v) q140 q143 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q61 (fixed Prop) q87 q62) _ q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _
                       (ieval q87 q62) _ (fun (i : ShelfModel.Sample) => @Not (@Membership.mem I (Set I) _ ({j}) (Function.invFun (DFunLike.coe (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))).toScenery (q80
                       ⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q21 (q33.run (q47.run (q58.run (q85.run i))))⟩, q34 (q47.run (q58.run
                       (q85.run i)))⟩)) ∘ q34 (q47.run (q58.run (q85.run i)))) (DFunLike.coe (Scenery.emb (q2 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))).toScenery (morse._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q33.run (q47.run
                       (q58.run (q85.run i)))))⟩, q6 (q20.run (q33.run (q47.run (q58.run (q85.run i)))))⟩, q21 (q33.run (q47.run (q58.run (q85.run i))))⟩, q48 (q58.run (q85.run i))⟩, q59 (q85.run i)⟩)) (q59 (q85.run i)).v))))
                       (@Transfer.Prog.models_empty q85.stage) q145 :); have q147 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q146 :); have q150 := (fun (q148 : ShelfModel.Sample) => q0 _ (q21 (q33.run (q47.run (q58.run
                       (q85.run q148))))) _ _ (q86 q148) :); (Transfer.doneBase q85.stage _ (Transfer.finish (q62 ∈ q87) _ q147 q150) :) :); (Transfer.dischargeProof _ _ _ k _ (Transfer.tr_not _ _ q84) q152 :) :); (Transfer.discharge _ _
                       (Params.chip (base z).toParams p) _ _ q57 q154 :) :); (Transfer.discharge _ _ (Params.atlases (cfg z)) _ _ q46 q156 :) :); (Transfer.discharge _ _ q36 _ _ q32 q158 :) :);
                       (Transfer.dischargeProof _ _ _ hp _ q19 q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q160 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q162 :)
                     exact Transfer.doneClose _ _ q164); clear p hp e seat_signal he cfit l W fwd m step ha hb hx hxw fa fb ω add pa pb eq k; intro capture p hp e capture capture k); simpa)

end Run
end OAI.NumberTheory.EllipticRank.Casting
