-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Plant
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Run

/-!
# Numbering the retained seats
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
set_option synthInstance.maxSize 4096
open scoped Performance

open NumberField
open scoped Classical

lemma Scenery.mass_tag {I : Type} [Fintype I] [Nonempty I] (s : Scenery)
    {p} (hp : p ∈ s.primes) (e : I → FinEmb s.K p) (he : Function.Bijective e) (i) :
    (∑ _v ∈ (s.group p).filter
      (fun v => Function.invFun (s.emb hp ∘ e) v = i), DeskTheory.wt s.K) * Fintype.card I = 1 := by
  have h := Function.leftInverse_invFun ((s.emb hp).injective.comp he.1)
  have ha (i) : Function.invFun (s.emb hp ∘ e) (s.emb hp (e i)) = i := h i
  have ha' : (s.group p).filter
      (fun v => Function.invFun (s.emb hp ∘ e) v = i) = {s.emb hp (e i)} := by
    ext v
    simp only [s.group_eq hp, Finset.mem_filter, Finset.mem_map, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨w,_,rfl⟩,eq⟩
      obtain ⟨j,rfl⟩ := he.2 w
      rw [ha] at eq; rw [eq]
    · rintro rfl
      exact ⟨⟨_, Finset.mem_univ _, rfl⟩,ha _⟩
  rw [ha',Finset.sum_singleton,Fintype.card_of_bijective he]
  simp [DeskTheory.wt, FinEmb, Embeddings.card, Module.finrank_pos.ne']

namespace Run

set_option allowUnsafeReducibility true in
attribute [local reducible] snapshot sceneOf

variable (z : Run) {p : HPrime} (hp : z.cfg.Has p)
    {I : Type} [Nonempty I] (e : fixed I ⟶ᵢ z.cfg.k.fin p)

def seatTag : z.feed.loc ⟶ᵢ fixed I :=
  Transfer.Prog.read ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes }) × (I → FinEmb (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2))) (fun
    (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes }) × (I → FinEmb (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2))) => (Production.frame
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)).K.V → I) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes }) × (I → FinEmb (delta% (delta% (delta% ρ.1).1).2).K
    (delta% (delta% ρ.1).2))) => Function.invFun (DFunLike.coe (Scenery.emb (delta% (delta% (delta% (delta% ρ.1).1).1).2).toScenery (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ =>
         ρ.2 ∈ ρ.1.2.primes) hpb0.fst))) : ∀ (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes }) × (I → FinEmb (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2))), (delta% (delta% (delta% ρ.1).1).2) ∈ (delta% (delta% (delta% (delta% ρ.1).1).1).2).primes) ρ)) ∘ (delta% ρ.2))) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes }) => I → FinEmb (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (Arr (fixed I) (NF.fin (cfg z).k p)) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes) (Settings.Has (cfg z).toSettings p) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) p) hp) e) (Arr (Input.loc (feed z)) (fixed I)) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q7 := sceneOf z.p
       let q20 := (cfg z).k
       let q29 := Arr (fixed I) (NF.fin q20 p)
       have q36 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
       have q50 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Nat.Primes) :);
         have q48 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q7 _ (fun i => (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q9 :);
         have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q7) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ ((cfg z).primes) _ (fun i => (q2 i).primes) q6 q11 :);
         have q46 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q4 q12 q5 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
         ρ.2 ∈ ρ.1.2) _ _ q13 :); have q45 := (fun (q15 : Reidx q1) (q16 : ∀ (i : ShelfModel.Sample), q4 (q15.run i) ∈ (q2 (q15.run i)).primes) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (fixed I) _ (fun i => I) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage Type I) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q7 _ (fun i => (q2 (q15.run i)).toScenery)
         (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage)
         (@Rep.reidx q1 _ _ _ q2 q3 q15))) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q7) _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q20 _ (fun i => (q2
         (q15.run i)).toStationField) (@Transfer.Prog.models_empty q15.stage) q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q4 (q15.run i)) q21 (Rep.reidx q5 q15) :);
         have q23 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.fin q20 p) _ (fun i => FinEmb (q2 (q15.run i)).K (q4
         (q15.run i))) q17 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q44 := (fun (q26 : Reidx q15.stage) (q27 : (i : ShelfModel.Sample) → I → FinEmb (q2 (q15.run (q26.run i))).K (q4 (q15.run
         (q26.run i)))) (q28 : Rep q26.stage e q27) => have q31 := (fun (q30 : ShelfModel.Sample) => q16 (q26.run q30) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q15.run
         (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q15) q26) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q26.run i))) q32 (Rep.reidx
         (Rep.reidx q5 q15) q26) :); have q34 := (@Transfer.Prog.models_assumeProof q26.stage ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => ρ.2 ∈ ρ.1.2.primes) (Settings.Has (cfg z).toSettings p) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Production) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) p) hp (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q26.run i))⟩, q4 (q15.run
         (q26.run i))⟩) q31 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.1.2.K ρ.1.2) q29 _ e _ q27 q34 q28 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ q36 _ (@Transfer.Prog.models_push _
         (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q15) q26)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2
         (q15.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (Input.loc (feed z)) _ (fun i => (Production.frame (q2 (q15.run (q26.run i)))).K.V) (@Transfer.Prog.models_empty q26.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed I) _
         (fun i => I) q40 (@Transfer.tr_std q26.stage Type I) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q43 := (@Transfer.Prog.fits q26.stage
         ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × (I → FinEmb ρ.1.1.2.K ρ.1.2)) (fun ρ => (Production.frame ρ.1.1.1.2).K.V → I) (fun ρ => Function.invFun (DFunLike.coe
         (Scenery.emb ρ.1.1.1.2.toScenery ρ.1.2) ∘ ρ.2)) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes } (fun
         (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) => I → FinEmb ρ.1.1.2.K ρ.1.2) q29 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun
         (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) => ρ.2 ∈ ρ.1.2.primes) (Settings.Has (cfg z).toSettings p) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) hPrimes
         (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) p) hp) e) (Arr (Input.loc (feed z)) (fixed I)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q26.run i))⟩, q4 (q15.run
         (q26.run i))⟩, q16 (q26.run i)⟩, q27 i⟩) q35 q42 :); (Transfer.doneBase q26.stage _ q43 :) :); (Transfer.discharge _ _ q29 _ _ q25 q44 :) :); (Transfer.dischargeProof _ _ _ hp _ q14 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type Nat.Primes) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q48 :)
       exact Transfer.doneClose _ _ q50))

lemma seatTag_admit [Fintype I] (he : (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × (I → FinEmb (delta% (delta% ρ.1).2).K (delta% ρ.2))) (fun ρ => Function.Bijective (delta% ρ.2)) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => I → FinEmb (delta% (delta% ρ.1).2).K (delta% ρ.2)) (Arr (fixed I) (NF.fin (cfg z).k p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Nat.Primes) hPrimes
  (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) p) e))) :
    Plant.Admits (z.label z.v p) (z.seatTag hp e) := by
  (suffices q0 : ∀ (P : Production), ∀ {x10 : Nat.Primes}, ∀ (x11 : x10 ∈ P.primes), ∀ (x12 : I → FinEmb P.K x10), (Function.Bijective x12) → ∀ (i : I), @Eq ℝ (@HMul.hMul ℝ ℝ ℝ _ (@Finset.sum ((Production.frame P).K.V) ℝ _ (@Finset.filter
     ((Production.frame P).K.V) (fun (v : (Production.frame P).K.V) => @Eq I (@Function.invFun I ((Production.frame P).K.V) _ (DFunLike.coe (Scenery.emb P.toScenery (seatTag._proof_1 ⟨⟨⟨⟨PUnit.unit, P⟩, x10⟩, x11⟩, x12⟩)) ∘ x12) v) i) _
     ((Production.frame P).group x10)) (fun v => (Production.frame P).K.wt v)) (Nat.cast (Fintype.card I))) 1 from (by
      rename_i qi1 qi2
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q10 := GermKit.U.standard Type
      let q12 := sceneOf q5.p
      let q17 := (cfg z).toSettings
      let q26 := (cfg z).k
      let q30 := NF.fin q26 p
      let q36 := Arr (fixed I) q30
      let q73 := Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q5.p) p
      have q88 := fun (q45 : ShelfModel.Stage) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q45) (@Transfer.tr_std q45 Type Nat.Primes) :); have q86 := (fun
        (q46 : ShelfModel.Sample → Production) (q47 : Rep q45 q5.p q46) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q12 _ (fun i => (q46 i).toScenery) (@Transfer.Prog.models_empty q45)
        (@Transfer.Prog.rep_read q45 _ _ _ _ _ (sceneOf._proof_1 q5.p) _ (@Transfer.Prog.models_push q45 (PUnit.{1}) _ q4 _ _ _ q46 (@Transfer.Prog.models_empty q45) q47)) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
        (snapshot._proof_7 q12) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q17.primes _ (fun i => (q46 i).primes) q50 q52 :); have q84 := (fun (q48 : ShelfModel.Sample → Nat.Primes)
        (q49 : Rep q45 p q48) => have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q48 q53 q49 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q54 :); have q83 := (fun (q56 : Reidx q45)
        (q57 : ∀ (i : ShelfModel.Sample), q48 (q56.run i) ∈ (q46 (q56.run i)).primes) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (fixed I) _ (fun i => I) (@Transfer.Prog.models_empty q56.stage)
        (@Transfer.tr_std q56.stage Type I) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q12 _ (fun i => (q46 (q56.run i)).toScenery) (@Transfer.Prog.models_empty q56.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 q5.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx q45 q4 _ _ q46 q47 q56))) :);
        have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q12) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q26 _ (fun i => (q46 (q56.run i)).toStationField)
        (@Transfer.Prog.models_empty q56.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q48 (q56.run i)) q61 (Rep.reidx q49 q56) :); have q63 := (Transfer.Prog.rep_readType _
        (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q30 _ (fun i => FinEmb (q46 (q56.run i)).K (q48 (q56.run i))) q58 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q64 :); have q82 := (fun (q66 : Reidx q56.stage) (q67 : (i : ShelfModel.Sample) → I → FinEmb (q46 (q56.run (q66.run i))).K (q48 (q56.run (q66.run i)))) (q68 : Rep q66.stage e q67) => have q70 := (fun
        (q69 : ShelfModel.Sample) => q57 (q66.run q69) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q46 (q56.run (q66.run i))) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx
        (Rep.reidx q47 q56) q66) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q48 (q56.run (q66.run i))) q71 (Rep.reidx (Rep.reidx q49 q56) q66) :);
        have q74 := (@Transfer.Prog.models_assumeProof q66.stage ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => ρ.2 ∈ ρ.1.2.primes) (Settings.Has q17 p) q73 hp (fun i => ⟨⟨PUnit.unit, q46 (q56.run (q66.run i))⟩, q48 (q56.run
        (q66.run i))⟩) q70 q72 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.1.2.K ρ.1.2) q36 _ e _ q67 q74 q68 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
        Production.frame (q46 (q56.run (q66.run i)))) (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q66.stage) (Rep.reidx (Rep.reidx q47 q56) q66))) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (Input.loc
        (feed z)) _ (fun i => (Production.frame (q46 (q56.run (q66.run i)))).K.V) (@Transfer.Prog.models_empty q66.stage) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (fixed I) _ (fun i => I) q78
        (@Transfer.tr_std q66.stage Type I) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q81 := (@Transfer.Prog.fits q66.stage
        ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × (I → FinEmb ρ.1.1.2.K ρ.1.2)) (fun ρ => (Production.frame ρ.1.1.1.2).K.V → I) (fun ρ => Function.invFun (DFunLike.coe
        (Scenery.emb ρ.1.1.1.2.toScenery ρ.1.2) ∘ ρ.2)) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes } (fun
        (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) => I → FinEmb ρ.1.1.2.K ρ.1.2) q36 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun
        (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) => ρ.2 ∈ ρ.1.2.primes) (Settings.Has q17 p) q73 hp) e) (Arr (Input.loc (feed z)) (fixed I)) (fun i => ⟨⟨⟨⟨PUnit.unit, q46 (q56.run (q66.run i))⟩, q48 (q56.run (q66.run i))⟩, q57
        (q66.run i)⟩, q67 i⟩) q75 q80 :); (Transfer.doneBase q66.stage _ q81 :) :); (Transfer.discharge _ _ q36 _ _ q65 q82 :) :); (Transfer.dischargeProof _ _ _ hp _ q55 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q45 Type Nat.Primes) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 (Type 2) Production) q86 :)
      have q111 := fun (q1 : ShelfModel.Stage) => have q109 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q5.p q2) => have q107 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std q6.stage Type Nat.Primes) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ q5.p _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5.p) _ q13 :); have q15 := (Transfer.Prog.models_push _
        (fun ρ => Scenery) (fixed Scenery) _ q12 _ (fun i => (q2 (q6.run i)).toScenery) (@Transfer.Prog.models_empty q6.stage) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q12) _ q15 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q17.primes _ (fun i => (q2 (q6.run i)).primes) q11 q16 :); have q105 := (fun (q8 : ShelfModel.Sample → Nat.Primes) (q9 : Rep q6.stage p q8) =>
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q8 q18 q9 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q19 :); have q104 := (fun (q21 : Reidx q6.stage)
        (q22 : ∀ (i : ShelfModel.Sample), q8 (q21.run i) ∈ (q2 (q6.run (q21.run i))).primes) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (fixed I) _ (fun i => I) (@Transfer.Prog.models_empty q21.stage)
        (@Transfer.tr_std q21.stage Type I) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q12 _ (fun i => (q2 (q6.run (q21.run i))).toScenery) (@Transfer.Prog.models_empty q21.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 q5.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q3 q6) q21))) :);
        have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q12) _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q26 _ (fun i => (q2 (q6.run (q21.run i))).toStationField)
        (@Transfer.Prog.models_empty q21.stage) q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q8 (q21.run i)) q27 (Rep.reidx q9 q21) :); have q29 := (Transfer.Prog.rep_readType _
        (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q30 _ (fun i => FinEmb (q2 (q6.run (q21.run i))).K (q8 (q21.run i))) q23 q29 :); have q32 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q103 := (fun (q33 : Reidx q21.stage) (q34 : (i : ShelfModel.Sample) → I → FinEmb (q2 (q6.run (q21.run (q33.run i)))).K (q8 (q21.run (q33.run i)))) (q35 : Rep q33.stage e q34) =>
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run (q21.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q21) q33) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q8 (q21.run (q33.run i))) q37 (Rep.reidx (Rep.reidx q9 q21) q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        I → FinEmb ρ.1.2.K ρ.2) q36 _ e _ q34 q38 q35 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => Function.Bijective ρ.2) _ _ q39 :); have q102 := (fun (q41 : Reidx q33.stage) (q42 : ∀ (i : ShelfModel.Sample), Function.Bijective
        (q34 (q41.run i))) => have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q41.stage)
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q21) q33) q41)) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q6.run
        (q21.run (q33.run (q41.run i)))))) (@Transfer.Prog.models_empty q41.stage) q43 :); have q90 := (fun (q89 : ShelfModel.Sample) => q22 (q33.run (q41.run q89)) :); have q91 := (@Transfer.Prog.models_assumeProof q41.stage
        ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => ρ.2 ∈ ρ.1.2.primes) (Settings.Has q17 p) q73 hp (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q21.run (q33.run (q41.run i))))⟩, q8 (q21.run (q33.run (q41.run i)))⟩) q90
        (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q21) q33) q41))
        (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q9 q21) q33) q41)) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.1.2.K ρ.1.2) q36 _ e _ (fun i => q34 (q41.run i)) q91 (@Rep.reidx _ q36 _ e q34 q35 q41) :);
        have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q88) _ q92 :); have q94 := (@Transfer.Prog.models_push q41.stage ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V → I) (Arr (Input.loc (Playhouse.input q5 z.v))
        (fixed I)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (Playhouse.input q5 z.v).f) (seatTag z hp e) (fun i => ⟨PUnit.unit, Production.frame (q2 (q6.run (q21.run (q33.run (q41.run i)))))⟩) (fun
        (i : ShelfModel.Sample) => Function.invFun (Function.comp (β := FinEmb (q2 (q6.run (q21.run (q33.run (q41.run i))))).K (q8 (q21.run (q33.run (q41.run i))))) (DFunLike.coe (F := FinEmb (q2 (q6.run (q21.run (q33.run (q41.run i))))).K
        (q8 (q21.run (q33.run (q41.run i)))) ↪ ↥(Scenery.retain (q2 (q6.run (q21.run (q33.run (q41.run i))))).toScenery)) (β := fun (x : FinEmb (q2 (q6.run (q21.run (q33.run (q41.run i))))).K (q8 (q21.run (q33.run (q41.run i))))) =>
        ↥(Scenery.retain (q2 (q6.run (q21.run (q33.run (q41.run i))))).toScenery)) (Scenery.emb (q2 (q6.run (q21.run (q33.run (q41.run i))))).toScenery (Sigma.mk (β := fun
        (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) => I → FinEmb (Production.toProgram ρ.1.1.2).K ρ.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes)
        (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (q2 (q6.run (q21.run (q33.run (q41.run i)))))) (q8 (q21.run (q33.run (q41.run i)))), q22 (q33.run (q41.run i))⟩ (q34 (q41.run i))).1.2)) (q34 (q41.run i)))) q44 q93 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q8 (q21.run (q33.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q9 q21) q33) q41) :);
        have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.label._proof_1 q5 z.v p) _ q95 :); have q97 := (@Transfer.Prog.models_push q41.stage ((ρ : (_ : PUnit.{1}) × Frame) × (ρ.2.K.V → I)) (fun ρ => ρ.1.2.Label) (Input.P
        (Playhouse.input q5 z.v)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V → I) (Arr (Input.loc (Playhouse.input q5 z.v)) (fixed I)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
        (Playhouse.input q5 z.v).f) (seatTag z hp e)) (Playhouse.label q5 z.v p) (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => (Frame.toPalette ρ.2).K.V → I) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
        Frame) PUnit.unit (Production.frame (q2 (q6.run (q21.run (q33.run (q41.run i))))))) (Function.invFun (Function.comp (β := FinEmb (q2 (q6.run (q21.run (q33.run (q41.run i))))).K (q8 (q21.run (q33.run (q41.run i))))) (DFunLike.coe
        (F := FinEmb (q2 (q6.run (q21.run (q33.run (q41.run i))))).K (q8 (q21.run (q33.run (q41.run i)))) ↪ ↥(Scenery.retain (q2 (q6.run (q21.run (q33.run (q41.run i))))).toScenery)) (β := fun (x : FinEmb (q2 (q6.run (q21.run (q33.run
        (q41.run i))))).K (q8 (q21.run (q33.run (q41.run i))))) => ↥(Scenery.retain (q2 (q6.run (q21.run (q33.run (q41.run i))))).toScenery)) (Scenery.emb (q2 (q6.run (q21.run (q33.run (q41.run i))))).toScenery (Sigma.mk (β := fun
        (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) => I → FinEmb (Production.toProgram ρ.1.1.2).K ρ.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes)
        (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (q2 (q6.run (q21.run (q33.run (q41.run i)))))) (q8 (q21.run (q33.run (q41.run i)))), q22 (q33.run (q41.run i))⟩ (q34 (q41.run i))).1.2)) (q34 (q41.run i))))) (fun i => q8
        (q21.run (q33.run (q41.run i)))) q94 q96 :); have q98 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : I), (∑ v ∈ ρ.1.1.2.group ρ.2 with ρ.1.2 v = i, ρ.1.1.2.K.wt v) * Nat.cast (Fintype.card I) = 1) _ _ q97 :); have q100 := (fun
        (q99 : ShelfModel.Sample) => q0 _ (q22 (q33.run (q41.run q99))) _ (q42 q99) :); have q101 := (Transfer.finish (Plant.Admits (Playhouse.label q5 z.v p) (seatTag z hp e)) _ q98 q100 :); (Transfer.doneBase q41.stage _ q101 :) :);
        (Transfer.dischargeProof _ _ _ he _ q40 q102 :) :); (Transfer.discharge _ _ q36 _ _ q32 q103 :) :); (Transfer.dischargeProof _ _ _ hp _ q20 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q6.stage Type Nat.Primes) q105 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q109 :)
      exact Transfer.doneClose _ _ q111); clear p hp e seatTag_admit he; intro P p hp e he)
  exact P.mass_tag hp e he

end Run
end OAI.NumberTheory.EllipticRank.Casting
