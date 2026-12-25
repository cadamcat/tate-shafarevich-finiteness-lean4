-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Canopy
public import OAI.NumberTheory.RankCircuits.Rectangle.Tariff

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX NumberField
open scoped Classical
set_option synthInstance.maxSize 4096

namespace Kit

variable {K L : Type} [Field K] [NumberField K] [Fintype L]
  (k : Kit K)

def table (A : Matrix L L K) : Matrix (L × Arch K) (L × Arch K) ℤ :=
  LinearMap.toMatrix' <| ((((k.coord L).toAddMonoidHom.comp (Track.act A)).comp
    (k.coord L).symm.toAddMonoidHom)).toIntLinearMap

theorem table_coord (A : Matrix L L K) (x) :
    (k.table A).mulVec (k.coord L x) = k.coord L (Track.act A x) := by
  rw [table, LinearMap.toMatrix'_mulVec]
  change k.coord L (Track.act A ((k.coord L).symm _)) = _
  rw [AddEquiv.symm_apply_apply]

theorem table_eq {M} {A : Matrix L L K} (h :
    ∀ x, Matrix.mulVec M (k.coord L x) = k.coord L (Track.act A x)) :
    k.table A = M := by
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨x,rfl⟩ := (k.coord L).surjective v
  rw [h, table_coord]

theorem table_one : k.table (1 : Matrix L L K) = 1 := by
  apply k.table_eq
  intro x
  rw [Matrix.one_mulVec]
  congr
  funext i
  apply Subtype.ext
  have t := Track.coe_act integral_one x
  rw [Matrix.one_mulVec] at t
  exact congrFun t.symm i

theorem table_add {A B : Matrix L L K} (ha : Integral A) (hb : Integral B) :
    k.table (A+B) = k.table A + k.table B := by
  apply k.table_eq
  intro x
  rw [Matrix.add_mulVec, table_coord, table_coord, ← map_add]
  apply congrArg
  funext i
  apply Subtype.ext
  have t := Track.coe_act (ha.add hb) x
  rw [Matrix.add_mulVec, ← Track.coe_act ha, ← Track.coe_act hb] at t
  exact congrFun t.symm i

theorem table_mul {A B : Matrix L L K} (ha : Integral A) (hb : Integral B) :
    k.table (A*B) = k.table A * k.table B := by
  apply k.table_eq
  intro x
  rw [←Matrix.mulVec_mulVec, table_coord, table_coord]
  apply congrArg
  funext i
  apply Subtype.ext
  have t := Track.coe_act (ha.mul hb) x
  rw [←Matrix.mulVec_mulVec, ← Track.coe_act hb, ← Track.coe_act ha] at t
  exact congrFun t.symm i

theorem table_nat {m : ℕ} :
    k.table ((m : K) • (1 : Matrix L L K)) = m • (1 : Matrix _ _ ℤ) := by
  apply k.table_eq
  intro x
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← map_nsmul]
  apply congrArg
  funext i
  apply Subtype.ext
  have t := Track.coe_act (integral_one.smul (isIntegral_natCast m)) x
  rw [Matrix.smul_mulVec, Matrix.one_mulVec] at t
  refine Eq.trans ?_ (congrFun t.symm i)
  simp
  change (algebraMap (𝓞 K) K) (m * x i) = _
  rw [map_mul,map_natCast]

end Kit

namespace Params
variable (z : Params)

def table (A : z.mat) : z.intGrid :=
  @Transfer.Prog.read (@Sigma (@Sigma ({ ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }) (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }) => @Kit
    (delta% (delta% (delta% ρ.1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.val.fst.snd⟩)))) : ∀ (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% ρ.1).1).2)).2))) ρ))) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K)) (fun ρ => Matrix ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × Arch (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K) ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × Arch (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K) ℤ) (fun (ρ : @Sigma (@Sigma ({ ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }) (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }) => @Kit (delta% (delta% (delta% ρ.1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.val.fst.snd⟩)))) : ∀ (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% ρ.1).1).2)).2))) ρ))) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K)) => @Kit.table (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2) _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.fst.fst.val.fst.snd⟩)))) : ∀ (ρ : @Sigma (@Sigma ({ ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }) (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }) => @Kit (delta% (delta% (delta% ρ.1).1).2).K _ (NF.kits._proof_1 ⟨PUnit.unit, (delta% (delta% (delta% ρ.1).1).2)⟩))) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K)), @NumberField (@StationField.K ((delta% (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)).2))) _) ρ) (@Fintype.ofFinite (delta% (delta% (delta% (delta% ρ.1).1).1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ =>
         Finite ρ.2) hpb0.fst.fst))) : ∀ (ρ : @Sigma (@Sigma ({ ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }) (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }) => @Kit (delta% (delta% (delta% ρ.1).1).2).K _ (NF.kits._proof_1 ⟨PUnit.unit, (delta% (delta% (delta% ρ.1).1).2)⟩))) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K)), Finite (delta% (delta% (delta% (delta% ρ.1).1).1).2)) ρ)) (delta% (delta% ρ.1).2) (delta% ρ.2)) (@Transfer.Prog.push (@Sigma ({ ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }) (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }) => @Kit (delta% (delta% (delta% ρ.1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.val.fst.snd⟩)))) : ∀ (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% ρ.1).1).2)).2))) ρ))) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (mat z) (@Transfer.Prog.push ({ ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }) (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }) => @Kit (delta% (delta% (delta% ρ.1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.val.fst.snd⟩)))) : ∀ (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite (delta% ρ.2) }), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% ρ.1).1).2)).2))) ρ)) (NF.kits (delta% z.toAmbient.1)) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite (delta% ρ.2)) (HFinite z.L) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) (delta% z.toSettings.12)) (by
      (set_option backward.isDefEq.respectTransparency false in
       exact Settings.finite z.toSettings))) (delta% z.toAmbient.2)) A) (intGrid z) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q9 := z.L
       let q22 := Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) q9
       have q29 := Settings.finite z.toSettings
       have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q36 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Kit (q2 (q4.run i)).K)
         (q6 : Rep q4.stage z.kit q5) => have q34 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q4.stage q9 q7) => have q10 := (Transfer.tr_fact (IsHFinite q9) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _
         (PUnit.{1}) _ _ _ q9 _ q7 (@Transfer.Prog.models_empty _) q8)) :); have q32 := (fun (q11 : Reidx q4.stage) (q12 : ∀ (i : ShelfModel.Sample), Finite (q7 (q11.run i))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ q9 _ (fun i => q7 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q8 q11) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => q7
         (q11.run i)) q13 (Rep.reidx q8 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q11.run i))) q14 (Rep.reidx (Rep.reidx q3 q4) q11) :);
         have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q15 :); have q31 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q7 (q11.run (q17.run i))) (q7 (q11.run (q17.run i))) (q2
         (q4.run (q11.run (q17.run i)))).K) (q19 : Rep q17.stage A q18) => have q21 := (fun (q20 : ShelfModel.Sample) => q12 (q17.run q20) :); have q23 := (@Transfer.Prog.models_assumeProof q17.stage
         ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite ρ.2) _ q22 (Settings.finite z.toSettings) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q17.run i)))⟩, q7 (q11.run (q17.run i))⟩) q21
         (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q11) q17)) (@Rep.reidx _ _ _ _ _
         (Rep.reidx q8 q11) q17)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K) (NF.kits z.k) _ z.kit _ (fun i => q5 (q11.run (q17.run i))) q23 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q5 q6 q11) q17) :);
         have q25 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (mat z) _ A _ q18 q24 q19 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q7 (q11.run
         (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q8 q11) q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q11.run
         (q17.run i)))) q26 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q17) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q27 :); have q30 := (@Transfer.Prog.fits q17.stage
         ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K) (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K) ℤ) (fun
         (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) => @Kit.table ρ.1.1.1.1.2.K ρ.1.1.1.2 _ _ (@Fintype.ofFinite ρ.1.1.1.2 ρ.1.1.2) ρ.1.2 ρ.2)
         (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) =>
         Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (mat z) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) => Kit ρ.1.1.2.K)
         (NF.kits z.k) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) => Finite ρ.2) (HFinite q9) q22 q29) z.kit) A) (intGrid z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2
         (q4.run (q11.run (q17.run i)))⟩, q7 (q11.run (q17.run i))⟩, q12 (q17.run i)⟩, q5 (q11.run (q17.run i))⟩, q18 i⟩) q25 q28 :); (Transfer.doneBase q17.stage _ q30 :) :); (Transfer.discharge _ _ (mat z) _ _ q16 q31 :) :);
         (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ q10 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage (Type 1) Type) q34 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _
         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q38 :)
       exact Transfer.doneClose _ _ q40))

theorem represents_iff {M A} : z.Represents M A ↔ z.OK A ∧ z.table A = M := by
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x7 : StationField), ∀ {x8 : Matrix capture capture x7.K}, ∀ (x9 : Finite capture), ∀ {x10 : Matrix (capture × Arch x7.K) (capture × Arch x7.K) ℤ}, ∀ (x11 : @Kit x7.K _
     (NF.kits._proof_1 ⟨PUnit.unit, x7⟩)), ∀ (x12 : Finite capture), @Iff (@And (Integral x8) (∀ (x : capture → 𝓞 x7.K), @Eq (capture × Arch x7.K → ℤ) (@Matrix.mulVec (capture × Arch x7.K) (capture × Arch x7.K) ℤ _ (@instFintypeProd capture
     (Arch x7.K) (@Fintype.ofFinite capture (Represents._proof_2 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x7⟩, x9⟩, x10⟩, x11⟩, x8⟩)) (@Embeddings.instFintypeRingHom x7.K _ ℂ _ _ (Represents._proof_3
     ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x7⟩, x9⟩, x10⟩, x11⟩, x8⟩))) x10 (@DFunLike.coe ((capture → 𝓞 x7.K) ≃+ (capture × Arch x7.K → ℤ)) (capture → 𝓞 x7.K) (fun x => capture × Arch x7.K → ℤ) _ (@Kit.coord x7.K _ (Represents._proof_4
     ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x7⟩, x9⟩, x10⟩, x11⟩, x8⟩) x11 capture) x)) (@DFunLike.coe ((capture → 𝓞 x7.K) ≃+ (capture × Arch x7.K → ℤ)) (capture → 𝓞 x7.K) (fun x => capture × Arch x7.K → ℤ) _ (@Kit.coord x7.K _ (Represents._proof_4
     ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x7⟩, x9⟩, x10⟩, x11⟩, x8⟩) x11 capture) (@DFunLike.coe ((capture → 𝓞 x7.K) →+ capture → 𝓞 x7.K) (capture → 𝓞 x7.K) (fun x => capture → 𝓞 x7.K) _ (@Track.act x7.K capture capture _ (@Fintype.ofFinite capture
     (Represents._proof_2 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x7⟩, x9⟩, x10⟩, x11⟩, x8⟩)) x8) x)))) (@And (Integral x8) (@Eq (Matrix (capture × Arch x7.K) (capture × Arch x7.K) ℤ) (@Kit.table x7.K capture _ (table._proof_2
     ⟨⟨⟨⟨⟨PUnit.unit, x7⟩, capture⟩, x12⟩, x11⟩, x8⟩) (@Fintype.ofFinite capture (table._proof_3 ⟨⟨⟨⟨⟨PUnit.unit, x7⟩, capture⟩, x12⟩, x11⟩, x8⟩)) x11 x8) x10)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := z.L
      let q11 := fixed StationField
      let q31 := NF.kits z.k
      let q71 := Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q11 Transfer.Prog.empty z.k) q5
      have q79 := Settings.finite z.toSettings
      have q90 := fun (q51 : ShelfModel.Stage) => have q88 := (fun (q52 : ShelfModel.Sample → StationField) (q53 : Rep q51 z.k q52) => have q86 := (fun (q54 : Reidx q51) (q55 : (i : ShelfModel.Sample) → Kit (q52 (q54.run i)).K)
        (q56 : Rep q54.stage z.kit q55) => have q84 := (fun (q57 : ShelfModel.Sample → Type) (q58 : Rep q54.stage q5 q57) => have q59 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q5 _ q57 (@Transfer.Prog.models_empty _) q58)) :); have q82 := (fun (q60 : Reidx q54.stage) (q61 : ∀ (i : ShelfModel.Sample), Finite (q57 (q60.run i))) => have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q57 (q60.run i)) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q58 q60) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q57 (q60.run i)) q62 (Rep.reidx q58 q60) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ (fun i => q52 (q54.run (q60.run i))) q63 (Rep.reidx (Rep.reidx q53 q54) q60) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q64 :); have q81 := (fun (q66 : Reidx q60.stage) (q67 : (i : ShelfModel.Sample) → Matrix (q57 (q60.run (q66.run i))) (q57 (q60.run (q66.run i))) (q52 (q54.run (q60.run (q66.run i)))).K)
        (q68 : Rep q66.stage A q67) => have q70 := (fun (q69 : ShelfModel.Sample) => q61 (q66.run q69) :); have q72 := (@Transfer.Prog.models_assumeProof q66.stage ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite ρ.2) _ q71
        (Settings.finite z.toSettings) (fun i => ⟨⟨PUnit.unit, q52 (q54.run (q60.run (q66.run i)))⟩, q57 (q60.run (q66.run i))⟩) q70 (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q11 _ _ _ (Rep.reidx (Rep.reidx q53 q54) q60) q66)) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q58 q60) q66)) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K) q31 _ z.kit _
        (fun i => q55 (q60.run (q66.run i))) q72 (@Rep.reidx _ q31 _ _ _ (@Rep.reidx _ q31 _ _ q55 q56 q60) q66) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (mat z) _ A _ q67 q73 q68 :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i => q57 (q60.run (q66.run i))) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx (Rep.reidx q58 q60) q66) :); have q76 := (Rep.reidx (Rep.reidx
        (Rep.reidx q53 q54) q60) q66 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ (fun i => q52 (q54.run (q60.run (q66.run i)))) q75 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix
        (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q77 :); have q80 := (@Transfer.Prog.fits q66.stage ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K)
        (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K) (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K) ℤ) (fun (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) =>
        @Kit.table ρ.1.1.1.1.2.K ρ.1.1.1.2 _ _ (@Fintype.ofFinite ρ.1.1.1.2 ρ.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (mat z) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 } (fun
        (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) => Kit ρ.1.1.2.K) q31 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) =>
        Finite ρ.2) (HFinite q5) q71 q79) z.kit) A) (intGrid z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q52 (q54.run (q60.run (q66.run i)))⟩, q57 (q60.run (q66.run i))⟩, q61 (q66.run i)⟩, q55 (q60.run (q66.run i))⟩, q67 i⟩) q74 q78 :);
        (Transfer.doneBase q66.stage _ q80 :) :); (Transfer.discharge _ _ (mat z) _ _ q65 q81 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ q59 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q54.stage (Type 1) Type) q84 :) :); (Transfer.discharge _ _ q31 _ _ (@Transfer.Prog.rep_readType q51 _ _ _ _ (@Transfer.Prog.models_push q51 (PUnit.{1}) _ q11 _ _ _ q52
        (@Transfer.Prog.models_empty q51) q53)) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 1) StationField) q88 :)
      have q118 := fun (q1 : ShelfModel.Stage) => have q116 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q115 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run i))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run i)) q12 (Rep.reidx q3 q7) :); have q113 := (fun
        (q9 : ShelfModel.Sample → StationField) (q10 : Rep q7.stage z.k q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ q9 q13 q10 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q14 :); have q112 := (fun (q16 : Reidx q7.stage) (q17 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q16.run i))) (q2 (q7.run (q16.run i))) (q9 (q16.run i)).K) (q18 : Rep q16.stage A q17) =>
        have q19 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q3 q7) q16))) :);
        have q110 := (fun (q20 : Reidx q16.stage) (q21 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q16.run (q20.run i))))) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i => q2 (q7.run (q16.run
        (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q16) q20) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ (fun i => q9 (q16.run (q20.run i))) q22
        (Rep.reidx (Rep.reidx q10 q16) q20) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q23 :); have q109 := (fun (q25 : Reidx q20.stage)
        (q26 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q16.run (q20.run (q25.run i)))) × Arch (q9 (q16.run (q20.run (q25.run i)))).K) (q2 (q7.run (q16.run (q20.run (q25.run i)))) × Arch (q9 (q16.run (q20.run (q25.run i)))).K) ℤ)
        (q27 : Rep q25.stage M q26) => have q107 := (fun (q28 : Reidx q25.stage) (q29 : (i : ShelfModel.Sample) → Kit (q9 (q16.run (q20.run (q25.run (q28.run i))))).K) (q30 : Rep q28.stage z.kit q29) =>
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q16.run (q20.run (q25.run (q28.run i)))))) (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q7) q16) q20) q25) q28) :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q32 :); have q105 := (fun (q34 : Reidx q28.stage) (q35 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q16.run
        (q20.run (q25.run (q28.run (q34.run i)))))))) => have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ (fun i => q9 (q16.run (q20.run (q25.run (q28.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage)
        (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (Rep.reidx (Rep.reidx q10 q16) q20) q25) q28) q34) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q16.run (q20.run
        (q25.run (q28.run (q34.run i))))))) q36 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q16) q20) q25) q28) q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run i))))))) q37 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q16) q20) q25) q28) q34) :);
        have q39 := (Rep.reidx (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q17 q18 q20) q25) q28) q34 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (NF.mat z.k q5 q5) _ A _ (fun i =>
        q17 (q20.run (q25.run (q28.run (q34.run i))))) q38 q39 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q40 :); have q43 := (fun (q42 : ShelfModel.Sample) => q21 (q25.run (q28.run (q34.run q42))) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i => q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run i))))))) (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q16) q20) q25) q28) q34) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ (fun i => q9 (q16.run (q20.run (q25.run (q28.run
        (q34.run i)))))) q44 (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (Rep.reidx (Rep.reidx q10 q16) q20) q25) q28) q34) :); have q46 := (@Transfer.Prog.models_assumeProof q34.stage
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) z.k)
        (instMulElRealGrid._proof_4 z) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run i))))))⟩, q9 (q16.run (q20.run (q25.run (q28.run (q34.run i)))))⟩) q43 q45 :); have q47 := (Transfer.Prog.models_push _
        (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (intGrid z) _ M _ (fun i => q26 (q28.run (q34.run i))) q46 (@Rep.reidx _ _ _ M _ (@Rep.reidx _ _ _ M q26 q27 q28) q34) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K) q31 _ z.kit _ (fun i => q29 (q34.run i)) q47 (@Rep.reidx _ q31 _ _ q29 q30 q34) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (mat z) _ A _ (fun i => q17 (q20.run (q25.run (q28.run (q34.run i))))) q48 q39 :); have q50 := (Transfer.Prog.tr_readProp _ (fun
        (ρ : (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) × Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) =>
        ∀ (x : ρ.1.1.1.1.1.2 → 𝓞 ρ.1.1.1.1.2.K), @Eq (ρ.1.1.1.1.1.2 × Arch ρ.1.1.1.1.2.K → ℤ) (@Matrix.mulVec (ρ.1.1.1.1.1.2 × Arch ρ.1.1.1.1.2.K) (ρ.1.1.1.1.1.2 × Arch ρ.1.1.1.1.2.K) ℤ _ (@instFintypeProd ρ.1.1.1.1.1.2 (Arch ρ.1.1.1.1.2.K)
        (@Fintype.ofFinite ρ.1.1.1.1.1.2 (Represents._proof_2 ρ)) _) ρ.1.1.2 (DFunLike.coe (Kit.coord ρ.1.2 ρ.1.1.1.1.1.2) x)) (@DFunLike.coe ((ρ.1.1.1.1.1.2 → 𝓞 ρ.1.1.1.1.2.K) ≃+ (ρ.1.1.1.1.1.2 × Arch ρ.1.1.1.1.2.K → ℤ))
        (ρ.1.1.1.1.1.2 → 𝓞 ρ.1.1.1.1.2.K) (fun x => ρ.1.1.1.1.1.2 × Arch ρ.1.1.1.1.2.K → ℤ) _ (Kit.coord ρ.1.2 ρ.1.1.1.1.1.2) (@DFunLike.coe ((ρ.1.1.1.1.1.2 → 𝓞 ρ.1.1.1.1.2.K) →+ ρ.1.1.1.1.1.2 → 𝓞 ρ.1.1.1.1.2.K)
        (ρ.1.1.1.1.1.2 → 𝓞 ρ.1.1.1.1.2.K) (fun x => ρ.1.1.1.1.1.2 → 𝓞 ρ.1.1.1.1.2.K) _ (@Track.act ρ.1.1.1.1.2.K ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 _ (@Fintype.ofFinite ρ.1.1.1.1.1.2 (Represents._proof_2 ρ)) ρ.2) x))) _ _ q49 :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ (fun i => q9 (q16.run (q20.run (q25.run (q28.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _
        (@Rep.reidx _ q11 _ _ _ (Rep.reidx (Rep.reidx q10 q16) q20) q25) q28) q34) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i => q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run i))))))) q91
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q16) q20) q25) q28) q34) :); have q93 := (@Transfer.Prog.models_assumeProof q34.stage
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite ρ.2) _ q71 q79 (fun i => ⟨⟨PUnit.unit, q9 (q16.run (q20.run (q25.run (q28.run (q34.run i)))))⟩, q2 (q7.run (q16.run (q20.run (q25.run (q28.run
        (q34.run i))))))⟩) q35 q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K) q31 _ z.kit _ (fun i => q29 (q34.run i)) q93 (@Rep.reidx _ q31 _ _ q29 q30 q34) :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (mat z) _ A _ (fun i => q17 (q20.run (q25.run (q28.run (q34.run i))))) q94 q39 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q90) _ q95 :);
        have q97 := (Transfer.tr_eq _ _ (table z A) _ _ _ q96 (@Rep.reidx _ _ _ M _ (@Rep.reidx _ _ _ M q26 q27 q28) q34) :); have q98 := (Transfer.tr_iff (Represents z M A) _ _ _ (Transfer.tr_and (OK z A) _ _ _ q41 q50) (Transfer.tr_and
        (OK z A) _ _ _ q41 q97) :); have q103 : (∀ (q99 : ShelfModel.Sample), @Iff (@And (Integral (q17 (q20.run (q25.run (q28.run (q34.run q99)))))) (∀ (x : q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))) → 𝓞 (q9 (q16.run
                                      (q20.run (q25.run (q28.run (q34.run q99)))))).K), @Eq (q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))) × Arch (q9 (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))).K → ℤ)
                                      (@Matrix.mulVec (q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))) × Arch (q9 (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))).K) (q2 (q7.run (q16.run (q20.run (q25.run (q28.run
                                      (q34.run q99)))))) × Arch (q9 (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))).K) ℤ _ (@instFintypeProd (q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99))))))) (Arch (q9 (q16.run
                                      (q20.run (q25.run (q28.run (q34.run q99)))))).K) (Fintype.ofFinite (q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))))) _) (q26 (q28.run (q34.run q99))) (DFunLike.coe (Kit.coord (q29
                                      (q34.run q99)) (q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))))) x)) (@DFunLike.coe ((q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))) → 𝓞 (q9 (q16.run (q20.run
                                      (q25.run (q28.run (q34.run q99)))))).K) ≃+ (q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))) × Arch (q9 (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))).K → ℤ)) (q2 (q7.run
                                      (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))) → 𝓞 (q9 (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))).K) (fun x => q2 (q7.run (q16.run (q20.run (q25.run (q28.run
                                      (q34.run q99)))))) × Arch (q9 (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))).K → ℤ) _ (Kit.coord (q29 (q34.run q99)) (q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99))))))))
                                      (@DFunLike.coe ((q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))) → 𝓞 (q9 (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))).K) →+ q2 (q7.run (q16.run (q20.run (q25.run (q28.run
                                      (q34.run q99)))))) → 𝓞 (q9 (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))).K) (q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))) → 𝓞 (q9 (q16.run (q20.run (q25.run (q28.run
                                      (q34.run q99)))))).K) (fun x => q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))) → 𝓞 (q9 (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))).K) _ (@Track.act ((q9 (q16.run (q20.run
                                      (q25.run (q28.run (q34.run q99)))))).K) (q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99))))))) (q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99))))))) _ (Fintype.ofFinite (q2
                                      (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))))) (q17 (q20.run (q25.run (q28.run (q34.run q99)))))) x)))) (@And (Integral (q17 (q20.run (q25.run (q28.run (q34.run q99)))))) (@Eq (Matrix
                                      (q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))) × Arch (q9 (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))).K) (q2 (q7.run (q16.run (q20.run (q25.run (q28.run
                                      (q34.run q99)))))) × Arch (q9 (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))).K) ℤ) (@Kit.table ((q9 (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))).K) (q2 (q7.run (q16.run (q20.run
                                      (q25.run (q28.run (q34.run q99))))))) _ _ (Fintype.ofFinite (q2 (q7.run (q16.run (q20.run (q25.run (q28.run (q34.run q99)))))))) (q29 (q34.run q99)) (q17 (q20.run (q25.run (q28.run (q34.run q99))))))
                                      (q26 (q28.run (q34.run q99)))))) := (fun (q99 : ShelfModel.Sample) => let q100 := (q25.run (q28.run (q34.run q99)) :); let q101 := (q16.run (q20.run q100) :); (@q0 _ (q8 q101) (q9 q101) (q17
        (q20.run q100)) (q21 q100) (q26 (q28.run (q34.run q99))) (q29 (q34.run q99)) (q35 q99) :) :); (Transfer.doneBase q34.stage _ (Transfer.finish _ _ q98 q103) :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _
        (Transfer.tr_fact (IsHFinite q5) _ q33) q105 :) :); (Transfer.discharge _ _ q31 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q11 _ _ _ (Rep.reidx (Rep.reidx q10 q16) q20) q25))) q107 :) :); (Transfer.discharge _ _ (intGrid z) _ _ q24 q109 :) :); (Transfer.dischargeProof _ _ _ (id (instMulElRealGrid._proof_4 z)) _ q19 q110 :) :);
        (Transfer.discharge _ _ (mat z) _ _ q15 q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) StationField) q113 :) :); (Transfer.dischargeProof _ _ _ f _ q6 q115 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q116 :)
      exact Transfer.doneClose _ _ q118); clear M A f; intro capture f capture A capture M capture capture)
  let := @Fintype.ofFinite _ f
  constructor
  · rintro ⟨ha,h⟩; exact ⟨ha,Kit.table_eq _ h⟩
  · rintro ⟨ha,rfl⟩; exact ⟨ha,Kit.table_coord _ _⟩

theorem table_one : z.table 1 = 1 := by
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x5 : StationField), ∀ (x6 : Finite capture), ∀ (x7 : @Kit x5.K _ (NF.kits._proof_1 ⟨PUnit.unit, x5⟩)), @Eq (Matrix (capture × Arch x5.K) (capture × Arch x5.K) ℤ)
     (@Kit.table x5.K capture _ (table._proof_2 ⟨⟨⟨⟨⟨PUnit.unit, x5⟩, capture⟩, x6⟩, x7⟩, 1⟩) (@Fintype.ofFinite capture (table._proof_3 ⟨⟨⟨⟨⟨PUnit.unit, x5⟩, capture⟩, x6⟩, x7⟩, 1⟩)) x7 1) 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.L
      let q10 := fixed StationField
      let q17 := NF.kits z.k
      let q38 := Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q10 Transfer.Prog.empty z.k) q4
      have q46 := Settings.finite z.toSettings
      have q57 := fun (q18 : ShelfModel.Stage) => have q55 := (fun (q19 : ShelfModel.Sample → StationField) (q20 : Rep q18 z.k q19) => have q53 := (fun (q21 : Reidx q18) (q22 : (i : ShelfModel.Sample) → Kit (q19 (q21.run i)).K)
        (q23 : Rep q21.stage z.kit q22) => have q51 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q21.stage q4 q24) => have q26 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q4 _ q24 (@Transfer.Prog.models_empty _) q25)) :); have q49 := (fun (q27 : Reidx q21.stage) (q28 : ∀ (i : ShelfModel.Sample), Finite (q24 (q27.run i))) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q4 _ (fun i => q24 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q25 q27) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q24
        (q27.run i)) q29 (Rep.reidx q25 q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ z.k _ (fun i => q19 (q21.run (q27.run i))) q30 (Rep.reidx (Rep.reidx q20 q21) q27) :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q31 :); have q48 := (fun (q33 : Reidx q27.stage) (q34 : (i : ShelfModel.Sample) → Matrix (q24 (q27.run (q33.run i))) (q24 (q27.run (q33.run i)))
        (q19 (q21.run (q27.run (q33.run i)))).K) (q35 : @Rep q33.stage (mat z) (fun i => Matrix (q24 (q27.run (q33.run i))) (q24 (q27.run (q33.run i))) (q19 (q21.run (q27.run (q33.run i)))).K) 1 q34) => have q37 := (fun
        (q36 : ShelfModel.Sample) => q28 (q33.run q36) :); have q39 := (@Transfer.Prog.models_assumeProof q33.stage ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite ρ.2) _ q38 (Settings.finite z.toSettings) (fun i =>
        ⟨⟨PUnit.unit, q19 (q21.run (q27.run (q33.run i)))⟩, q24 (q27.run (q33.run i))⟩) q37 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q10 _ _ _ (Rep.reidx (Rep.reidx q20 q21) q27) q33)) (@Rep.reidx _ _ _ _ _ (Rep.reidx q25 q27) q33)) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K) q17 _ z.kit _ (fun i => q22 (q27.run
        (q33.run i))) q39 (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q22 q23 q27) q33) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (mat z) _ 1 _ q34 q40 q35 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q24 (q27.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q25 q27) q33) :); have q43 := (Rep.reidx
        (Rep.reidx (Rep.reidx q20 q21) q27) q33 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ z.k _ (fun i => q19 (q21.run (q27.run (q33.run i)))) q42 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q44 :); have q47 := (@Transfer.Prog.fits q33.stage
        ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K) (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K) ℤ) (fun
        (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) => @Kit.table ρ.1.1.1.1.2.K ρ.1.1.1.2 _ _ (@Fintype.ofFinite ρ.1.1.1.2 ρ.1.1.2) ρ.1.2 ρ.2)
        (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (mat z) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) => Kit ρ.1.1.2.K) q17
        (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) => Finite ρ.2) (HFinite q4) q38 q46) z.kit) (OfNat.ofNat (nat_lit 1))) (intGrid z) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q19 (q21.run (q27.run (q33.run i)))⟩, q24 (q27.run (q33.run i))⟩, q28 (q33.run i)⟩, q22 (q27.run (q33.run i))⟩, q34 i⟩) q41 q45 :); (Transfer.doneBase q33.stage _ q47 :) :); (Transfer.discharge _ _
        (mat z) _ _ q32 q48 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ q26 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage (Type 1) Type) q51 :) :); (Transfer.discharge _ _ q17 _ _
        (@Transfer.Prog.rep_readType q18 _ _ _ _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ q10 _ _ _ q19 (@Transfer.Prog.models_empty q18) q20)) q53 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) StationField) q55 :)
      have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q78 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q11 := (Transfer.tr_fact (IsHFinite q4) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q6))) :); have q76 := (fun (q8 : ShelfModel.Sample → StationField)
        (q9 : Rep q6.stage z.k q8) => have q74 := (fun (q12 : Reidx q6.stage) (q13 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run (q12.run i)))) => have q72 := (fun (q14 : Reidx q12.stage) (q15 : (i : ShelfModel.Sample) → Kit (q8 (q12.run
        (q14.run i))).K) (q16 : Rep q14.stage z.kit q15) => have q59 := (fun (q58 : ShelfModel.Sample) => q13 (q14.run q58) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ z.k _ (fun i => q8 (q12.run (q14.run i)))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q9 q12) q14) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q6.run (q12.run (q14.run i)))) q60 (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q6) q12) q14) :); have q62 := (@Transfer.Prog.models_assumeProof q14.stage ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite ρ.2) _ q38 q46 (fun i => ⟨⟨PUnit.unit, q8 (q12.run (q14.run i))⟩, q2
        (q6.run (q12.run (q14.run i)))⟩) q59 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K) q17 _ z.kit _ q15 q62 q16 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 z.k q4) _
        (@Transfer.Prog.models_push _ _ _ q10 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q14)) (Rep.reidx (Rep.reidx q9 q12) q14)) :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (mat z) _ 1 _ (fun i => 1) q63 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q65 :);
        have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (instOneElIntGrid._proof_1 z) _ (@Transfer.Prog.models_push _ _ _ q10 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q6) q12) q14)) (Rep.reidx (Rep.reidx q9 q12) q14)) :); have q70 := (fun (q68 : ShelfModel.Sample) => q0 _ (q7 (q12.run (q14.run q68))) (q8 (q12.run (q14.run q68))) (q13 (q14.run q68)) (q15 q68) :);
        have q71 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (table z 1) _ _ _ q66 q67) q70 :); (Transfer.doneBase q14.stage _ q71 :) :); (Transfer.discharge _ _ q17 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q10 _ _ q8 q9 q12))) q72 :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ q11 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q6.stage (Type 1) StationField) q76 :) :); (Transfer.dischargeProof _ _ _ f _ q5 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q79 :)
      exact Transfer.doneClose _ _ q81); clear f; intro capture f capture capture capture)
  let := @Fintype.ofFinite _ f
  exact Kit.table_one _

set_option maxHeartbeats 4000000 in
theorem table_add {A B} (ha : z.OK A) (hb : z.OK B) :
    z.table (A+B) = z.table A + z.table B := by
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x9 : StationField), ∀ {x10 : Matrix capture capture x9.K}, (Integral x10) → ∀ {x12 : Matrix capture capture x9.K}, (Integral x12) → ∀ (x14 : Finite capture), ∀ (x15 : @Kit x9.K _
     (NF.kits._proof_1 ⟨PUnit.unit, x9⟩)), @Eq (Matrix (capture × Arch x9.K) (capture × Arch x9.K) ℤ) (@Kit.table x9.K capture _ (table._proof_2 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x10 + x12⟩) (@Fintype.ofFinite capture
     (table._proof_3 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x10 + x12⟩)) x15 (x10 + x12)) (@HAdd.hAdd (Matrix (capture × Arch x9.K) (capture × Arch x9.K) ℤ) (Matrix (capture × Arch x9.K) (capture × Arch x9.K) ℤ) (Matrix
     (capture × Arch x9.K) (capture × Arch x9.K) ℤ) _ (@Kit.table x9.K capture _ (table._proof_2 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x10⟩) (@Fintype.ofFinite capture (table._proof_3
     ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x10⟩)) x15 x10) (@Kit.table x9.K capture _ (table._proof_2 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x12⟩) (@Fintype.ofFinite capture (table._proof_3
     ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x12⟩)) x15 x12)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := z.L
      let q11 := fixed StationField
      let q12 := z.k
      let q20 := mat z
      let q24 := NF.mat q12 q5 q5
      let q53 := NF.kits q12
      let q74 := Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q11 Transfer.Prog.empty q12) q5
      have q82 := Settings.finite z.toSettings
      let q83 := Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) => Kit ρ.1.1.2.K) q53 (Transfer.Prog.assumeProof
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) => Finite ρ.2) (HFinite q5) q74 q82) z.kit
      let q84 := intGrid z
      have q95 := fun (q54 : ShelfModel.Stage) => have q93 := (fun (q55 : ShelfModel.Sample → StationField) (q56 : Rep q54 q12 q55) => have q91 := (fun (q57 : Reidx q54) (q58 : (i : ShelfModel.Sample) → Kit (q55 (q57.run i)).K)
        (q59 : Rep q57.stage z.kit q58) => have q89 := (fun (q60 : ShelfModel.Sample → Type) (q61 : Rep q57.stage q5 q60) => have q62 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q5 _ q60 (@Transfer.Prog.models_empty _) q61)) :); have q87 := (fun (q63 : Reidx q57.stage) (q64 : ∀ (i : ShelfModel.Sample), Finite (q60 (q63.run i))) => have q65 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q60 (q63.run i)) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx q61 q63) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q60 (q63.run i)) q65 (Rep.reidx q61 q63) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q55 (q57.run (q63.run i))) q66 (Rep.reidx (Rep.reidx q56 q57) q63) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q67 :); have q86 := (fun (q69 : Reidx q63.stage) (q70 : (i : ShelfModel.Sample) → Matrix (q60 (q63.run (q69.run i))) (q60 (q63.run (q69.run i))) (q55 (q57.run (q63.run (q69.run i)))).K)
        (q71 : Rep q69.stage (A + B) q70) => have q73 := (fun (q72 : ShelfModel.Sample) => q64 (q69.run q72) :); have q75 := (@Transfer.Prog.models_assumeProof q69.stage ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ =>
        Finite ρ.2) _ q74 (Settings.finite z.toSettings) (fun i => ⟨⟨PUnit.unit, q55 (q57.run (q63.run (q69.run i)))⟩, q60 (q63.run (q69.run i))⟩) q73 (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q11 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q11 _ _ _ (Rep.reidx (Rep.reidx q56 q57) q63) q69)) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q61 q63) q69)) :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        Kit ρ.1.1.2.K) q53 _ z.kit _ (fun i => q58 (q63.run (q69.run i))) q75 (@Rep.reidx _ q53 _ _ _ (@Rep.reidx _ q53 _ _ q58 q59 q63) q69) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q20 _
        (A + B) _ q70 q76 q71 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i => q60 (q63.run (q69.run i))) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx (Rep.reidx q61 q63) q69) :);
        have q79 := (Rep.reidx (Rep.reidx (Rep.reidx q56 q57) q63) q69 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ (fun i => q55 (q57.run (q63.run (q69.run i)))) q78 q79 :);
        have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q80 :); have q85 := (@Transfer.Prog.fits q69.stage
        ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K) (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K) ℤ) (fun
        (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) => @Kit.table ρ.1.1.1.1.2.K ρ.1.1.1.2 _ _ (@Fintype.ofFinite ρ.1.1.1.2 ρ.1.1.2) ρ.1.2 ρ.2)
        (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q20 q83 (A + B)) q84 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q55 (q57.run (q63.run (q69.run i)))⟩, q60 (q63.run (q69.run i))⟩, q64 (q69.run i)⟩, q58 (q63.run (q69.run i))⟩, q70 i⟩) q77 q81 :);
        (Transfer.doneBase q69.stage _ q85 :) :); (Transfer.discharge _ _ q20 _ _ q68 q86 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ q62 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57.stage
        (Type 1) Type) q89 :) :); (Transfer.discharge _ _ q53 _ _ (@Transfer.Prog.rep_readType q54 _ _ _ _ (@Transfer.Prog.models_push q54 (PUnit.{1}) _ q11 _ _ _ q55 (@Transfer.Prog.models_empty q54) q56)) q91 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 (Type 1) StationField) q93 :)
      have q111 := instAddElIntGrid._proof_1 z (table z A) (table z B)
      have q150 := fun (q114 : ShelfModel.Stage) => have q148 := (fun (q115 : ShelfModel.Sample → StationField) (q116 : Rep q114 q12 q115) => have q146 := (fun (q117 : Reidx q114) (q118 : (i : ShelfModel.Sample) → Kit (q115 (q117.run i)).K)
        (q119 : Rep q117.stage z.kit q118) => have q144 := (fun (q120 : ShelfModel.Sample → Type) (q121 : Rep q117.stage q5 q120) => have q122 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ q120 (@Transfer.Prog.models_empty _) q121)) :); have q143 := (fun (q123 : Reidx q117.stage) (q124 : ∀ (i : ShelfModel.Sample), Finite (q120 (q123.run i))) =>
        have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q120 (q123.run i)) (@Transfer.Prog.models_empty q123.stage) (Rep.reidx q121 q123) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q120 (q123.run i)) q125 (Rep.reidx q121 q123) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q115 (q117.run (q123.run i))) q126 (Rep.reidx (Rep.reidx q116 q117) q123) :);
        have q128 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q127 :); have q142 := (fun (q129 : Reidx q123.stage) (q130 : (i : ShelfModel.Sample) → Matrix (q120 (q123.run (q129.run i))) (q120 (q123.run
        (q129.run i))) (q115 (q117.run (q123.run (q129.run i)))).K) (q131 : Rep q129.stage A q130) => have q133 := (fun (q132 : ShelfModel.Sample) => q124 (q129.run q132) :); have q134 := (@Transfer.Prog.models_assumeProof q129.stage
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite ρ.2) _ q74 q82 (fun i => ⟨⟨PUnit.unit, q115 (q117.run (q123.run (q129.run i)))⟩, q120 (q123.run (q129.run i))⟩) q133 (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q11 _ _ _ (Rep.reidx (Rep.reidx q116 q117) q123) q129)) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q121 q123) q129)) :);
        have q135 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K) q53 _ z.kit _ (fun i => q118 (q123.run (q129.run i))) q134 (@Rep.reidx _ q53 _ _ _ (@Rep.reidx _ q53 _ _ q118 q119 q123) q129) :);
        have q136 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q20 _ A _ q130 q135 q131 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i => q120 (q123.run (q129.run i)))
        (@Transfer.Prog.models_empty q129.stage) (Rep.reidx (Rep.reidx q121 q123) q129) :); have q138 := (Rep.reidx (Rep.reidx (Rep.reidx q116 q117) q123) q129 :); have q139 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q11 _ z.k _ (fun i => q115 (q117.run (q123.run (q129.run i)))) q137 q138 :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q139 :);
        have q141 := (@Transfer.Prog.fits q129.stage ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K)
        (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K) ℤ) (fun (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) => @Kit.table ρ.1.1.1.1.2.K ρ.1.1.1.2 _ _
        (@Fintype.ofFinite ρ.1.1.1.2 ρ.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q20 q83 A) q84 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q115 (q117.run (q123.run (q129.run i)))⟩, q120 (q123.run
        (q129.run i))⟩, q124 (q129.run i)⟩, q118 (q123.run (q129.run i))⟩, q130 i⟩) q136 q140 :); (Transfer.doneBase q129.stage _ q141 :) :); (Transfer.discharge _ _ q20 _ _ q128 q142 :) :);
        (Transfer.dischargeProof _ _ _ q82 _ q122 q143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q117.stage (Type 1) Type) q144 :) :); (Transfer.discharge _ _ q53 _ _ (@Transfer.Prog.rep_readType q114 _ _ _ _
        (@Transfer.Prog.models_push q114 (PUnit.{1}) _ q11 _ _ _ q115 (@Transfer.Prog.models_empty q114) q116)) q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q114 (Type 1) StationField) q148 :)
      let q152 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q12
      have q190 := fun (q154 : ShelfModel.Stage) => have q188 := (fun (q155 : ShelfModel.Sample → StationField) (q156 : Rep q154 q12 q155) => have q186 := (fun (q157 : Reidx q154) (q158 : (i : ShelfModel.Sample) → Kit (q155 (q157.run i)).K)
        (q159 : Rep q157.stage z.kit q158) => have q184 := (fun (q160 : ShelfModel.Sample → Type) (q161 : Rep q157.stage q5 q160) => have q162 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ q160 (@Transfer.Prog.models_empty _) q161)) :); have q183 := (fun (q163 : Reidx q157.stage) (q164 : ∀ (i : ShelfModel.Sample), Finite (q160 (q163.run i))) =>
        have q165 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q160 (q163.run i)) (@Transfer.Prog.models_empty q163.stage) (Rep.reidx q161 q163) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q160 (q163.run i)) q165 (Rep.reidx q161 q163) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q155 (q157.run (q163.run i))) q166 (Rep.reidx (Rep.reidx q156 q157) q163) :);
        have q168 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q167 :); have q182 := (fun (q169 : Reidx q163.stage) (q170 : (i : ShelfModel.Sample) → Matrix (q160 (q163.run (q169.run i))) (q160 (q163.run
        (q169.run i))) (q155 (q157.run (q163.run (q169.run i)))).K) (q171 : Rep q169.stage B q170) => have q173 := (fun (q172 : ShelfModel.Sample) => q164 (q169.run q172) :); have q174 := (@Transfer.Prog.models_assumeProof q169.stage
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite ρ.2) _ q74 q82 (fun i => ⟨⟨PUnit.unit, q155 (q157.run (q163.run (q169.run i)))⟩, q160 (q163.run (q169.run i))⟩) q173 (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q11 _ _ _ (Rep.reidx (Rep.reidx q156 q157) q163) q169)) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q161 q163) q169)) :);
        have q175 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K) q53 _ z.kit _ (fun i => q158 (q163.run (q169.run i))) q174 (@Rep.reidx _ q53 _ _ _ (@Rep.reidx _ q53 _ _ q158 q159 q163) q169) :);
        have q176 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q20 _ B _ q170 q175 q171 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i => q160 (q163.run (q169.run i)))
        (@Transfer.Prog.models_empty q169.stage) (Rep.reidx (Rep.reidx q161 q163) q169) :); have q178 := (Rep.reidx (Rep.reidx (Rep.reidx q156 q157) q163) q169 :); have q179 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q11 _ z.k _ (fun i => q155 (q157.run (q163.run (q169.run i)))) q177 q178 :); have q180 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q179 :);
        have q181 := (@Transfer.Prog.fits q169.stage ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K)
        (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K) ℤ) (fun (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) => @Kit.table ρ.1.1.1.1.2.K ρ.1.1.1.2 _ _
        (@Fintype.ofFinite ρ.1.1.1.2 ρ.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q20 q83 B) q84 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q155 (q157.run (q163.run (q169.run i)))⟩, q160 (q163.run
        (q169.run i))⟩, q164 (q169.run i)⟩, q158 (q163.run (q169.run i))⟩, q170 i⟩) q176 q180 :); (Transfer.doneBase q169.stage _ q181 :) :); (Transfer.discharge _ _ q20 _ _ q168 q182 :) :);
        (Transfer.dischargeProof _ _ _ q82 _ q162 q183 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q157.stage (Type 1) Type) q184 :) :); (Transfer.discharge _ _ q53 _ _ (@Transfer.Prog.rep_readType q154 _ _ _ _
        (@Transfer.Prog.models_push q154 (PUnit.{1}) _ q11 _ _ _ q155 (@Transfer.Prog.models_empty q154) q156)) q186 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q154 (Type 1) StationField) q188 :)
      have q212 := fun (q1 : ShelfModel.Stage) => have q210 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q209 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run i))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run i)) q13 (Rep.reidx q3 q7) :); have q207 := (fun
        (q9 : ShelfModel.Sample → StationField) (q10 : Rep q7.stage q12 q9) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ q9 q14 q10 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q15 :); have q206 := (fun (q17 : Reidx q7.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q17.run i))) (q2 (q7.run (q17.run i))) (q9 (q17.run i)).K) (q19 : Rep q17.stage A q18) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q10 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q3 q7) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run i))) q22 (Rep.reidx
        (Rep.reidx q3 q7) q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q24 _ A _ q18 q23 q19 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q25 :); have q205 := (fun
        (q27 : Reidx q17.stage) (q28 : ∀ (i : ShelfModel.Sample), Integral (q18 (q27.run i))) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q27.run i))))
        (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q27) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q27.run i)))) q29 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q17) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run (q27.run i))) q30 (Rep.reidx (Rep.reidx q10 q17) q27) :); have q32 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q31 :); have q204 := (fun (q33 : Reidx q27.stage) (q34 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q17.run (q27.run (q33.run i))))) (q2 (q7.run (q17.run (q27.run (q33.run i))))) (q9
        (q17.run (q27.run (q33.run i)))).K) (q35 : Rep q33.stage B q34) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q27) q33 :); have q37 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q17) q27) q33 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run (q27.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q27.run (q33.run i))))) q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q27.run (q33.run i))))) q39 q36 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q24 _ B _ q34 q40 q35 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q41 :); have q203 := (fun (q43 : Reidx q33.stage)
        (q44 : ∀ (i : ShelfModel.Sample), Integral (q34 (q43.run i))) => have q45 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ q36 q43))) :); have q201 := (fun (q46 : Reidx q43.stage) (q47 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run i)))))))) =>
        have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ (fun i => q9 (q17.run (q27.run (q33.run (q43.run (q46.run i)))))) (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ q11 _ _ _
        (@Rep.reidx _ q11 _ _ _ q37 q43) q46) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Kit ρ.2.K) _ _ q48 :); have q105 := (Rep.reidx (@Rep.reidx _ q20 _ A _ (@Rep.reidx _ q20 _ A _
        (@Rep.reidx _ q20 _ A q18 q19 q27) q33) q43) q46 :); have q200 := (fun (q50 : Reidx q46.stage) (q51 : (i : ShelfModel.Sample) → Kit (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i))))))).K)
        (q52 : Rep q50.stage z.kit q51) => have q97 := (fun (q96 : ShelfModel.Sample) => q47 (q50.run q96) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ (fun i => q9 (q17.run (q27.run (q33.run (q43.run
        (q46.run (q50.run i))))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ q37 q43) q46) q50) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _
        (fun i => q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i)))))))) q98 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q36 q43) q46) q50) :);
        have q100 := (@Transfer.Prog.models_assumeProof q50.stage ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite ρ.2) _ q74 q82 (fun i => ⟨⟨PUnit.unit, q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i))))))⟩, q2
        (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i)))))))⟩) q97 q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K) q53 _ z.kit _ q51 q100 q52 :); have q102 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i)))))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q36 q43) q46) q50) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i)))))))) q102 (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q36 q43) q46) q50) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i))))))) q103
        (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ q37 q43) q46) q50) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q24 _ A _ (fun i => q18 (q27.run (q33.run (q43.run
        (q46.run (q50.run i)))))) q104 (Rep.reidx q105 q50) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) q24 _ B _ (fun i => q34 (q43.run (q46.run (q50.run i)))) q106 (@Rep.reidx _ q20 _ B _
        (@Rep.reidx _ q20 _ B _ (@Rep.reidx _ q20 _ B q34 q35 q43) q46) q50) :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instAddElMat._proof_1 q12 q5 q5 A B) _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q20 _ (A + B) _ (fun i => q18 (q27.run (q33.run (q43.run (q46.run (q50.run i))))) + q34 (q43.run (q46.run (q50.run i)))) q101 q108 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q95) _ q109 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i => q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i))))))))
        (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q36 q43) q46) q50) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ (fun i => q9 (q17.run
        (q27.run (q33.run (q43.run (q46.run (q50.run i))))))) q112 (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ q37 q43) q46) q50) :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q150) _
        (@Transfer.Prog.models_push _ _ _ q20 q83 A _ _ q101 (Rep.reidx q105 q50)) :); have q153 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K)
        (ρ.1.2 × Arch ρ.2.K) ℤ) q84 q152 (table z A) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i)))))))⟩, q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i))))))⟩) (fun
        (i : ShelfModel.Sample) => @Kit.table ((q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i))))))).K) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i)))))))) _ _ (Fintype.ofFinite (q2 (q7.run (q17.run
        (q27.run (q33.run (q43.run (q46.run (q50.run i))))))))) (q51 i) (q18 (q27.run (q33.run (q43.run (q46.run (q50.run i))))))) q113 q151 :); have q191 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q20 _ B _ (fun i => q34 (q43.run (q46.run (q50.run i)))) q101 (@Rep.reidx _ q20 _ B _ (@Rep.reidx _ q20 _ B _ (@Rep.reidx _ q20 _ B q34 q35 q43) q46) q50) :);
        have q192 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q190) _ q191 :); have q193 := (@Transfer.Prog.models_push q50.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × Matrix (ρ.1.2 × Arch ρ.2.K)
        (ρ.1.2 × Arch ρ.2.K) ℤ) (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) q84 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K)
        (ρ.1.2 × Arch ρ.2.K) ℤ) q84 q152 (table z A)) (table z B) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) (⟨⟨PUnit.unit, q2
        (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i)))))))⟩, q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i))))))⟩) (@Kit.table ((q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i))))))).K) (q2
        (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i)))))))) _ _ (Fintype.ofFinite (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i))))))))) (q51 i) (q18 (q27.run (q33.run (q43.run (q46.run
        (q50.run i)))))))) (fun (i : ShelfModel.Sample) => @Kit.table ((q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i))))))).K) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i)))))))) _ _ (Fintype.ofFinite
        (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i))))))))) (q51 i) (q34 (q43.run (q46.run (q50.run i))))) q153 q192 :); have q194 := (Transfer.tr_eq _ _ (table z (A + B)) _ _ _ q110
        (Transfer.Prog.rep_read _ _ _ _ _ q111 _ q193) :); have q198 := (fun (q195 : ShelfModel.Sample) => have q196 := (q8 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run q195)))))) :); (q0 _ q196 _ (q28 (q33.run (q43.run (q46.run
        (q50.run q195))))) (q44 (q46.run (q50.run q195))) (q47 (q50.run q195)) (q51 q195) :) :); (Transfer.doneBase q50.stage _ (Transfer.finish _ _ q194 q198) :) :); (Transfer.discharge _ _ q53 _ _ q49 q200 :) :);
        (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ q45 q201 :) :); (Transfer.dischargeProof _ _ _ hb _ q42 q203 :) :); (Transfer.discharge _ _ q20 _ _ q32 q204 :) :);
        (Transfer.dischargeProof _ _ _ ha _ q26 q205 :) :); (Transfer.discharge _ _ q20 _ _ q16 q206 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) StationField) q207 :) :);
        (Transfer.dischargeProof _ _ _ f _ q6 q209 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q210 :)
      exact Transfer.doneClose _ _ q212); clear A B ha hb f; intro capture f capture A ha B hb capture capture)
  let := @Fintype.ofFinite _ f
  exact Kit.table_add _ ha hb

set_option maxHeartbeats 4000000 in
theorem table_mul {A B} (ha : z.OK A) (hb : z.OK B) :
    z.table (A*B) = z.table A * z.table B := by
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x9 : StationField), ∀ {x10 : Matrix capture capture x9.K}, (Integral x10) → ∀ {x12 : Matrix capture capture x9.K}, (Integral x12) → ∀ (x14 : Finite capture), ∀ (x15 : @Kit x9.K _
     (NF.kits._proof_1 ⟨PUnit.unit, x9⟩)), ∀ (x16 : Finite capture), ∀ (x17 : Finite capture), @Eq (Matrix (capture × Arch x9.K) (capture × Arch x9.K) ℤ) (@Kit.table x9.K capture _ (@table._proof_2 (@Sigma.mk (@Sigma
     ({ ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) => @Kit ρ.1.1.2.K _ (table._proof_1 ρ))) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K)
     (⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩) (@HMul.hMul (Matrix capture capture x9.K) (Matrix capture capture x9.K) (Matrix capture capture x9.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture x9.K
     (@Fintype.ofFinite capture (NF.instHMulElMatOfHFinite._proof_3 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture⟩, x9⟩, capture⟩, x16⟩, x10⟩, x12⟩)) _ _) x10 x12))) (@Fintype.ofFinite capture (@table._proof_3 (@Sigma.mk (@Sigma
     ({ ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) => @Kit ρ.1.1.2.K _ (table._proof_1 ρ))) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K)
     (⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩) (@HMul.hMul (Matrix capture capture x9.K) (Matrix capture capture x9.K) (Matrix capture capture x9.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture x9.K
     (@Fintype.ofFinite capture (NF.instHMulElMatOfHFinite._proof_3 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture⟩, x9⟩, capture⟩, x16⟩, x10⟩, x12⟩)) _ _) x10 x12)))) x15 (@HMul.hMul (Matrix capture capture x9.K) (Matrix capture capture x9.K)
     (Matrix capture capture x9.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture x9.K (@Fintype.ofFinite capture (NF.instHMulElMatOfHFinite._proof_3
     ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture⟩, x9⟩, capture⟩, x16⟩, x10⟩, x12⟩)) _ _) x10 x12)) (@HMul.hMul (Matrix (capture × Arch x9.K) (capture × Arch x9.K) ℤ) (Matrix (capture × Arch x9.K) (capture × Arch x9.K) ℤ) (Matrix
     (capture × Arch x9.K) (capture × Arch x9.K) ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (capture × Arch x9.K) (capture × Arch x9.K) (capture × Arch x9.K) ℤ (@instFintypeProd capture (Arch x9.K) (@Fintype.ofFinite capture
     (@instMulElIntGrid._proof_1 (@Sigma.mk ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) × Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.2.K)
     (ρ.1.1.1.2 × Arch ρ.1.1.2.K) ℤ) (@Sigma.mk ({ ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (⟨⟨⟨PUnit.unit, capture⟩, x9⟩, x17⟩)
     (@Kit.table x9.K capture _ (table._proof_2 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x10⟩) (@Fintype.ofFinite capture (table._proof_3 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x10⟩)) x15 x10)) (@Kit.table x9.K capture _
     (table._proof_2 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x12⟩) (@Fintype.ofFinite capture (table._proof_3 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x12⟩)) x15 x12)))) (@Embeddings.instFintypeRingHom x9.K _ ℂ _ _
     (@instMulElIntGrid._proof_2 (@Sigma.mk ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) × Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.2.K)
     (ρ.1.1.1.2 × Arch ρ.1.1.2.K) ℤ) (@Sigma.mk ({ ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (⟨⟨⟨PUnit.unit, capture⟩, x9⟩, x17⟩)
     (@Kit.table x9.K capture _ (table._proof_2 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x10⟩) (@Fintype.ofFinite capture (table._proof_3 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x10⟩)) x15 x10)) (@Kit.table x9.K capture _
     (table._proof_2 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x12⟩) (@Fintype.ofFinite capture (table._proof_3 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x12⟩)) x15 x12))))) _ _) (@Kit.table x9.K capture _ (table._proof_2
     ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x10⟩) (@Fintype.ofFinite capture (table._proof_3 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x10⟩)) x15 x10) (@Kit.table x9.K capture _ (table._proof_2
     ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x12⟩) (@Fintype.ofFinite capture (table._proof_3 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, capture⟩, x14⟩, x15⟩, x12⟩)) x15 x12)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := z.L
      let q11 := fixed StationField
      let q12 := z.k
      let q20 := mat z
      let q24 := NF.mat q12 q5 q5
      let q53 := NF.kits q12
      have q81 := Settings.finite z.toSettings
      let q84 := Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q11 Transfer.Prog.empty q12) q5
      let q92 := Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) => Kit ρ.1.1.2.K) q53 (Transfer.Prog.assumeProof
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) => Finite ρ.2) (HFinite q5) q84 q81) z.kit
      let q93 := intGrid z
      have q104 := fun (q63 : ShelfModel.Stage) => have q102 := (fun (q64 : ShelfModel.Sample → StationField) (q65 : Rep q63 q12 q64) => have q100 := (fun (q66 : Reidx q63) (q67 : (i : ShelfModel.Sample) → Kit (q64 (q66.run i)).K)
        (q68 : Rep q66.stage z.kit q67) => have q98 := (fun (q69 : ShelfModel.Sample → Type) (q70 : Rep q66.stage q5 q69) => have q71 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q5 _ q69 (@Transfer.Prog.models_empty _) q70)) :); have q96 := (fun (q72 : Reidx q66.stage) (q73 : ∀ (i : ShelfModel.Sample), Finite (q69 (q72.run i))) => have q74 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q69 (q72.run i)) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx q70 q72) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q69 (q72.run i)) q74 (Rep.reidx q70 q72) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q64 (q66.run (q72.run i))) q75 (Rep.reidx (Rep.reidx q65 q66) q72) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q76 :); have q95 := (fun (q78 : Reidx q72.stage) (q79 : (i : ShelfModel.Sample) → Matrix (q69 (q72.run (q78.run i))) (q69 (q72.run (q78.run i))) (q64 (q66.run (q72.run (q78.run i)))).K)
        (q80 : Rep q78.stage (A * B) q79) => have q83 := (fun (q82 : ShelfModel.Sample) => q73 (q78.run q82) :); have q85 := (@Transfer.Prog.models_assumeProof q78.stage ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ =>
        Finite ρ.2) _ q84 q81 (fun i => ⟨⟨PUnit.unit, q64 (q66.run (q72.run (q78.run i)))⟩, q69 (q72.run (q78.run i))⟩) q83 (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q11 _ _ _ (Rep.reidx (Rep.reidx q65 q66) q72) q78)) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q70 q72) q78)) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K) q53 _ z.kit _
        (fun i => q67 (q72.run (q78.run i))) q85 (@Rep.reidx _ q53 _ _ _ (@Rep.reidx _ q53 _ _ q67 q68 q72) q78) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q20 _ (A * B) _ q79 q86 q80 :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i => q69 (q72.run (q78.run i))) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx (Rep.reidx q70 q72) q78) :); have q89 := (Rep.reidx (Rep.reidx
        (Rep.reidx q65 q66) q72) q78 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ (fun i => q64 (q66.run (q72.run (q78.run i)))) q88 q89 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix
        (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q90 :); have q94 := (@Transfer.Prog.fits q78.stage ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K)
        (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K) (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K) ℤ) (fun (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) =>
        @Kit.table ρ.1.1.1.1.2.K ρ.1.1.1.2 _ _ (@Fintype.ofFinite ρ.1.1.1.2 ρ.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q20 q92 (A * B)) q93 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q64 (q66.run (q72.run (q78.run i)))⟩, q69 (q72.run
        (q78.run i))⟩, q73 (q78.run i)⟩, q67 (q72.run (q78.run i))⟩, q79 i⟩) q87 q91 :); (Transfer.doneBase q78.stage _ q94 :) :); (Transfer.discharge _ _ q20 _ _ q77 q95 :) :); (Transfer.dischargeProof _ _ _
        (Settings.finite z.toSettings) _ q71 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66.stage (Type 1) Type) q98 :) :); (Transfer.discharge _ _ q53 _ _ (@Transfer.Prog.rep_readType q63 _ _ _ _
        (@Transfer.Prog.models_push q63 (PUnit.{1}) _ q11 _ _ _ q64 (@Transfer.Prog.models_empty q63) q65)) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 (Type 1) StationField) q102 :)
      have q112 := @NF.instHMulElMatOfHFinite._proof_2 q12 q5 _ q5 q81 A B
      have q127 := instMulElIntGrid._proof_3 z (table z A) (table z B)
      have q164 := fun (q128 : ShelfModel.Stage) => have q162 := (fun (q129 : ShelfModel.Sample → StationField) (q130 : Rep q128 q12 q129) => have q160 := (fun (q131 : Reidx q128) (q132 : (i : ShelfModel.Sample) → Kit (q129 (q131.run i)).K)
        (q133 : Rep q131.stage z.kit q132) => have q158 := (fun (q134 : ShelfModel.Sample → Type) (q135 : Rep q131.stage q5 q134) => have q136 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ q134 (@Transfer.Prog.models_empty _) q135)) :); have q157 := (fun (q137 : Reidx q131.stage) (q138 : ∀ (i : ShelfModel.Sample), Finite (q134 (q137.run i))) =>
        have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q134 (q137.run i)) (@Transfer.Prog.models_empty q137.stage) (Rep.reidx q135 q137) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q134 (q137.run i)) q139 (Rep.reidx q135 q137) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q129 (q131.run (q137.run i))) q140 (Rep.reidx (Rep.reidx q130 q131) q137) :);
        have q142 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q141 :); have q156 := (fun (q143 : Reidx q137.stage) (q144 : (i : ShelfModel.Sample) → Matrix (q134 (q137.run (q143.run i))) (q134 (q137.run
        (q143.run i))) (q129 (q131.run (q137.run (q143.run i)))).K) (q145 : Rep q143.stage A q144) => have q147 := (fun (q146 : ShelfModel.Sample) => q138 (q143.run q146) :); have q148 := (@Transfer.Prog.models_assumeProof q143.stage
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite ρ.2) _ q84 q81 (fun i => ⟨⟨PUnit.unit, q129 (q131.run (q137.run (q143.run i)))⟩, q134 (q137.run (q143.run i))⟩) q147 (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q11 _ _ _ (Rep.reidx (Rep.reidx q130 q131) q137) q143)) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q135 q137) q143)) :);
        have q149 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K) q53 _ z.kit _ (fun i => q132 (q137.run (q143.run i))) q148 (@Rep.reidx _ q53 _ _ _ (@Rep.reidx _ q53 _ _ q132 q133 q137) q143) :);
        have q150 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q20 _ A _ q144 q149 q145 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i => q134 (q137.run (q143.run i)))
        (@Transfer.Prog.models_empty q143.stage) (Rep.reidx (Rep.reidx q135 q137) q143) :); have q152 := (Rep.reidx (Rep.reidx (Rep.reidx q130 q131) q137) q143 :); have q153 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q11 _ z.k _ (fun i => q129 (q131.run (q137.run (q143.run i)))) q151 q152 :); have q154 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q153 :);
        have q155 := (@Transfer.Prog.fits q143.stage ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K)
        (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K) ℤ) (fun (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) => @Kit.table ρ.1.1.1.1.2.K ρ.1.1.1.2 _ _
        (@Fintype.ofFinite ρ.1.1.1.2 ρ.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q20 q92 A) q93 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q129 (q131.run (q137.run (q143.run i)))⟩, q134 (q137.run
        (q143.run i))⟩, q138 (q143.run i)⟩, q132 (q137.run (q143.run i))⟩, q144 i⟩) q150 q154 :); (Transfer.doneBase q143.stage _ q155 :) :); (Transfer.discharge _ _ q20 _ _ q142 q156 :) :);
        (Transfer.dischargeProof _ _ _ q81 _ q136 q157 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q131.stage (Type 1) Type) q158 :) :); (Transfer.discharge _ _ q53 _ _ (@Transfer.Prog.rep_readType q128 _ _ _ _
        (@Transfer.Prog.models_push q128 (PUnit.{1}) _ q11 _ _ _ q129 (@Transfer.Prog.models_empty q128) q130)) q160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q128 (Type 1) StationField) q162 :)
      let q166 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q12
      have q168 := instMulElRealGrid._proof_4 z
      let q169 := Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Finite ρ.1.2) (HFinite q5) q166 q168
      have q207 := fun (q171 : ShelfModel.Stage) => have q205 := (fun (q172 : ShelfModel.Sample → StationField) (q173 : Rep q171 q12 q172) => have q203 := (fun (q174 : Reidx q171) (q175 : (i : ShelfModel.Sample) → Kit (q172 (q174.run i)).K)
        (q176 : Rep q174.stage z.kit q175) => have q201 := (fun (q177 : ShelfModel.Sample → Type) (q178 : Rep q174.stage q5 q177) => have q179 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ q177 (@Transfer.Prog.models_empty _) q178)) :); have q200 := (fun (q180 : Reidx q174.stage) (q181 : ∀ (i : ShelfModel.Sample), Finite (q177 (q180.run i))) =>
        have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q177 (q180.run i)) (@Transfer.Prog.models_empty q180.stage) (Rep.reidx q178 q180) :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q177 (q180.run i)) q182 (Rep.reidx q178 q180) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q172 (q174.run (q180.run i))) q183 (Rep.reidx (Rep.reidx q173 q174) q180) :);
        have q185 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q184 :); have q199 := (fun (q186 : Reidx q180.stage) (q187 : (i : ShelfModel.Sample) → Matrix (q177 (q180.run (q186.run i))) (q177 (q180.run
        (q186.run i))) (q172 (q174.run (q180.run (q186.run i)))).K) (q188 : Rep q186.stage B q187) => have q190 := (fun (q189 : ShelfModel.Sample) => q181 (q186.run q189) :); have q191 := (@Transfer.Prog.models_assumeProof q186.stage
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite ρ.2) _ q84 q81 (fun i => ⟨⟨PUnit.unit, q172 (q174.run (q180.run (q186.run i)))⟩, q177 (q180.run (q186.run i))⟩) q190 (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q11 _ _ _ (Rep.reidx (Rep.reidx q173 q174) q180) q186)) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q178 q180) q186)) :);
        have q192 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K) q53 _ z.kit _ (fun i => q175 (q180.run (q186.run i))) q191 (@Rep.reidx _ q53 _ _ _ (@Rep.reidx _ q53 _ _ q175 q176 q180) q186) :);
        have q193 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q20 _ B _ q187 q192 q188 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i => q177 (q180.run (q186.run i)))
        (@Transfer.Prog.models_empty q186.stage) (Rep.reidx (Rep.reidx q178 q180) q186) :); have q195 := (Rep.reidx (Rep.reidx (Rep.reidx q173 q174) q180) q186 :); have q196 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q11 _ z.k _ (fun i => q172 (q174.run (q180.run (q186.run i)))) q194 q195 :); have q197 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q196 :);
        have q198 := (@Transfer.Prog.fits q186.stage ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K)
        (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K) ℤ) (fun (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) => @Kit.table ρ.1.1.1.1.2.K ρ.1.1.1.2 _ _
        (@Fintype.ofFinite ρ.1.1.1.2 ρ.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q20 q92 B) q93 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q172 (q174.run (q180.run (q186.run i)))⟩, q177 (q180.run
        (q186.run i))⟩, q181 (q186.run i)⟩, q175 (q180.run (q186.run i))⟩, q187 i⟩) q193 q197 :); (Transfer.doneBase q186.stage _ q198 :) :); (Transfer.discharge _ _ q20 _ _ q185 q199 :) :);
        (Transfer.dischargeProof _ _ _ q81 _ q179 q200 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q174.stage (Type 1) Type) q201 :) :); (Transfer.discharge _ _ q53 _ _ (@Transfer.Prog.rep_readType q171 _ _ _ _
        (@Transfer.Prog.models_push q171 (PUnit.{1}) _ q11 _ _ _ q172 (@Transfer.Prog.models_empty q171) q173)) q203 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q171 (Type 1) StationField) q205 :)
      have q233 := fun (q1 : ShelfModel.Stage) => have q231 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q230 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run i))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run i)) q13 (Rep.reidx q3 q7) :); have q228 := (fun
        (q9 : ShelfModel.Sample → StationField) (q10 : Rep q7.stage q12 q9) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ q9 q14 q10 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q15 :); have q227 := (fun (q17 : Reidx q7.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q17.run i))) (q2 (q7.run (q17.run i))) (q9 (q17.run i)).K) (q19 : Rep q17.stage A q18) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q10 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q3 q7) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run i))) q22 (Rep.reidx
        (Rep.reidx q3 q7) q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q24 _ A _ q18 q23 q19 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q25 :); have q226 := (fun
        (q27 : Reidx q17.stage) (q28 : ∀ (i : ShelfModel.Sample), Integral (q18 (q27.run i))) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q27.run i))))
        (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q27) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q27.run i)))) q29 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q17) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run (q27.run i))) q30 (Rep.reidx (Rep.reidx q10 q17) q27) :); have q32 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q31 :); have q225 := (fun (q33 : Reidx q27.stage) (q34 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q17.run (q27.run (q33.run i))))) (q2 (q7.run (q17.run (q27.run (q33.run i))))) (q9
        (q17.run (q27.run (q33.run i)))).K) (q35 : Rep q33.stage B q34) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q27) q33 :); have q37 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q17) q27) q33 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run (q27.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q27.run (q33.run i))))) q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q27.run (q33.run i))))) q39 q36 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q24 _ B _ q34 q40 q35 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q41 :); have q224 := (fun (q43 : Reidx q33.stage)
        (q44 : ∀ (i : ShelfModel.Sample), Integral (q34 (q43.run i))) => have q45 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ q36 q43))) :); have q222 := (fun (q46 : Reidx q43.stage) (q47 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run i)))))))) =>
        have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ (fun i => q9 (q17.run (q27.run (q33.run (q43.run (q46.run i)))))) (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ q11 _ _ _
        (@Rep.reidx _ q11 _ _ _ q37 q43) q46) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Kit ρ.2.K) _ _ q48 :); have q120 := (Rep.reidx (@Rep.reidx _ q20 _ A _ (@Rep.reidx _ q20 _ A _
        (@Rep.reidx _ q20 _ A q18 q19 q27) q33) q43) q46 :); have q221 := (fun (q50 : Reidx q46.stage) (q51 : (i : ShelfModel.Sample) → Kit (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i))))))).K)
        (q52 : Rep q50.stage z.kit q51) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run i)))))))) (@Transfer.Prog.models_empty q50.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q36 q43) q46) q50) :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q54 :); have q219 := (fun (q56 : Reidx q50.stage)
        (q57 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run i)))))))))) => have q58 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q36 q43) q46) q50) q56 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run i)))))))))
        (@Transfer.Prog.models_empty q56.stage) q58 :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q59 :); have q107 := (Rep.reidx (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _
        (@Rep.reidx _ q11 _ _ _ q37 q43) q46) q50) q56 :); have q123 := (Rep.reidx (@Rep.reidx _ q20 _ B _ (@Rep.reidx _ q20 _ B _ (@Rep.reidx _ q20 _ B q34 q35 q43) q46) q50) q56 :); have q217 := (fun (q61 : Reidx q56.stage)
        (q62 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))))) => have q106 := (fun (q105 : ShelfModel.Sample) => q47 (q50.run (q56.run (q61.run q105))) :);
        have q108 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ (fun i => q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))) (@Transfer.Prog.models_empty q61.stage)
        (Rep.reidx q107 q61) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i => q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))) q108
        (@Rep.reidx _ q4 _ _ _ q58 q61) :); have q110 := (@Transfer.Prog.models_assumeProof q61.stage ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite ρ.2) _ q84 q81 (fun i => ⟨⟨PUnit.unit, q9 (q17.run (q27.run (q33.run
        (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))⟩, q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))⟩) q106 q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
        Kit ρ.1.1.2.K) q53 _ z.kit _ (fun i => q51 (q56.run (q61.run i))) q110 (@Rep.reidx _ q53 _ _ _ (@Rep.reidx _ q53 _ _ q51 q52 q56) q61) :); have q114 := (fun (q113 : ShelfModel.Sample) => q57 (q61.run q113) :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))) (@Transfer.Prog.models_empty q61.stage)
        (@Rep.reidx _ q4 _ _ _ q58 q61) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))) q115
        (Rep.reidx q58 q61) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))) q116 (Rep.reidx q107 q61) :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))) q117 (Rep.reidx q58 q61) :);
        have q119 := (@Transfer.Prog.models_assumeProof q61.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q5) q12) q5) q81 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))⟩, q2 (q7.run (q17.run
        (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))⟩, q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))⟩, q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run
        (q56.run (q61.run i)))))))))⟩) q114 q118 :); have q121 := (Rep.reidx (Rep.reidx (Rep.reidx q120 q50) q56) q61 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q24 _ A _ (fun i => q18
        (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))) q119 q121 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q24 _ B _ (fun i => q34 (q43.run (q46.run (q50.run
        (q56.run (q61.run i)))))) q122 (Rep.reidx q123 q61) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q20 _ (A * B) _ (fun (i : ShelfModel.Sample) => @HMul.hMul (Matrix (q2 (q7.run (q17.run
        (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))) (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run
        (q56.run (q61.run i))))))))).K) (Matrix (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))))
        (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))).K) (Matrix (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))) (q2 (q7.run (q17.run (q27.run (q33.run
        (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))) (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q7.run (q17.run (q27.run (q33.run
        (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run
        (q61.run i)))))))))) ((q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))).K) (Fintype.ofFinite (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))))) _ _)
        (q18 (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))) (q34 (q43.run (q46.run (q50.run (q56.run (q61.run i))))))) q111 (Transfer.Prog.rep_read _ _ _ _ _ q112 _ q124) :);
        have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q104) _ q125 :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q164) _ (@Transfer.Prog.models_push _ _ _ q20 q92 A _ _ q111 q121) :);
        have q167 := (@Transfer.Prog.models_assumeProof q61.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ q166 (instMulElRealGrid._proof_4 z) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q17.run (q27.run (q33.run
        (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))⟩, q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))⟩) q62 (@Transfer.Prog.models_push _ _ _ q11 _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q58 q61)) (Rep.reidx q107 q61)) :); have q170 := (@Transfer.Prog.models_push q61.stage ({ ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 })
        (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) q93 q169 (table z A) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))⟩, q9 (q17.run (q27.run
        (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))⟩, q62 i⟩) (fun (i : ShelfModel.Sample) => @Kit.table ((q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))).K) (q2 (q7.run (q17.run
        (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))) _ _ (Fintype.ofFinite (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))))) (q51 (q56.run (q61.run i))) (q18
        (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))) q167 q165 :); have q208 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q207) _ (@Transfer.Prog.models_push _ _ _ q20 q92 B _ _ q111
        (Rep.reidx q123 q61)) :); have q209 := (@Transfer.Prog.models_push q61.stage ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) × Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (fun ρ => Matrix
        (ρ.1.1.1.2 × Arch ρ.1.1.2.K) (ρ.1.1.1.2 × Arch ρ.1.1.2.K) ℤ) q93 (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 } (fun
        (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) q93 q169 (table z A)) (table z B) (fun (i : ShelfModel.Sample) => @Sigma.mk
        ({ ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (⟨⟨⟨PUnit.unit, q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run
        (q61.run i)))))))))⟩, q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))⟩, q62 i⟩) (@Kit.table ((q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))).K) (q2 (q7.run
        (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))) _ _ (Fintype.ofFinite (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))))) (q51 (q56.run (q61.run i)))
        (q18 (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))) (fun (i : ShelfModel.Sample) => @Kit.table ((q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))).K) (q2 (q7.run
        (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i)))))))))) _ _ (Fintype.ofFinite (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run i))))))))))) (q51 (q56.run (q61.run i)))
        (q34 (q43.run (q46.run (q50.run (q56.run (q61.run i))))))) q170 q208 :); have q210 := (Transfer.tr_eq _ _ (table z (A * B)) _ _ _ q126 (Transfer.Prog.rep_read _ _ _ _ _ q127 _ q209) :);
        have q215 : (∀ (q211 : ShelfModel.Sample), @Eq (Matrix (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))) × Arch (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run
          (q61.run q211))))))))).K) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))) × Arch (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))).K) ℤ)
          (@Kit.table ((q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))).K) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211)))))))))) _ _ (Fintype.ofFinite (q2
          (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))))) (q51 (q56.run (q61.run q211))) (@HMul.hMul (Matrix (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run
          (q61.run q211)))))))))) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211)))))))))) (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))).K) (Matrix (q2
          (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211)))))))))) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211)))))))))) (q9 (q17.run (q27.run (q33.run
          (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))).K) (Matrix (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211)))))))))) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run
          (q50.run (q56.run (q61.run q211)))))))))) (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q7.run (q17.run (q27.run (q33.run (q43.run
          (q46.run (q50.run (q56.run (q61.run q211)))))))))) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211)))))))))) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run
          (q61.run q211)))))))))) ((q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))).K) (Fintype.ofFinite (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run
          (q61.run q211))))))))))) _ _) (q18 (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211)))))))) (q34 (q43.run (q46.run (q50.run (q56.run (q61.run q211)))))))) (@HMul.hMul (Matrix (q2 (q7.run (q17.run (q27.run
          (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))) × Arch (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))).K) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run
          (q50.run (q56.run (q61.run q211))))))))) × Arch (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))).K) ℤ) (Matrix (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run
          (q61.run q211))))))))) × Arch (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))).K) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))) × Arch
          (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))).K) ℤ) (Matrix (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))) × Arch (q9 (q17.run (q27.run
          (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))).K) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))) × Arch (q9 (q17.run (q27.run (q33.run (q43.run (q46.run
          (q50.run (q56.run (q61.run q211))))))))).K) ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))) × Arch (q9 (q17.run (q27.run (q33.run
          (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))).K) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))) × Arch (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run
          (q56.run (q61.run q211))))))))).K) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))) × Arch (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run
          (q61.run q211))))))))).K) ℤ (@instFintypeProd (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211)))))))))) (Arch (q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run
          (q61.run q211))))))))).K) (Fintype.ofFinite (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))))) _) _ _) (@Kit.table ((q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run
          (q56.run (q61.run q211))))))))).K) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211)))))))))) _ _ (Fintype.ofFinite (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run
          (q61.run q211))))))))))) (q51 (q56.run (q61.run q211))) (q18 (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))) (@Kit.table ((q9 (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run
          (q61.run q211))))))))).K) (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run (q61.run q211)))))))))) _ _ (Fintype.ofFinite (q2 (q7.run (q17.run (q27.run (q33.run (q43.run (q46.run (q50.run (q56.run
          (q61.run q211))))))))))) (q51 (q56.run (q61.run q211))) (q34 (q43.run (q46.run (q50.run (q56.run (q61.run q211))))))))) := (fun (q211 : ShelfModel.Sample) => let q212 := (q50.run (q56.run (q61.run q211)) :); let q213 := (q33.run
        (q43.run (q46.run q212)) :); (q0 _ (q8 (q17.run (q27.run q213))) _ (q28 q213) (q44 (q46.run q212)) (q47 q212) (q51 (q56.run (q61.run q211))) (q57 (q61.run q211)) (q62 q211) :) :); (Transfer.doneBase q61.stage _
        (Transfer.finish _ _ q210 q215) :) :); (Transfer.dischargeProof _ _ _ (id (instMulElRealGrid._proof_4 z)) _ (Transfer.tr_fact (IsHFinite q5) _ q60) q217 :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _
        (Transfer.tr_fact (IsHFinite q5) _ q55) q219 :) :); (Transfer.discharge _ _ q53 _ _ q49 q221 :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ q45 q222 :) :);
        (Transfer.dischargeProof _ _ _ hb _ q42 q224 :) :); (Transfer.discharge _ _ q20 _ _ q32 q225 :) :); (Transfer.dischargeProof _ _ _ ha _ q26 q226 :) :); (Transfer.discharge _ _ q20 _ _ q16 q227 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) StationField) q228 :) :); (Transfer.dischargeProof _ _ _ f _ q6 q230 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q231 :)
      exact Transfer.doneClose _ _ q233); clear A B ha hb f; intro capture f capture A ha B hb capture capture capture capture)
  let := @Fintype.ofFinite _ f
  exact Kit.table_mul _ ha hb

theorem table_natMat (d : ℕˢ) : z.table (z.natMat d) = d • (1 : z.intGrid) := by
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x6 : StationField), ∀ (x7 : Finite capture), ∀ (x8 : @Kit x6.K _ (NF.kits._proof_1 ⟨PUnit.unit, x6⟩)), ∀ (x9 : ℕ), @Eq (Matrix (capture × Arch x6.K) (capture × Arch x6.K) ℤ)
     (@Kit.table x6.K capture _ (@table._proof_2 (@Sigma.mk (@Sigma ({ ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) => @Kit ρ.1.1.2.K _
     (table._proof_1 ρ))) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (⟨⟨⟨⟨PUnit.unit, x6⟩, capture⟩, x7⟩, x8⟩) (@HSMul.hSMul x6.K (Matrix capture capture x6.K) (Matrix capture capture x6.K) _ (Nat.cast x9) 1))) (@Fintype.ofFinite capture
     (@table._proof_3 (@Sigma.mk (@Sigma ({ ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) => @Kit ρ.1.1.2.K _ (table._proof_1 ρ))) (fun ρ =>
     Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (⟨⟨⟨⟨PUnit.unit, x6⟩, capture⟩, x7⟩, x8⟩) (@HSMul.hSMul x6.K (Matrix capture capture x6.K) (Matrix capture capture x6.K) _ (Nat.cast x9) 1)))) x8 (@HSMul.hSMul x6.K (Matrix capture capture x6.K)
     (Matrix capture capture x6.K) _ (Nat.cast x9) 1)) (x9 • 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.L
      let q10 := fixed StationField
      let q11 := z.k
      let q18 := NF.kits q11
      let q41 := Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q10 Transfer.Prog.empty q11) q4
      have q49 := Settings.finite z.toSettings
      have q60 := fun (q21 : ShelfModel.Stage) => have q58 := (fun (q22 : ShelfModel.Sample → StationField) (q23 : Rep q21 q11 q22) => have q56 := (fun (q24 : Reidx q21) (q25 : (i : ShelfModel.Sample) → Kit (q22 (q24.run i)).K)
        (q26 : Rep q24.stage z.kit q25) => have q54 := (fun (q27 : ShelfModel.Sample → Type) (q28 : Rep q24.stage q4 q27) => have q29 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q4 _ q27 (@Transfer.Prog.models_empty _) q28)) :); have q52 := (fun (q30 : Reidx q24.stage) (q31 : ∀ (i : ShelfModel.Sample), Finite (q27 (q30.run i))) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q4 _ (fun i => q27 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q28 q30) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q27
        (q30.run i)) q32 (Rep.reidx q28 q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ q11 _ (fun i => q22 (q24.run (q30.run i))) q33 (Rep.reidx (Rep.reidx q23 q24) q30) :);
        have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q34 :); have q51 := (fun (q36 : Reidx q30.stage) (q37 : (i : ShelfModel.Sample) → Matrix (q27 (q30.run (q36.run i))) (q27 (q30.run (q36.run i)))
        (q22 (q24.run (q30.run (q36.run i)))).K) (q38 : Rep q36.stage (natMat z d) q37) => have q40 := (fun (q39 : ShelfModel.Sample) => q31 (q36.run q39) :); have q42 := (@Transfer.Prog.models_assumeProof q36.stage
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite ρ.2) _ q41 (Settings.finite z.toSettings) (fun i => ⟨⟨PUnit.unit, q22 (q24.run (q30.run (q36.run i)))⟩, q27 (q30.run (q36.run i))⟩) q40
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q10 _ _ _ (Rep.reidx (Rep.reidx q23 q24) q30) q36)) (@Rep.reidx _ _ _ _ _
        (Rep.reidx q28 q30) q36)) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K) q18 _ z.kit _ (fun i => q25 (q30.run (q36.run i))) q42 (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ q25 q26 q30) q36) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (mat z) _ (natMat z d) _ q37 q43 q38 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q27
        (q30.run (q36.run i))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx q28 q30) q36) :); have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q24) q30) q36 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q10 _ z.k _ (fun i => q22 (q24.run (q30.run (q36.run i)))) q45 q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q47 :);
        have q50 := (@Transfer.Prog.fits q36.stage ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K)
        (ρ.1.1.1.2 × Arch ρ.1.1.1.1.2.K) ℤ) (fun (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) => @Kit.table ρ.1.1.1.1.2.K ρ.1.1.1.2 _ _
        (@Fintype.ofFinite ρ.1.1.1.2 ρ.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (mat z) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 } (fun
        (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) => Kit ρ.1.1.2.K) q18 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) =>
        Finite ρ.2) (HFinite q4) q41 q49) z.kit) (natMat z d)) (intGrid z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q22 (q24.run (q30.run (q36.run i)))⟩, q27 (q30.run (q36.run i))⟩, q31 (q36.run i)⟩, q25 (q30.run (q36.run i))⟩, q37 i⟩) q44 q48 :);
        (Transfer.doneBase q36.stage _ q50 :) :); (Transfer.discharge _ _ (mat z) _ _ q35 q51 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ q29 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q24.stage (Type 1) Type) q54 :) :); (Transfer.discharge _ _ q18 _ _ (@Transfer.Prog.rep_readType q21 _ _ _ _ (@Transfer.Prog.models_push q21 (PUnit.{1}) _ q10 _ _ _ q22
        (@Transfer.Prog.models_empty q21) q23)) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 1) StationField) q58 :)
      have q67 := NF.instSMulElKMat._proof_1 q11 q4 q4 (NF.nn q11 d) 1
      have q99 := fun (q1 : ShelfModel.Stage) => have q97 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q96 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q12 := (Transfer.tr_fact (IsHFinite q4) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q6))) :); have q94 := (fun (q8 : ShelfModel.Sample → StationField)
        (q9 : Rep q6.stage q11 q8) => have q92 := (fun (q13 : Reidx q6.stage) (q14 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run (q13.run i)))) => have q90 := (fun (q15 : Reidx q13.stage) (q16 : (i : ShelfModel.Sample) → Kit (q8 (q13.run
        (q15.run i))).K) (q17 : Rep q15.stage z.kit q16) => have q62 := (fun (q61 : ShelfModel.Sample) => q14 (q15.run q61) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ z.k _ (fun i => q8 (q13.run (q15.run i)))
        (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q9 q13) q15) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q6.run (q13.run (q15.run i)))) q63 (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q6) q13) q15) :); have q65 := (@Transfer.Prog.models_assumeProof q15.stage ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite ρ.2) _ q41 q49 (fun i => ⟨⟨PUnit.unit, q8 (q13.run (q15.run i))⟩, q2
        (q6.run (q13.run (q15.run i)))⟩) q62 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K) q18 _ z.kit _ q16 q65 q17 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ q11 _ (fun i => q8
        (q13.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q9 q13) q15) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q13.run
        (q15.run i)))) q69 (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q15) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q13.run (q15.run i)))) q70 (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q6) q13) q15) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q11 q4) _ (@Transfer.Prog.models_push _ _ _ q10 _ q11 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q15)) (Rep.reidx (Rep.reidx q9 q13) q15)) :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (instOneElIntGrid._proof_1 z) _
        (@Transfer.Prog.models_push _ _ _ q10 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q15)) (Rep.reidx (Rep.reidx q9 q13) q15)) :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q6.run (q13.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q15) :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ z.k _ (fun i => q8 (q13.run (q15.run i))) q78 (Rep.reidx (Rep.reidx q9 q13) q15) :); have q88 := (fun (q19 : ShelfModel.Sample → ℕ)
        (q20 : Rep q15.stage d q19) => have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q11 d) _ (@Transfer.Prog.models_push _ _ _ _ _ d _ q19 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q10 _ q11 _ _
        (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q9 q13) q15)) q20) :); have q72 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K) (NF.K q11)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q10 Transfer.Prog.empty q11) q4) q4) (NF.nn q11 d) (fun i => ⟨⟨⟨PUnit.unit, q8 (q13.run (q15.run i))⟩, q2 (q6.run (q13.run (q15.run i)))⟩, q2 (q6.run (q13.run (q15.run i)))⟩)
        (fun i => Nat.cast (q19 i)) q71 q68 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (NF.mat q11 q4 q4) _ 1 _ (fun i => 1) q72 q73 :); have q75 := (@Transfer.Prog.models_push q15.stage
        ((ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) × Kit ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (mat z)
        (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × StationField) × Type // Finite ρ.2 }) => Kit ρ.1.1.2.K) q18 (Transfer.Prog.assumeProof
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) => Finite ρ.2) (HFinite q4) q41 q49) z.kit) (natMat z d) (fun i => ⟨⟨⟨⟨PUnit.unit, q8 (q13.run (q15.run i))⟩, q2 (q6.run (q13.run
        (q15.run i)))⟩, q14 (q15.run i)⟩, q16 i⟩) (fun (i : ShelfModel.Sample) => @HSMul.hSMul ((q8 (q13.run (q15.run i))).K) (Matrix (q2 (q6.run (q13.run (q15.run i)))) (q2 (q6.run (q13.run (q15.run i)))) (q8 (q13.run (q15.run i))).K)
        (Matrix (q2 (q6.run (q13.run (q15.run i)))) (q2 (q6.run (q13.run (q15.run i)))) (q8 (q13.run (q15.run i))).K) _ (Nat.cast (q19 i)) 1) q66 (Transfer.Prog.rep_read _ _ _ _ _ q67 _ q74) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q60) _ q75 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ q19 q79 q20 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K)
        (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (intGrid z) _ 1 _ (fun i => 1) q80 q77 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (instSMulElFixedNatIntGrid._proof_1 z d 1) _ q81 :); have q83 := (Transfer.tr_eq _ _ (table z
        (natMat z d)) _ _ _ q76 q82 :); have q86 := (fun (q84 : ShelfModel.Sample) => q0 _ (q7 (q13.run (q15.run q84))) (q8 (q13.run (q15.run q84))) (q14 (q15.run q84)) (q16 q84) (q19 q84) :); (Transfer.doneBase q15.stage _
        (Transfer.finish _ _ q83 q86) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q88 :) :); (Transfer.discharge _ _ q18 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q10 _ _ q8 q9 q13))) q90 :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ q12 q92 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q6.stage (Type 1) StationField) q94 :) :); (Transfer.dischargeProof _ _ _ f _ q5 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q97 :)
      exact Transfer.doneClose _ _ q99); clear d f; intro capture f capture capture capture d)
  let := @Fintype.ofFinite _ f
  exact Kit.table_nat _

end Params

namespace GridMotor

variable {z : Chassis} (g : GridMotor z)

theorem legal_slide : Legal g.slide := by unfold slide; exact fun I => plot_fun fun J r x a => Plot.app (g.legal_strut J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × StationField) × ℕ) × Matrix
  (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.2.K) (ρ.1.1.1.2 × Arch ρ.1.1.2.K) ℤ) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × StationField) × ℕ)
  (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField)
  (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty z.toSettings.12) z.toAmbient.1) J) ‹Plot x›) (legal_auto 1 J)))

theorem strut_table {A} (ha : z.OK A) : g.strut (z.table A) = z.track A :=
  g.strut_track (z.represents_iff.mpr ⟨ha,rfl⟩)

theorem slide_track (d : ℕˢ) : g.slide d = z.track (z.natMat d) := by
  rw [← g.strut_table (z.ok_natMat d), z.table_natMat]
  rfl

theorem strut_zero : g.strut 0 = 0 := by
  have h := g.strut_add 0 0
  rw [show (0:z.intGrid)+0=0 by (suffices q0 : ∀ (capture : Type), ∀ (x5 : StationField), @Eq (Matrix (capture × Arch x5.K) (capture × Arch x5.K) ℤ) (0 + 0) 0 from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 z.L q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                      (GermKit.U.standard Type) _ z.L _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q15 := (fun (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 z.k q4) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (Params.instZeroElIntGrid._proof_1 z.toParams) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :);
                                      have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q4 q7 q5 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K)
                                      (ρ.1.2 × Arch ρ.2.K) ℤ) (Params.intGrid z.toParams) _ 0 _ (fun i => 0) q8 q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ)
                                      (Params.intGrid z.toParams) _ 0 _ (fun i => 0) q9 q6 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.instAddElIntGrid._proof_1 z.toParams 0 0) _ q10 :); have q13 := (fun
                                      (q12 : ShelfModel.Sample) => q0 (q2 q12) (q4 q12) :); have q14 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q11 q6) q13 :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                      (@Transfer.tr_std q1 (Type 1) StationField) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q17 :)
                                    exact Transfer.doneClose _ _ q19); intro capture capture); simp] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem strut_sub (M N) : g.strut (M-N) = g.strut M - g.strut N := by
  rw [eq_sub_iff_add_eq, ←g.strut_add]
  congr 1
  (suffices q0 : ∀ (capture : Type) (capture_1 : StationField) (M N : Matrix (capture × Arch capture_1.K) (capture × Arch capture_1.K) ℤ), M - N + N = M from (by
      set_option backward.isDefEq.respectTransparency false in
      let q12 := Params.intGrid z.toParams
      have q19 := Params.instAddElIntGrid._proof_1 z.toParams (M - N) N
      have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 z.L q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q34 := (fun (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 z.k q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q7 :); have q33 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Matrix (q2 (q9.run i) × Arch (q4 (q9.run i)).K) (q2
        (q9.run i) × Arch (q4 (q9.run i)).K) ℤ) (q11 : Rep q9.stage M q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
        (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q4 (q9.run i)) q13 (Rep.reidx q5 q9) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix
        (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q14 :); have q32 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → Matrix (q2 (q9.run (q16.run i)) × Arch (q4 (q9.run (q16.run i))).K) (q2 (q9.run (q16.run i)) × Arch
        (q4 (q9.run (q16.run i))).K) ℤ) (q18 : Rep q16.stage N q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage)
        (Rep.reidx (Rep.reidx q3 q9) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q4 (q9.run (q16.run i))) q20 (Rep.reidx (Rep.reidx q5 q9) q16) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) q12 _ M _ (fun i => q10 (q16.run i)) q21 (Rep.reidx q11 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Matrix
        (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) q12 _ N _ q17 q22 q18 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.instSubElIntGrid._proof_1 z.toParams M N) _ q23 :); have q25 := (Transfer.Prog.models_push _
        (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) q12 _ (M - N) _ (fun i => q10 (q16.run i) - q17 i) q21 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K)
        (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) q12 _ N _ q17 q25 q18 :); have q27 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q26) (Rep.reidx q11 q16) :); have q30 := (fun (q28 : ShelfModel.Sample) => q0 (q2 (q9.run
        (q16.run q28))) (q4 (q9.run (q16.run q28))) (q10 (q16.run q28)) (q17 q28) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q27 q30) :) :); (Transfer.discharge _ _ q12 _ _ q15 q32 :) :);
        (Transfer.discharge _ _ q12 _ _ q8 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q36 :)
      exact Transfer.doneClose _ _ q38); clear M N; intro capture capture M N); simp

theorem strut_smul (d : ℕˢ) (M) :
    g.strut (d • M) = (g.slide d).comp (g.strut M) := by
  rw [slide, ←g.strut_mul]
  congr 1
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x8 : StationField), ∀ (x9 : ℕ), ∀ (x10 : Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ), ∀ (x11 : Finite capture), @Eq (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ)
     (x9 • x10) (@HMul.hMul (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
     (capture × Arch x8.K) (capture × Arch x8.K) (capture × Arch x8.K) ℤ (@instFintypeProd capture (Arch x8.K) (@Fintype.ofFinite capture (Params.instMulElIntGrid._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x11⟩, x9 • 1⟩, x10⟩))
     (@Embeddings.instFintypeRingHom x8.K _ ℂ _ _ (Params.instMulElIntGrid._proof_2 ⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x11⟩, x9 • 1⟩, x10⟩))) _ _) (x9 • 1) x10) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.toParams
      let q5 := q4.L
      let q19 := Params.intGrid q4
      have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q46 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run i))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q4.L _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q44 := (fun (q9 : ShelfModel.Sample → StationField) (q10 : Rep q7.stage q4.k q9) =>
        have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q9 q13 q10 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q14 :);
        have q42 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q7.stage d q11) => have q41 := (fun (q16 : Reidx q7.stage) (q17 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q16.run i)) × Arch (q9 (q16.run i)).K) (q2 (q7.run
        (q16.run i)) × Arch (q9 (q16.run i)).K) ℤ) (q18 : Rep q16.stage M q17) => have q20 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q5 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q7) q16))) :); have q39 := (fun (q21 : Reidx q16.stage) (q22 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q16.run (q21.run i))))) =>
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ (fun i => q2 (q7.run (q16.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q16) q21) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q9 (q16.run (q21.run i))) q23 (Rep.reidx (Rep.reidx q10 q16) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ d _ (fun i => q11 (q16.run (q21.run i))) q24 (Rep.reidx (Rep.reidx q12 q16) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) q19 _ M _ (fun i => q17
        (q21.run i)) q25 (@Rep.reidx _ q19 _ M q17 q18 q21) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.instSMulElFixedNatIntGrid._proof_1 q4 d M) _ q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.instOneElIntGrid._proof_1 q4) _ q24 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) q19 _ 1 _ (fun i => 1) q25 q28 :);
        have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.instSMulElFixedNatIntGrid._proof_1 q4 d 1) _ q29 :); have q31 := (@Transfer.Prog.models_assumeProof q21.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ =>
        Finite ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q5) q4.k)
        (Params.instMulElRealGrid._proof_4 q4) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q16.run (q21.run i)))⟩, q9 (q16.run (q21.run i))⟩) q22 q24 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K)
        (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) q19 _ (d • 1) _ (fun i => q11 (q16.run (q21.run i)) • 1) q31 q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.2.K) (ρ.1.1.1.2 × Arch ρ.1.1.2.K) ℤ) q19 _ M _
        (fun i => q17 (q21.run i)) q32 (@Rep.reidx _ q19 _ M q17 q18 q21) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.instMulElIntGrid._proof_3 q4 (d • 1) M) _ q33 :); have q37 := (fun (q35 : ShelfModel.Sample) => q0 _ (q8
        (q16.run (q21.run q35))) (q9 (q16.run (q21.run q35))) (q11 (q16.run (q21.run q35))) (q17 (q21.run q35)) (q22 q35) :); have q38 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q27 q34) q37 :);
        (Transfer.doneBase q21.stage _ q38 :) :); (Transfer.dischargeProof _ _ _ (id (Params.instMulElRealGrid._proof_4 q4)) _ q20 q39 :) :); (Transfer.discharge _ _ q19 _ _ q15 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q7.stage Type ℕ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) StationField) q44 :) :); (Transfer.dischargeProof _ _ _ f _ q6 q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :)
      exact Transfer.doneClose _ _ q49); clear d M f; intro capture f capture d M capture)
  let := @Fintype.ofFinite _ f
  rw [Matrix.smul_mul, Matrix.one_mul]

theorem strut_smul' (d : ℕˢ) (M) :
    g.strut (d • M) = (g.strut M).comp (g.slide d) := by
  rw [slide, ←g.strut_mul]
  congr 1
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x8 : StationField), ∀ (x9 : ℕ), ∀ (x10 : Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ), ∀ (x11 : Finite capture), @Eq (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ)
     (x9 • x10) (@HMul.hMul (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
     (capture × Arch x8.K) (capture × Arch x8.K) (capture × Arch x8.K) ℤ (@instFintypeProd capture (Arch x8.K) (@Fintype.ofFinite capture (Params.instMulElIntGrid._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x11⟩, x10⟩, x9 • 1⟩))
     (@Embeddings.instFintypeRingHom x8.K _ ℂ _ _ (Params.instMulElIntGrid._proof_2 ⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x11⟩, x10⟩, x9 • 1⟩))) _ _) x10 (x9 • 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.toParams
      let q5 := q4.L
      let q19 := Params.intGrid q4
      have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q46 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run i))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q4.L _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q44 := (fun (q9 : ShelfModel.Sample → StationField) (q10 : Rep q7.stage q4.k q9) =>
        have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q9 q13 q10 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q14 :);
        have q42 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q7.stage d q11) => have q41 := (fun (q16 : Reidx q7.stage) (q17 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q16.run i)) × Arch (q9 (q16.run i)).K) (q2 (q7.run
        (q16.run i)) × Arch (q9 (q16.run i)).K) ℤ) (q18 : Rep q16.stage M q17) => have q20 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q5 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q7) q16))) :); have q39 := (fun (q21 : Reidx q16.stage) (q22 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q16.run (q21.run i))))) =>
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ (fun i => q2 (q7.run (q16.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q16) q21) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q9 (q16.run (q21.run i))) q23 (Rep.reidx (Rep.reidx q10 q16) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ d _ (fun i => q11 (q16.run (q21.run i))) q24 (Rep.reidx (Rep.reidx q12 q16) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) q19 _ M _ (fun i => q17
        (q21.run i)) q25 (@Rep.reidx _ q19 _ M q17 q18 q21) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.instSMulElFixedNatIntGrid._proof_1 q4 d M) _ q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.instOneElIntGrid._proof_1 q4) _ q24 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) q19 _ 1 _ (fun i => 1) q25 q28 :);
        have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.instSMulElFixedNatIntGrid._proof_1 q4 d 1) _ q29 :); have q31 := (@Transfer.Prog.models_assumeProof q21.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ =>
        Finite ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q5) q4.k)
        (Params.instMulElRealGrid._proof_4 q4) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q16.run (q21.run i)))⟩, q9 (q16.run (q21.run i))⟩) q22 q24 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K)
        (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) q19 _ M _ (fun i => q17 (q21.run i)) q31 (Rep.reidx q18 q21) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.2.K) (ρ.1.1.1.2 × Arch ρ.1.1.2.K) ℤ) q19 _ (d • 1) _
        (fun i => q11 (q16.run (q21.run i)) • 1) q32 q30 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.instMulElIntGrid._proof_3 q4 M (d • 1)) _ q33 :); have q37 := (fun (q35 : ShelfModel.Sample) => q0 _ (q8 (q16.run
        (q21.run q35))) (q9 (q16.run (q21.run q35))) (q11 (q16.run (q21.run q35))) (q17 (q21.run q35)) (q22 q35) :); have q38 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q27 q34) q37 :); (Transfer.doneBase q21.stage _ q38 :) :);
        (Transfer.dischargeProof _ _ _ (id (Params.instMulElRealGrid._proof_4 q4)) _ q20 q39 :) :); (Transfer.discharge _ _ q19 _ _ q15 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q42 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) StationField) q44 :) :); (Transfer.dischargeProof _ _ _ f _ q6 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :)
      exact Transfer.doneClose _ _ q49); clear d M f; intro capture f capture d M capture)
  let := @Fintype.ofFinite _ f
  rw [Matrix.mul_smul, Matrix.mul_one]

end GridMotor

end OAI.NumberTheory.RankCircuits.Square
