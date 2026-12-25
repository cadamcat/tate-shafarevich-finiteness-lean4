-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Cue

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open Keys Flag
variable {c : Clock G} {I D A : NSA.Obj.{0}} {X Z : C.Obj}
variable {m k : ℕˢ} [G.Small (HFin m)] [G.Small (HFin k)]

theorem Rig.Laser.error_nonneg {r : Rig I D c X Z} {P p h} [Nonempty D] (L : r.Laser P p h) :
    0 ≤ h :=
  le_trans (add_nonneg (sub_nonneg.mpr (Sub.dim_mono le_top)) (Sub.dim_nonneg _))
    (L.loss Classical.ofNonempty)

def monoRow (T : A ⟶ᵢ Play I D) : A ⟶ᵢ Choir I D 1 :=
  @Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ))) (fun
    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ))) => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (@Fin (@OfNat.ofNat ℕ
    (nat_lit 1) One.toOfNat1)) → ℕ → (delta% (delta% (delta% ρ.1).1).2) × (((delta% (delta% ρ.1).2) → ℝ) → ℤ)) (fun ρ a x x_1 => (delta% ρ.2) a) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ =>
    (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ)) (Arr A (Play I D)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) D) I) T) (Arr A (Choir I D 1)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       let q11 := Arr I (fixed ℝ)
       have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q48 := (fun (q5 : ShelfModel.Sample → Type) (q6 : NSA.Rep q1 D q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q46 := (fun
         (q7 : ShelfModel.Sample → Type) (q8 : NSA.Rep q1 I q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
         (fixed ℝ) _ (fun i => ℝ) q12 (@Transfer.tr_std q1 Type ℝ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q7 i → ℝ)
         (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q15 (@Transfer.tr_std q1 Type ℤ) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr q11 (fixed ℤ)) _ (fun i => (q7 i → ℝ) → ℤ) q10 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Play I D) _ (fun i => q5 i × ((q7 i → ℝ) → ℤ)) q9 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q44 := (fun (q22 : Reidx q1)
         (q23 : (i : ShelfModel.Sample) → q2 (q22.run i) → q5 (q22.run i) × ((q7 (q22.run i) → ℝ) → ℤ)) (q24 : NSA.Rep q22.stage T q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q22.run i))
         (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q5 (q22.run i)) q25 (Rep.reidx q6 q22) :); have q27 := (Transfer.Prog.models_push _
         (fun ρ => Type) q4 _ I _ (fun i => q7 (q22.run i)) q26 (Rep.reidx q8 q22) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Arr A (Play I D)) _ T _ q23 q27 q24 :);
         have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin 1) _ (fun i => Fin 1) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
         (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std _ ℕ _))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q22.stage)
         (@Transfer.tr_std q22.stage Type ℕ) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q5 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q6 q22) :);
         have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q7 (q22.run i) → ℝ) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q8 q22)) (@Transfer.tr_std _ Type ℝ))) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _
         (fun i => ℤ) q32 (@Transfer.tr_std q22.stage Type ℤ) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr q11 (fixed ℤ)) _ (fun i => (q7
         (q22.run i) → ℝ) → ℤ) q31 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Play I D) _ (fun i => q5 (q22.run i) × ((q7
         (q22.run i) → ℝ) → ℤ)) q30 q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr (fixed ℕ) (Play I D)) _ (fun i => ℕ → q5
         (q22.run i) × ((q7 (q22.run i) → ℝ) → ℤ)) q29 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Choir I D 1) _ (fun i =>
         Fin 1 → ℕ → q5 (q22.run i) × ((q7 (q22.run i) → ℝ) → ℤ)) q25 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q43 := (@Transfer.Prog.fits q22.stage
         ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) (fun ρ => ρ.1.1.1.2 → Fin 1 → ℕ → ρ.1.1.2 × ((ρ.1.2 → ℝ) → ℤ)) (fun ρ a x x_1 => ρ.2 a) (Transfer.Prog.push
         ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Arr A (Play I D)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) D) I) T) (Arr A (Choir I D 1)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q22.run i)⟩, q5 (q22.run i)⟩, q7
         (q22.run i)⟩, q23 i⟩) q28 q42 :); (Transfer.doneBase q22.stage _ q43 :) :); (Transfer.discharge _ _ (Arr A (Play I D)) _ _ q21 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q46 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :)
       exact Transfer.doneClose _ _ q52))

/-- Repeat one Phase entry across columns. One-step interval benchmark
only tests a single column. -/
theorem first_row {P ε} [c.Fast] [G.Small (HFin 1)] (ok : OK c P)
    (i : Short c I) (d : Short c D) (s : Supply c V)
    (pos : 0 < ε) (low : 1 ≼ₐ[c.d] ε) :
    ∃ T : Draw c (Choir I D 1), Ticketed V P ε T := by
  obtain ⟨T,good⟩ := phase ok i d s pos low
  have := d.slim.ne
  let S : Draw c (Choir I D 1) := ⟨T.U,T.slim,monoRow T.read⟩
  refine ⟨S,?_⟩
  intro k _ _ X Z embed r p h L U stable v
  rw [hnatCast_one,Scale.res_one,one_mul,cool_one (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto (Stage X k) J)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto (Stage X k) J))
    (Plot.app (Plot.app (legal_band X J) ‹Plot x›) (legal_auto v J))) (legal_auto U J))) L.nonneg L.le_one _ _,diagonal,
    bot_inf_eq,Sub.dim_bot,mul_zero,zero_add]
  rcases em (hval v = 0) with e|e
  · rw [band,empty X e,bot_inf_eq,bot_inf_eq,Sub.dim_bot,mul_zero]
    (suffices q0 : ∀ (i : NSA.Obj.El S.U), AlmostLE (Clock.d c) (0 - Sub.dim (Hom.image (Rig.run r k (ieval S.read i)) U)) (h + ε) from (by
        rename_i qi1 qi2 _
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @instHFiniteOfTestable _ (@Ticketed._proof_1 G c I D 1 S)
        have q2 := @Ticketed._proof_2 G c I D 1 S
        have q3 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif S.U)) (@instTestableU G c (Choir I D 1) S)
        have q4 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q3) 0 rfl
        have q15 := fun (q5 : Probe) (q6 : NSA.Obj.El q5.obj → NSA.Obj.El S.U) (q7 : Plot q6) => have q8 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage Z 1) q5 :); have q9 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C)
          (Stage X k) q5 :); have q10 := (Plot.app (Plot.app (@Hom.legal_image G kx C q5) q9) q8 :); have q11 := (Plot.app (@legal_ieval_const S.U (Choir I D 1) S.read q5) q7 :); have q12 := (Plot.app
          (@Rig.legal_run _ kx C c X Z I D r _ qi1 _ qi2 q5) q11 :); have q13 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) U q5 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q5) q8) (Plot.app (Plot.app q10 q12) q13) :)
        have q16 := @legal_fun (NSA.Obj.El S.U) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn S.U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (Hom.image
          (Rig.run r k (ieval S.read i)) U)) q15
        have q17 := @instModMassMeasure S.U G (HDist.unif S.U)
        have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S.U) ravg (instSummatorRElReval (HDist.measure (HDist.unif S.U))) (fun i => Sub.dim (Hom.image (Rig.run r k (ieval S.read i)) U)) q16
        have q19 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q3) (h + ε) rfl
        have q20 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
        have q21 := @instSupportSupp S.U (HDist.measure (HDist.unif S.U))
        have q22 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q3 q17 _ q21
        have q23 := @Scale.instIsStrictOrderedRingR G
        have q24 := @instDisplayRElRexpectOfNat _ G _ q3
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ (Sums.sub _ q4 q18) q19 q20 q0)); intro
    exact AlmostLE.of_le ((sub_le_self _ (Sub.dim_nonneg _)).trans (add_nonneg L.error_nonneg pos.le))

  obtain ⟨j,ej⟩ : ∃ j : HFin k, hval v = hval j + 1 := by
    (suffices q0 : ∀ (x36 : ℕ), ∀ (x37 : @Fin (@HAdd.hAdd ℕ ℕ ℕ _ x36 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))), (@Not (@Eq ℕ x37.val (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0))) → @Exists (Fin x36) (fun (j : Fin x36) => @Eq ℕ x37.val
       (@HAdd.hAdd ℕ ℕ ℕ _ j.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := k + 1
        have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q5 :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q44 := (fun
          (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Fin (q2 (q10.run i) + 1)) (q12 : NSA.Rep q10.stage v q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q10.run i))
          (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q13 (@Transfer.tr_std q10.stage ℕ 1) :);
          have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 (q10.run i) + 1)
          (@Transfer.Prog.models_empty q10.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q7) _ v _ q11 q16 q12 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 v) _ q17 :);
          have q19 := (Transfer.tr_eq _ _ (hval v) _ _ _ q18 (@Transfer.tr_std q10.stage ℕ 0) :); have q42 := (fun (q20 : Reidx q10.stage) (q21 : ∀ (i : ShelfModel.Sample), ¬(q11 (q20.run i)).val = 0) => have q37 := (fun (q22 : NSA.Obj.El
          (HFin k)) (q23 : Reidx q20.stage) (q24 : (i : ShelfModel.Sample) → Fin (q2 (q10.run (q20.run (q23.run i))))) (q25 : NSA.Rep q23.stage q22 q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2
          (q10.run (q20.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q20) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q26
          (@Transfer.tr_std q23.stage ℕ 1) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 (q10.run
          (q20.run (q23.run i))) + 1) (@Transfer.Prog.models_empty q23.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q7) _ v _ (fun i => q11 (q20.run (q23.run i))) q29 (@Rep.reidx _ _ _ v _
          (@Rep.reidx _ _ _ v q11 q12 q20) q23) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 v) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin k) _ q22 _ q24 q26 q25 :);
          have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k q22) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q22) _ (fun i => (q24 i).val) (@Transfer.Prog.models_empty q23.stage) q33 :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q34 (@Transfer.tr_std q23.stage ℕ 1) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval q22) 1) _ q35 :);
          (Transfer.tr_eq _ _ (hval v) _ _ _ q31 q36 :) :); have q38 := (@Transfer.tr_ex q20.stage (HFin k) (fun i => Fin (q2 (q10.run (q20.run i)))) (fun j => hval v = hval j + 1) (fun i j => (q11 (q20.run i)).val = j.val + 1)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ k _ (Rep.reidx q3 q10) q20))) q37 :); have q40 := (fun (q39 : ShelfModel.Sample) =>
          q0 _ _ (q21 q39) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q38 q40) :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_not _ _ q19) q42 :) :); (Transfer.discharge _ _ (Stop k) _ _ q9 q44 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q45 :)
        exact Transfer.doneClose _ _ q47); rename_i qc1 qc0; clear k qc1 qc0 embed U stable v e; intro k v e)
    exact ⟨⟨v.val-1,by omega⟩,by simp; omega⟩
  obtain ⟨o⟩ : Nonempty (HFin 1) := by (suffices q0 : @Nonempty (@Fin (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                           have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ 1)
                                           have q3 := Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q2
                                           exact Transfer.finish _ _ (Transfer.tr_nonempty (HFin 1) _ q3) (fun (q4 : ShelfModel.Sample) => q0))); infer_instance
  have em : Embeds X V := Embeds.trans ⟨_,key_inj X j⟩ embed
  let W := (key X j).preimage U
  apply AlmostLE.trans _ (good r L em W (stable.preimage (r.u.key_lock j)))
  apply AlmostLE.of_le
  apply sub_le_sub
  · refine mul_le_mul_of_nonneg_left ?_ (by (set_option backward.isDefEq.respectTransparency false in
                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                             let q5 := Tropic.Step.one q4
                                             let q7 := Scale.R.val (Scale.res G p)
                                             let q12 := Tropic.Step.two q4
                                             let q13 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q7
                                             let q14 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => p - q7) (Tropic.fork q4 1 (fun h => q5) fun h => q13)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                               (fun h => q7) fun h => Tropic.Op.sub q4 p q5) (Tropic.fork q4 5 (fun h => p) fun h => Tropic.Step.zero q4)) }
                                             have q16 := Tropic.spot_intro q4 q14 4 (Tropic.Op.sub q4 p q5) 9 rfl rfl
                                             have q17 := @Iff.mp (p ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 p q5)) (Tropic.Op.leSub q4 p q5) (@Rig.Laser.le_one G kx C c X Z I D r P p h L)
                                             have q31 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q4 q14 5 p 9 rfl rfl) (@Rig.Laser.nonneg G kx C c X Z I D r P p h L)
                                             have q42 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q7))
                                             have q53 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q13 _ (Tropic.spot_intro q4 q14 2 q13 9 rfl rfl) q7 _
                                               (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 6 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q7)))
                                             have q54 := Tropic.spot_intro q4 q14 6 (Tropic.Step.zero q4) 9 rfl rfl
                                             have q62 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                             have q64 := fun (q1 : ¬0 ≤ Scale.res G p) => have q9 := (fun (q6 : Tropic.Good q4 false false q7) => have q8 := (@Iff.mpr _ (Tropic.Good q4 true false q7) (@RTrop.le G 0 (Scale.res G p))
                                               (Tropic.Step.of_zero q4 q7 false q6) :); (q1 q8 :) :); have q10 := (Tropic.Step.cmp_link q4 (Scale.v G) q7 q5 (@Scale.R.mod G (Scale.res G p)) q9 :); have q27 := (fun (q2 : ¬Tropic.Cmp q4
                                               (Scale.v G) p q5) => have q22 := (fun (q20 : Tropic.Good q4 true true p) => have q21 := (Tropic.Step.sign_zero q4 p (@Rig.Laser.nonneg G kx C c X Z I D r P p h L) q20 :);
                                               (Tropic.Step.cmp_z _ _ _ _ q2 q21 :) :); have q24 := (fun (q11 : ¬Tropic.Cmp q4 q12 p q5) => have q15 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                               (Tropic.spot_intro q4 q14 1 q5 9 rfl rfl) q11 :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) q15 (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 9 4))) (Tropic.Lin.ofGood _ _ _ p _ _ _ q16 q17) :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ p _ (@Tropic.Lin.radd q4 _ _ _
                                               (@Tropic.spot_intro q4 _ 4 _ 9 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 1 q5 9 rfl rfl) p _ (@Tropic.spot_intro q4 _ 5 p 9 rfl rfl) (@Tropic.Op.subRow q4 p q5))) _ q18 :);
                                               (Tropic.Lin.finish q4 q14 true p true (Tropic.Pack.spot (Nat.pow 9 5)) (@Tropic.spot_intro q4 _ 5 p 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 9 4))))) q19 0 (@Tropic.checked q4 q14 _ 9 rfl rfl) q22 :) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 5 p 9 rfl rfl) _ _
                                               (Tropic.spot_intro q4 q14 1 q5 9 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q2) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                               (@Tropic.spot_intro q4 _ 1 q5 9 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 p 9 rfl rfl) q2 q10 _ q25 (@Tropic.checked q4 q14 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :) :);
                                               have q28 := (Tropic.Op.impApp _ _ (@Scale.res_approx G p) (Classical.byContradiction q27) :); have q29 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (p - q7)) (@Iff.refl _) q28 :);
                                               have q37 := (fun (q35 : Tropic.Good q4 true false q7) => q1 (@Iff.mpr _ _ (@RTrop.le G 0 (Scale.res G p)) q35) :); have q39 := (fun (q30 : ¬Tropic.Promo q4 true q7 (p - q7)) =>
                                               have q32 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 (p - q7) 9 rfl rfl) q30 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 5)) q31
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q14 _ q7 _ (@Tropic.Lin.radd q4 q14 _ _
                                               (@Tropic.spot_intro q4 q14 0 _ 9 rfl rfl) q7 _ (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) p _ (Tropic.spot_intro q4 q14 5 p 9 rfl rfl) (@Tropic.Op.subRow q4 p q7))) _ q33 :);
                                               (Tropic.Lin.finish q4 q14 true q7 false (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 9 0))))) q34 0 (@Tropic.checked q4 q14 _ 9 rfl rfl) q37 :) :); have q40 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39) :); have q46 := (fun (q43 : @Eq (NSA.Obj.El
                                               (fixed ℝ)) (@Scale.R.val G 0) q7) => have q44 := (Tropic.Step.of_zero q4 q7 false (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q7) q43) :); have q45 := (@Iff.mpr _ (Tropic.Good q4 true false q7)
                                               (@RTrop.le G 0 (Scale.res G p)) q44 :); (q1 q45 :) :); have q47 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 (Scale.res G p)) (Iff.mpr q42 q46) :); have q49 := (fun (q41 : ¬Tropic.Cmp q4
                                               (Scale.v G) q5 q13) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q13) (@Iff.refl _) q47 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q4 q14 1 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q13 9 rfl rfl) (Classical.byContradiction q49) q10 (Tropic.Mag.rootMark q4 (Scale.v G)) :);
                                               have q51 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q14 0 (p - q7) 9 rfl rfl) q40 q9 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                               have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q10 :); have q59 := (fun (q52 : ¬Tropic.Cmp q4 q12 q13 q7) => have q55 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                               (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) q52 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Lin.ofGood _ _ false q13 true _ _ q54 rfl)
                                               (Tropic.Pack.spot (Nat.pow 9 3)) q55 :); (Tropic.Lin.finish q4 q14 false q13 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q14 2 q13 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) 0 (@Tropic.checked q4 q14 _ 9 rfl rfl) q57 :) :);
                                               have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 2 q13 9 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) (Classical.byContradiction q59) q57 (Tropic.Mag.twoMark q4
                                               (Scale.v G)) :); have q61 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q51 _ q60) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0
                                               (p - q7) 9 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 9 rfl rfl) q29 (Tropic.Step.cmp_link _ q12 _ _ q40 q9) _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
                                             exact Classical.byContradiction q64))
    rw [←(key_inj X j).dim_image W]
    unfold W; rw [Hom.image_preimage]
    exact Sub.dim_mono (inf_le_inf (band_key X v j ej) le_rfl)
  · change _ ≤ ravg (fun a : T.U => ((r.run k (S.read a)).image U).dim)
    (suffices q0 : ∀ (i : NSA.Obj.El T.U), Sub.dim (Hom.image (Rig.eval r (ieval T.read i)) W) ≤ Sub.dim (Hom.image (Rig.run r k (ieval S.read i)) U) from (by
        rename_i qi1 qi2 _
        set_option backward.isDefEq.respectTransparency false in
        have q11 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El T.U) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z q1 :); have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q1 :);
          have q6 := (Plot.app (Plot.app (@Hom.legal_image G kx C q1) q5) q4 :); have q7 := (Plot.app (@legal_ieval_const T.U (Play I D) T.read q1) q3 :); have q8 := (Plot.app (@Rig.legal_eval G kx C c X Z I D r q1) q7 :);
          have q9 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C X) W q1 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q1) q4) (Plot.app (Plot.app q6 q8) q9) :)
        have q12 := @legal_fun (NSA.Obj.El T.U) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn T.U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (Hom.image
          (Rig.eval r (ieval T.read i)) W)) q11
        have q13 := @instHFiniteOfTestable _ (@instTestableU G c (Play I D) T)
        have q14 := @instNonemptyElU G c (Play I D) T
        let q15 := HDist.measure (HDist.unif T.U)
        have q16 := @HMeasure.slim_of_testable _ q15 (@instTestableU G c (Play I D) T)
        have q17 := @instModMassMeasure T.U G (HDist.unif T.U)
        have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El T.U) ravg (instSummatorRElReval q15) (fun i => Sub.dim (Hom.image (Rig.eval r (ieval T.read i)) W)) q12
        have q29 := fun (q19 : Probe) (q20 : NSA.Obj.El q19.obj → NSA.Obj.El T.U) (q21 : Plot q20) => have q22 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage Z 1) q19 :); have q23 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C)
          (Stage X k) q19 :); have q24 := (Plot.app (Plot.app (@Hom.legal_image G kx C q19) q23) q22 :); have q25 := (@Rig.legal_run _ kx C c X Z I D r _ qi1 _ qi2 q19 :); have q26 := (Plot.app (@legal_ieval_const S.U
          (Choir I D 1) S.read q19) q21 :); have q27 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) U q19 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q19) q22) (Plot.app (Plot.app q24 (Plot.app q25 q26)) q27) :)
        have q30 := @legal_fun (NSA.Obj.El T.U) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn T.U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (Hom.image
          (Rig.run r k (ieval S.read i)) U)) q29
        have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El T.U) ravg (instSummatorRElReval q15) (fun i => Sub.dim (Hom.image (Rig.run r k (ieval S.read i)) U)) q30
        have q32 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q16 q17 _ (@instSupportSupp T.U q15)
        have q33 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q18 q31 True.intro q0)); intro a
    have eq : S.read a o (hval j) = T.read a := by
      change monoRow T.read a o (hval j) = _
      (suffices q0 : ∀ {x42 : Type}, ∀ {x43 : Type}, ∀ (capture : Type), ∀ (x45 : capture → x42 × ((x43 → ℝ) → ℤ)), ∀ (x46 : capture), ∀ (x47 : @Fin (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)), ∀ (k : ℕ) (j : Fin k), (fun a x x_1 =>
         x45 a) x46 x47 j.val = x45 x46 from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := GermKit.U.standard Type
          let q9 := Play I D
          let q12 := Arr I (fixed ℝ)
          let q19 := Arr q12 (fixed ℤ)
          let q32 := HFin 1
          let q40 := Arr (fixed ℕ) q9
          let q41 := Choir I D 1
          let q42 := ieval (monoRow T.read) a
          let q43 := ieval q42 o
          have q107 := fun (q59 : ShelfModel.Stage) => have q105 := (fun (q60 : ShelfModel.Sample → Type) (q61 : NSA.Rep q59 T.U q60) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T.U _ q60
            (@Transfer.Prog.models_empty q59) q61 :); have q103 := (fun (q62 : ShelfModel.Sample → Type) (q63 : NSA.Rep q59 D q62) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ q62
            (@Transfer.Prog.models_empty q59) q63 :); have q101 := (fun (q64 : ShelfModel.Sample → Type) (q65 : NSA.Rep q59 I q64) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q64
            (@Transfer.Prog.models_empty q59) q65 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q68 (@Transfer.tr_std q59 Type ℝ) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 → ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q64 i → ℝ) (@Transfer.Prog.models_empty q59) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
            (fixed ℤ) _ (fun i => ℤ) q71 (@Transfer.tr_std q59 Type ℤ) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i =>
            (q64 i → ℝ) → ℤ) q67 q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q62 i × ((q64 i → ℝ) → ℤ)) q66 q75 :);
            have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :); have q100 := (fun (q78 : Reidx q59) (q79 : (i : ShelfModel.Sample) → q60 (q78.run i) → q62 (q78.run i) × ((q64 (q78.run i) → ℝ) → ℤ))
            (q80 : NSA.Rep q78.stage T.read q79) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T.U _ (fun i => q60 (q78.run i)) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx q61 q78) :);
            have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q62 (q78.run i)) q81 (Rep.reidx q63 q78) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q64 (q78.run i)) q82
            (Rep.reidx q65 q78) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Arr T.U q9) _ T.read _ q79 q83 q80 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i =>
            Fin 1) (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q78.stage) (@Transfer.tr_std _ ℕ _))) :);
            have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q78.stage) (@Transfer.tr_std q78.stage Type ℕ) :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q4 _ D _ (fun i => q62 (q78.run i)) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx q63 q78) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q64 (q78.run i) → ℝ)
            (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q78.stage)
            (Rep.reidx q65 q78)) (@Transfer.tr_std _ Type ℝ))) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q88 (@Transfer.tr_std q78.stage Type ℤ) :); have q90 := (Transfer.Prog.rep_readType _
            (fun ρ => ρ.1.2 → ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => (q64 (q78.run i) → ℝ) → ℤ) q87 q90 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q91 :);
            have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q62 (q78.run i) × ((q64 (q78.run i) → ℝ) → ℤ)) q86 q92 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q93 :);
            have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q40 _ (fun i => ℕ → q62 (q78.run i) × ((q64 (q78.run i) → ℝ) → ℤ)) q85 q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q95 :);
            have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q41 _ (fun i => Fin 1 → ℕ → q62 (q78.run i) × ((q64 (q78.run i) → ℝ) → ℤ)) q81 q96 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q97 :);
            have q99 := (@Transfer.Prog.fits q78.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) (fun ρ => ρ.1.1.1.2 → Fin 1 → ℕ → ρ.1.1.2 × ((ρ.1.2 → ℝ) → ℤ)) (fun ρ a x x_1 => ρ.2 a)
            (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Arr T.U q9) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty T.U) D) I) T.read) (Arr T.U q41) (fun i => ⟨⟨⟨⟨PUnit.unit, q60 (q78.run i)⟩, q62 (q78.run i)⟩, q64
            (q78.run i)⟩, q79 i⟩) q84 q98 :); (Transfer.doneBase q78.stage _ q99 :) :); (Transfer.discharge _ _ (Arr T.U q9) _ _ q77 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 1) Type) q101 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 1) Type) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 1) Type) q105 :)
          have q146 := fun (q1 : ShelfModel.Stage) => have q144 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 D q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q142 := (fun (q5 : ShelfModel.Sample → Type) (q6 : NSA.Rep q1 I q5) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q14 := (Transfer.Prog.models_push _
            (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q13 (@Transfer.tr_std q1 Type ℝ) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _
            (fun i => q5 i → ℝ) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q16 (@Transfer.tr_std q1 Type ℤ) :); have q18 := (Transfer.Prog.rep_readType _
            (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => (q5 i → ℝ) → ℤ) q11 q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :);
            have q140 := (fun (q7 : ShelfModel.Sample → Type) (q8 : NSA.Rep q1 T.U q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T.U _ q7 (@Transfer.Prog.models_empty q1) q8 :);
            have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q2 i × ((q5 i → ℝ) → ℤ)) q10 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q139 := (fun (q24 : Reidx q1)
            (q25 : (i : ShelfModel.Sample) → q7 (q24.run i) → q2 (q24.run i) × ((q5 (q24.run i) → ℝ) → ℤ)) (q26 : NSA.Rep q24.stage T.read q25) => have q137 := (fun (q27 : Reidx q24.stage) (q28 : (i : ShelfModel.Sample) → q7 (q24.run
            (q27.run i))) (q29 : NSA.Rep q27.stage a q28) => have q135 := (fun (q30 : ShelfModel.Sample → Fin 1) (q31 : NSA.Rep q27.stage o q30) => have q133 := (fun (q33 : ShelfModel.Sample → ℕ) (q34 : NSA.Rep q27.stage k q33) =>
            have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q33 (@Transfer.Prog.models_empty q27.stage) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :); have q132 := (fun
            (q37 : Reidx q27.stage) (q38 : (i : ShelfModel.Sample) → Fin (q33 (q37.run i))) (q39 : NSA.Rep q37.stage j q38) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ)
            (@Transfer.Prog.models_empty q37.stage) (@Transfer.tr_std q37.stage Type ℕ) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q2 (q24.run (q27.run (q37.run i))))
            (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q24) q27) q37) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q24.run (q27.run (q37.run i))))
            (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q24) q27) q37) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q46 (@Transfer.tr_std q37.stage Type ℝ) :);
            have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q5 (q24.run (q27.run (q37.run i))) → ℝ)
            (@Transfer.Prog.models_empty q37.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q49 (@Transfer.tr_std q37.stage Type ℤ) :); have q51 := (Transfer.Prog.rep_readType _
            (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => (q5 (q24.run (q27.run (q37.run i))) → ℝ) → ℤ) q45 q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 × ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q2 (q24.run (q27.run (q37.run i))) × ((q5 (q24.run (q27.run (q37.run i))) → ℝ) → ℤ)) q44 q53 :);
            have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => Fin 1) (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
            (@Transfer.Prog.models_empty q37.stage) (@Transfer.tr_std _ ℕ _))) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q40 _ (fun i => ℕ → q2 (q24.run (q27.run (q37.run i))) × ((q5 (q24.run (q27.run
            (q37.run i))) → ℝ) → ℤ)) q55 (@Transfer.Prog.rep_readType _ _ _ _ _ q54) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T.U _ (fun i => q7 (q24.run (q27.run (q37.run i))))
            (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q24) q27) q37) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q41 _ (fun i => Fin 1 → ℕ → q2 (q24.run (q27.run (q37.run i))) × ((q5
            (q24.run (q27.run (q37.run i))) → ℝ) → ℤ)) q57 (@Transfer.Prog.rep_readType _ _ _ _ _ q56) :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q107) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
            (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ (@Transfer.Prog.models_push _ _ _ q4 _ D _ _ q57 (Rep.reidx (Rep.reidx (Rep.reidx q3 q24) q27) q37)) (Rep.reidx (Rep.reidx (Rep.reidx q6 q24) q27) q37)) (@Rep.reidx _ _ _ T.read _
            (@Rep.reidx _ _ _ T.read q25 q26 q27) q37)) :); have q109 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr T.U q41) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
            Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty T.U) q41) (monoRow T.read) (fun i => ⟨⟨PUnit.unit, q7 (q24.run (q27.run (q37.run i)))⟩, Fin 1 → ℕ → q2 (q24.run (q27.run (q37.run i))) × ((q5 (q24.run
            (q27.run (q37.run i))) → ℝ) → ℤ)⟩) (fun i a x x_1 => q25 (q27.run (q37.run i)) a) q58 q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) T.U _ a _ (fun i => q28 (q37.run i)) q109 (Rep.reidx q29 q37) :);
            have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 T.U q41 (monoRow T.read) a) _ q110 :); have q112 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q32 q40)
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q32) q40) q42 (fun i => ⟨⟨PUnit.unit, Fin 1⟩, ℕ → q2 (q24.run (q27.run (q37.run i))) × ((q5
            (q24.run (q27.run (q37.run i))) → ℝ) → ℤ)⟩) (fun i x x_1 => q25 (q27.run (q37.run i)) (q28 (q37.run i))) q56 q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q32 _ o _ (fun i => q30 (q37.run i)) q112
            (Rep.reidx q31 q37) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q32 q40 q42 o) _ q113 :); have q115 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
            ρ.1.2 → ρ.2) q40 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed ℕ)) q9) q43 (fun i => ⟨⟨PUnit.unit, ℕ⟩, q2 (q24.run (q27.run
            (q37.run i))) × ((q5 (q24.run (q27.run (q37.run i))) → ℝ) → ℤ)⟩) (fun i x => q25 (q27.run (q37.run i)) (q28 (q37.run i))) q54 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q33
            (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q34 q37) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin k) _ j _ q38 q116 q39 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hval._proof_1 k j) _ q117 :); have q119 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ) (Transfer.Prog.push
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q40 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed ℕ)) q9) q43) (hval j)
            (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, q2 (q24.run (q27.run (q37.run i))) × ((q5 (q24.run (q27.run (q37.run i))) → ℝ) → ℤ)⟩, fun x => q25 (q27.run (q37.run i)) (q28 (q37.run i))⟩) (fun i => (q38 i).val) q115 q118 :);
            have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q9 q43 (hval j)) _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q2 (q24.run (q27.run (q37.run i))) × ((q5
            (q24.run (q27.run (q37.run i))) → ℝ) → ℤ)) q57 q53 :); have q122 := (Rep.reidx (@Rep.reidx _ _ _ T.read q25 q26 q27) q37 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr T.U q9) _ T.read _ (fun i => q25
            (q27.run (q37.run i))) q121 q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) T.U _ a _ (fun i => q28 (q37.run i)) q123 (Rep.reidx q29 q37) :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ieval._proof_1 T.U q9 T.read a) _ q124 :); have q126 := (Transfer.tr_eq _ _ (ieval q43 (hval j)) (ieval T.read a) _ _ q120 q125 :);
            have q130 : (∀ (q127 : ShelfModel.Sample), (fun a x x_1 => q25 (q27.run (q37.run q127)) a) (q28 (q37.run q127)) (q30 (q37.run q127)) (q38 q127).val = q25 (q27.run (q37.run q127)) (q28 (q37.run q127))) := (fun
            (q127 : ShelfModel.Sample) => let q128 := (q24.run (q27.run (q37.run q127)) :); (@q0 (q2 q128) (q5 q128) (q7 q128) (q25 (q27.run (q37.run q127))) (q28 (q37.run q127)) (q30 (q37.run q127)) (q33 (q37.run q127)) (q38 q127) :) :);
            (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q126 q130) :) :); (Transfer.discharge _ _ (HFin k) _ _ q36 q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type ℕ) q133 :) :);
            (Transfer.dischargeFixed _ _ q32 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ ℕ _))) q135 :) :);
            (Transfer.discharge _ _ _ _ _ (Rep.reidx q8 q24) q137 :) :); (Transfer.discharge _ _ (Arr T.U q9) _ _ q23 q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q140 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q142 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q144 :)
          exact Transfer.doneClose _ _ q146); rename_i qc1 qc0; clear I D first_row i d T good this S k qc1 qc0 embed r L U stable v e j ej o W a; intro D I capture capture a o k j); rfl
    rw [←eq, ←Rig.entry,Hom.image_comp,Hom.image_comp]
    exact (Hom.dim_image_le ..).trans (Sub.dim_mono (Hom.image_mono _ (Hom.image_le.mpr le_rfl)))

end OAI.NumberTheory.EllipticRank.SAM
