-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.VerticalStitch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open HX NSA Growth
open Square.Params
open scoped Classical

namespace Hem
variable (z : Sheets true)

/-- Vertical offering sufficient for SectionPage; fields outside
the section contract are idle stubs. -/
def stub [Bound z] : Printing z where
  permit := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Stamp → (x : Nat.Primes) → Gauge → Gauge → (FinEmb (delta% (delta% ρ.1).2).K x → Gal((delta% (delta% ρ.1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2)
    (delta% (delta% ρ.1).2).K) → Prop) (fun ρ x x_1 x_2 x_3 x_4 => False) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
    (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) (delta% z.toSettings.12)) (Passports z.toParams) (by
                (set_option backward.isDefEq.respectTransparency false in
                 have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q10 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 z.L q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q4 q6 q5 :);
                   have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K p → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop) _ _ q7 :); have q9 := (@Transfer.Prog.fits q1
                   ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Stamp → (x : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K x → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop) (fun ρ x x_1 x_2 x_3 x_4 => False)
                   (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L)
                   (Passports z.toParams) (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q7 q8 :); (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q10 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q12 :)
                 exact Transfer.doneClose _ _ q14))
  vx := vx z
  vy₂ := vy₂ z
  vy := vy z
  ev _ _ := 0
  br _ _ := 0
  res _ _ := 0
  rad _ _ := 0
  Y _ _ _ := (⊥ : z.H.Zone z.w).obj
  ey _ _ _ := 0
  resY _ _ _ _ := 0
  radY _ _ _ _ := 0
  fly _ _ _ _ _ := 0
  cost _ _ _ := 0
  Y₂ _ _ := (⊥ : z.H.Zone z.w).obj
  ey₂ _ _ _ := 0
  ver₂ _ _ _ := 0
  res₂ _ _ _ := 0
  tray _ _ _ _ := ⊥
  pour _ _ _ _ := 0
  Lens _ _ _ := (⊥ : z.H.Zone z.w).obj
  lo _ _ _ := 0
  hi _ _ _ := 0
  focus _ _ _ _ _ := 0
  beam _ _ _ _ _ := 0
  cut _ _ _ := 0
  arc _ _ _ _ := 0
  legal_vx := by exact fun I => legal_vx z I
  legal_vy₂ := by exact fun I => legal_vy₂ z I
  legal_vy := by exact fun I => legal_vy z I
  legal_ev := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Hom.legal_zero J_1) (Plot.app (Sheets.legal_V z J_1) ‹Plot x_1›)) (Plot.app (Sheets.legal_X z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1)
    (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
  legal_br := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Hom.legal_zero J_1) (Plot.app (Sheets.legal_X z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                   (plot_id J_1))))) (Plot.app (Sheets.legal_X z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
  legal_res := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Hom.legal_zero J_1) (Plot.app (Sheets.legal_X z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                    (plot_id J_1))))) (Plot.app (Sheets.legal_X z J_1) ‹Plot x_1›)
  legal_rad := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Hom.legal_zero J_1) (Plot.app (Sheets.legal_X z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                    (plot_id J_1))))) (Plot.app (Sheets.legal_X z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
  legal_Y := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => legal_auto (Zone.obj ⊥) J
  legal_ey := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x_1 a => Plot.app (Plot.app (Hom.legal_zero J) (Plot.app (Plot.app (Sheets.legal_Vy z J) ‹Plot x_1›) (Plot.app (Plot.asLegal ‹Plot x› J)
                   (Plot.app (legal_ieval_const r J) (plot_id J))))) (legal_auto (Zone.obj ⊥) J)
  legal_resY := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => plot_fun fun J_2 r x a => legal_auto 0 J_2
  legal_radY := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => plot_fun fun J_2 r x a => legal_auto 0 J_2
  legal_fly := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => legal_auto 0 J_3
  legal_cost := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => legal_auto 0 J
  legal_Y₂ := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => legal_auto (Zone.obj ⊥) J_1
  legal_ey₂ := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x_1 a => Plot.app (Plot.app (Hom.legal_zero J) (Plot.app (Plot.app (Sheets.legal_V₂ z J) ‹Plot x_1›) (Plot.app (Plot.asLegal ‹Plot x› J)
                    (Plot.app (legal_ieval_const r J) (plot_id J))))) (legal_auto (Zone.obj ⊥) J)
  legal_ver₂ := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => legal_auto 0 J
  legal_res₂ := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => legal_auto 0 J
  legal_tray := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => plot_fun fun J_2 r x a => legal_auto ⊥ J_2
  legal_pour := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => plot_fun fun J_2 r x a => legal_auto 0 J_2
  legal_Lens := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => legal_auto (Zone.obj ⊥) J
  legal_lo := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => legal_auto 0 J
  legal_hi := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => legal_auto 0 J
  legal_focus := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => plot_fun fun J_2 r x a => plot_fun fun J r x a => legal_auto 0 J
  legal_beam := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => plot_fun fun J_2 r x_1 a => plot_fun fun J_3 r_1 x_2 a => legal_auto 0 J_3
  legal_cut := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Hom.legal_zero J_2) (Plot.app (Plot.app (Sheets.legal_Vy z J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                    (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app
    (Sheets.legal_Vy z J_2) ‹Plot x_2›) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
  legal_arc := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Hom.legal_zero J_3) (Plot.app (Plot.app (Sheets.legal_Vy z J_3) (Plot.app
                    (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                    (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (Plot.app (Sheets.legal_Vy z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
    (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))

/-- The stub fulfills SectionPage. -/
theorem page [Bound z] : SectionPage ⟨z,stub z⟩ where
  unit_nonneg := Bound.unit_nonneg
  dim_V_mass {x} h := by
    change (z.v x).obj.dim = _
    rw [Zone.dim_obj]
    change z.Width _ at h
    exact Bound.dim (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := z.toSettings
                         let q3 := q2.bar
                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                         have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                         have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) (Tropic.Step.one q5) (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                         have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 3
                           (Tropic.Op.sub q5 x q3) 7 rfl rfl
                         have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 1 q3 7 rfl rfl
                         have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 2 x 7 rfl rfl
                         have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q5 x q3)
                         have q13 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q12)
                         have q19 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                         have q20 := @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) q19
                         have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                         have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 0
                           (Tropic.Step.one q5) 7 rfl rfl
                         have q29 := fun (q1 : ¬(0 ≤ x ∧ x ≤ q3)) => have q16 := (fun (q14 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 x q3)) => q1 (@And.intro _ _ (@And.left _ _ h) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 x q3)
                           (@Tropic.Step.sign_cover q5 _ q14))) :); have q17 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q9 (Classical.byContradiction q16) :); have q22 := (fun (q8 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q3 x) =>
                           have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q8) (Tropic.Pack.spot (Nat.pow 7 3)) q17 :); (Tropic.Lin.finish q5
                           ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1))
                           (@Tropic.spot_intro q5 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0
                           (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q25
                           (And.right h) q24 (Tropic.Mag.rootMark q5 (Scale.v (d z.toParams))) :); have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q5 _ _ _ q3 _ q10 x _ q11 (Classical.byContradiction q22)
                           (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.twoMark q5 _)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) (@Iff.mp _ _
                           (@Iff.refl _) (@And.right _ _ (@gaps_d _))) q7 _ q27 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :)
                         exact Classical.byContradiction q29))
  dim_V_bound_mass x := by
    change (z.v x).obj.dim ≤ _
    rw [Zone.dim_obj]
    exact Bound.bound _
  ht_v := Bound.height
  ht_den := z.Q.ht_bot
  vx_desc h := ⟨Zone.desc_map _ _ _ (track_pass z h), vx_map z h⟩
  vy₂_desc hp h :=
    ⟨Zone.desc_map _ _ _ (z.Q.red_carries _ _ _ _ (track_pass z h)), vy₂_map z hp h⟩
  slice_vy {p x y A} _ _ := by
    refine ⟨Hom.carries_rollIm .., ?_⟩
    ext t
    rw [Hom.comp_apply,Hom.comp_apply]
    exact (Hom.crop_proj _ _ (vy₂ z p x y A) t).symm
  vx_radix := radix z
