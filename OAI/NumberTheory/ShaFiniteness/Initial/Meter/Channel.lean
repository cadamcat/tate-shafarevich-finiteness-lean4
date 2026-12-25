-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Meter.Panes
public import OAI.NumberTheory.EllipticRank.Rebase.Bind
public import OAI.NumberTheory.EllipticRank.Rebase.Result
public import OAI.NumberTheory.EllipticRank.QBar.Flat

/-!
# Multiplexed station cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init.Play

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

/-- A lane family of full-tape good cuts. -/
structure Channel (u : Play) where
  band : u.h.I → u.z.C.Zone u.z.w
  legal_band : Legal band
  good (i) : GoodCut u.z.toPlates u.z.grid (band i)


local instance (u : Setup) : OAI.NumberTheory.EllipticRank.Casting.StageSize.floorG.Light u.primes := u.stage.light_finish

namespace Channel

variable {u : Play} (C D : u.Channel) {x y : ℝˢ}

def crop (x) (i) := u.z.restrict (C.band i) x

theorem legal_crop (x) : Legal (C.crop x) := by unfold crop; exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Sheets.legal_restrict (z u).toSheets J) (Plot.app (C.legal_band J) ‹Plot x_1›)) (legal_auto x J)

def mix (x) := mux (u.lane x) (C.crop x)

def level : u.z.G.R := ravg fun i => u.z.mass (C.band i)

theorem vx_crop {A} (h : u.z.Pass x y A) (i) :
    (u.z.vx x y A).image (C.crop x i) ≤ C.crop y i := by
  -- GoodCut variant of Sync.vx from OAI/NumberTheory/EllipticRank/Rebase/Bind.lean, which gives credits.
  rw [Hom.image_le]
  intro _ a ha
  obtain ⟨b,hb,_,rfl⟩ := Obj.mem_hull.mp ha
  rw [Hom.mem_preimage,u.z.vx_view h]
  exact Obj.mem_hull.mpr ⟨_,(C.good i).track A (Zone.act_mem_image _ hb),_,rfl⟩

theorem mono_crop (hx : u.z.Width x) (i) : MonoTrack (u.lane x) (u.flip x) (C.crop x i) where
  lane j := C.vx_crop (u.pane_pass hx j) i
  stable a b := C.vx_crop (u.swapMat_pass hx a b) i

theorem dim_mix_inf (hx : u.z.Width x) :
    (C.mix x ⊓ D.mix x).dim = ravg fun i => (C.crop x i ⊓ D.crop x i).dim :=
  (u.stereo hx).dim_inf (lu := by exact fun I => legal_crop C x I) (lv := by exact fun I => legal_crop D x I) (C.mono_crop hx) (D.mono_crop hx)

theorem dim_mix (hx : u.z.Width x) :
    (C.mix x).dim = u.z.G.res x * C.level := by
  rw [mix, (u.stereo hx).dim_avg (lu := by exact fun I => legal_crop C x I) (C.mono_crop hx), level, ← ravg_mul _
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto (Sheets.V (z u).toSheets 1) J)) (Plot.app (Plot.app (Sheets.legal_restrict (z u).toSheets J) (Plot.app (C.legal_band J) ‹Plot x›))
    (legal_auto 1 J)))]
  apply congrArg ravg
  exact funext fun i => ((C.good i).dim_restrict hx).trans (mul_comm ..)

theorem level_dim : C.level = (C.mix 1).dim := by
  rw [C.dim_mix (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := (z u).toParams
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Tropic.Step.one q4
                     have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                     let q8 := Params.d q2
                     have q11 := fun (q9 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q9)
                     have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q2.sharp) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp _))
                     have q15 := Tropic.Step.cmp_link q4 (ScaleSeq.Ej 54) (Scale.v q2.sharp) q5 (@And.left _ _ (@ScaleSeq.EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                     have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v q8)
                     have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                     have q19 := fun (q1 : ¬Params.Width q2 1) => have q13 := (fun (q7 : Tropic.Cmp q4 (Scale.v q8) q5 q5) => have q12 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod q8 1)
                       (Classical.byContradiction q11) q7 :); (q1 q12 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q13 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                     exact Classical.byContradiction q19)), Scale.res_one, one_mul]

theorem unit_dim (u : Play) : (u.z.V 1).dim = 1 := by
  rw [u.z.dim_V_mass (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 := (z u).toParams
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          let q5 := Tropic.Step.one q4
                          have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                          let q8 := Params.d q2
                          have q11 := fun (q9 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q9)
                          have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q2.sharp) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp _))
                          have q15 := Tropic.Step.cmp_link q4 (ScaleSeq.Ej 54) (Scale.v q2.sharp) q5 (@And.left _ _ (@ScaleSeq.EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                          have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v q8)
                          have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                          have q19 := fun (q1 : ¬Params.Width q2 1) => have q13 := (fun (q7 : Tropic.Cmp q4 (Scale.v q8) q5 q5) => have q12 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod q8 1)
                            (Classical.byContradiction q11) q7 :); (q1 q12 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q13 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                          exact Classical.byContradiction q19)), u.z.unit_eq, Scale.res_one, one_mul]

theorem level_nonneg : 0 ≤ C.level := C.level_dim.symm ▸ Sub.dim_nonneg _

theorem level_le : C.level ≤ 1 := C.level_dim ▸ ((C.mix 1).dim_le.trans_eq (unit_dim u))

theorem ht_crop (x i) : u.z.height (C.crop x i).zone = 0 := by
  rw [crop, u.z.zone_restrict]
  exact u.z.Q.ht_zero_inf (C.good i).ht (u.z.ht_v _)

theorem ht_lane (hx : u.z.Width x) (i) :
    u.z.height ((u.lane x i).image (C.crop x i)).zone = 0 := by
  obtain ⟨_,e⟩ := u.z.vx_desc (u.pane_pass hx i)
  rw [lane,e,Descends.zone_image]
  exact u.z.Q.ht_zero_image_sup (C.ht_crop ..) u.z.ht_den _

theorem ht_mix (hx : u.z.Width x) : u.z.height (C.mix x).zone = 0 := by
  rw [mix,mux,Sub.join_eq (hU := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (Sheets.V (z u).toSheets x) J)) (legal_auto (Sheets.V (z u).toSheets x) J)) (Plot.app
                                      (legal_lane u x J) ‹Plot x_1›)) (Plot.app (legal_crop C x J) ‹Plot x_1›)),Hom.codiag,Descends.zone_image,Sub.zone_pi
    (hA := by exact fun I => plot_fun fun J r x_1 a => legal_auto (Sheets.V (z u).toSheets x) J)
    (hU := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (Sheets.V (z u).toSheets x) J)) (legal_auto (Sheets.V (z u).toSheets x) J)) (Plot.app
                (legal_lane u x J) ‹Plot x_1›)) (Plot.app (legal_crop C x J) ‹Plot x_1›))]
  refine u.z.Q.ht_zero_image_sup ?_ u.z.ht_den _
  rw [u.z.Q.ht_pi (hW := by exact fun I => plot_fun fun J r x_1 a => legal_auto (Sheets.V (z u).toSheets x).wire J)
    (hU := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Sub.legal_zone J) (legal_auto (Sheets.V (z u).toSheets x) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (Sheets.V (z u).toSheets x) J))
    (legal_auto (Sheets.V (z u).toSheets x) J)) (Plot.app (legal_lane u x J) ‹Plot x_1›)) (Plot.app (legal_crop C x J) ‹Plot x_1›))) (fun i => ((u.lane x i).image (C.crop x i)).zone)]
  calc
    _ = Scale.sum (fun _ : u.h.I => (0 : u.z.G.R)) := by
      apply congrArg Scale.sum; exact funext (C.ht_lane hx)
    _ = 0 := by simp

end Channel
end OAI.NumberTheory.ShaFiniteness.Init.Play
