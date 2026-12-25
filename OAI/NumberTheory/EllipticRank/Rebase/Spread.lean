-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Reed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

section
variable {G : Scale} {κ : Sig G} {C : HX G κ} {X : C.Obj} {U V : X.Sub}

theorem spread_anti (i : U ≤ V) {Q R : X.Sub} (j : V ⊓ Q ≤ R) :
    V.leak R - U.leak R ≤ V.leak Q - U.leak Q := by
  have eq (T : X.Sub) (t : T ≤ V) : T.leak Q = T.leak (R ⊓ Q) := by
    rw [inf_comm,Sub.leak_inf,Sub.leak_eq_zero.mpr ((inf_le_inf_right Q t).trans j),add_zero]
  rw [eq V le_rfl,eq U i,Sub.leak_inf,Sub.leak_inf]
  linarith [Sub.leak_mono_left (inf_le_inf i (le_refl R)) Q]

variable [C.Rolls]

/-- A uniform lower slope via roll containment. -/
theorem spread_roll (i : U ≤ V)
    {B x u v} (fx : X.Free B x) (fu : U.Free B u) (fv : V.Free B v)
    (s : u ≤ v)
    {d} (db : d ≤ B) {Q : X.Sub} (j : V ⊓ Q ≤ X.rollIm d) :
    d * (v-u) ≤ V.leak Q - U.leak Q := by
  refine le_trans ?_ (spread_anti i j)
  rw [fv.leak_rollIm fx,fu.leak_rollIm fx, ← mul_sub]
  exact mul_le_mul_of_nonneg_right (le_min (le_max_left ..) db) (sub_nonneg.mpr s)

end

namespace Plates
variable (z : Plates true)

theorem restrict_bot (x) : z.restrict ⊥ x = ⊥ := by
  apply bot_unique
  rw [← Sub.zone_le,z.zone_restrict]
  exact inf_le_left

theorem mass_bottom : z.mass ⊥ = 0 := by
  rw [Sheets.mass,z.restrict_bot, Sub.dim_bot]

theorem empty_sync : Sync z ⊥ where
  ht := z.Q.ht_isWeight.bot
  track A := by rw [Zone.image_bot]
  dim_restrict _ := by rw [z.restrict_bot,Sub.dim_bot,z.mass_bottom,zero_mul]
  ev _ _ := by rw [z.restrict_bot,Hom.image_bot]; exact bot_le
  ev_extra _ _ _ := by rw [z.restrict_bot,Hom.image_bot]; exact bot_le
  br _ _ := by rw [z.restrict_bot,Hom.image_bot]

end Plates

namespace Span

variable {z : Plates true} (b : Span z)

/-- Between-cut difference of lengths modulo `D`. -/
def spread {s p m} (D : (z.Y s p m).Sub) :=
  (z.knot b.U s p m).leak D - (z.knot b.L s p m).leak D

theorem legal_spread : Legal (@spread z b) := by unfold spread; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Scale.legal_sub J_3)
                                                   (Plot.app (Plot.app (Plot.app (Sub.legal_leak J_3) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                   (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                   (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app
                                                   (Plates.legal_knot z J_3) (legal_auto b.U J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                   (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                                                   (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (Sub.legal_leak J_3) (Plot.app (Plot.app (Plot.app
  (Plates.legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3)
  (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app
  (Plates.legal_knot z J_3) (legal_auto b.L J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)

theorem amount_nonneg : 0 ≤ b.amount := sub_nonneg.mpr (z.mass_mono b.le)

variable [Rooted z]

theorem split_spread {s p m l r} (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m)
    (d : s.SplitCell l r) {D Dl Dr}
    (il : (z.resY s l p m).image D ≤ Dl)
    (ir : (z.resY s r p m).image D ≤ Dr) :
    b.spread Dl + b.spread Dr ≤ b.spread D := by
  unfold spread
  rw [sub_add_sub_comm,← Sub.leak_prod,← Sub.leak_prod,
    ← (b.syncU.hot hs hp hm).split d,← (b.syncL.hot hs hp hm).split d,
    Hom.leak_image, Hom.leak_image]
  apply spread_anti (z.knot_mono b.le ..)
  apply le_trans inf_le_right
  intro _ x hx
  rw [Hom.mem_preimage,Hom.pair_apply,Sub.mem_prod]
  simpa using And.intro (il (Hom.mem_image_of_mem _ hx)) (ir (Hom.mem_image_of_mem _ hx))

end Span

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p m}
include u

/-- Slope lower bound saturating the whole proves every interval linear. -/
theorem exact_if_spread (D : (z.Y s p m).Sub) {k : z.G.R}
    (full : (⊤ : (z.Y s p m).Sub).leak D = z.unit*k)
    (bound : ∀ b : Span z, b.amount*k ≤ b.spread D) :
    (z.knot U s p m).leak D = z.mass U*k := by
  obtain ⟨V,v,all⟩ := Rooted.top (z := z)
  have t : z.restrict V 1 = ⊤ := by
    apply top_unique
    rw [← Sub.zone_le,z.zone_restrict]
    exact le_inf (all _) le_rfl
  have w : z.mass V = z.unit := by
    rw [Sheets.mass,t,Sub.dim_top,z.dim_V_mass (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := z.toParams
                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                    let q5 := Tropic.Step.one q4
                                                    have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                                                    have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                                                    let q13 := q2.toSettings
                                                    have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                    have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                    have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                                                    have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                                                    have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod
                                                      (Params.d q2) 1) (Classical.byContradiction q10) q7 :); (q1 q11 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                                                    exact Classical.byContradiction q19)), Scale.res_one,mul_one]
  have l := bound ⟨⊥,U,bot_le,z.empty_sync,u⟩
  have h := bound ⟨U,V,all U,u,v⟩
  simp only [Span.amount,Span.spread,z.mass_bottom,w] at l h
  linarith [Sub.leak_nonneg (z.knot ⊥ s p m) D,
    Sub.leak_mono_left (show z.knot V s p m ≤ ⊤ from le_top) D]

end Sync

end OAI.NumberTheory.RankCircuits.Square
