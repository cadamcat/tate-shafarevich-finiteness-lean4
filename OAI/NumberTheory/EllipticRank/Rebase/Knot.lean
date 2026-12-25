-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Balance
public import OAI.NumberTheory.EllipticRank.Rebase.Half

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open VF

namespace Params
variable (z : Params)

theorem zero_seat : z.Seat 0 := by
  rw [Seat,show ((0:ℕˢ):ℤˢ) = 0 by (suffices q0 : @Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass)))) (@OfNat.ofNat Int (nat_lit 0) (@Zero.toOfNat0 Int
                                      (@MulZeroClass.toZero Int (@instMulZeroClassOfSemiring Int Int.instSemiring)))) from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                       have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ 0)
                                       have q3 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt 0) _ q2
                                       have q4 := Transfer.tr_eq _ _ (hnatCast 0) _ _ _ q3 (@Transfer.tr_std ShelfModel.Stage.first ℤ 0)
                                       exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); rfl]
  rw [load_zero]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
   have q6 := fun (q1 : ¬Scale.Mod (d z) 0) => Tropic.Step.cmp_z q3 (Scale.v (d z)) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
   exact Classical.byContradiction q6)

theorem unwind_seat_zero (p m) : z.unwind p 0 m = m := by
  rw [unwind,show ((0:ℕˢ):ℤˢ) = 0 by (suffices q0 : @Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass)))) (@OfNat.ofNat Int (nat_lit 0) (@Zero.toOfNat0 Int
                                        (@MulZeroClass.toZero Int (@instMulZeroClassOfSemiring Int Int.instSemiring)))) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                         have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ 0)
                                         have q3 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt 0) _ q2
                                         have q4 := Transfer.tr_eq _ _ (hnatCast 0) _ _ _ q3 (@Transfer.tr_std ShelfModel.Stage.first ℤ 0)
                                         exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); rfl]
  simp

theorem wide_floor : z.Wide z.floorWide := by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := floorWide z
                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                               let q5 := Tropic.Op.sub q4 q2 q2
                                               let q6 := Tropic.Step.one q4
                                               let q7 := Tropic.Op.sub q4 q2 q6
                                               let q8 := Scale.v (d z)
                                               let q9 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                                                 q6) fun h => q8) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => Tropic.Step.cost q4 q2)) }
                                               have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 0 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q2 7 rfl rfl)
                                                 (Tropic.Op.subRow q4 q2 q2)
                                               have q11 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                               have q14 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 q7 _ (@Tropic.spot_intro q4 q9 2 q7 7 rfl rfl) q6 _ (Tropic.spot_intro q4 q9 3 q6 7 rfl rfl) q2 _
                                                 (Tropic.spot_intro q4 q9 1 q2 7 rfl rfl) (@Tropic.Op.subRow q4 q2 q6)))
                                               have q18 := fun (q16 : ¬Tropic.Good q4 true false q7) => @Iff.mp (1 < q2) _ (Tropic.Op.ltNot q4 q6 q2) (@And.left _ _ (@gaps_floorWide z)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q2 q6)
                                                 (@Tropic.Step.sign_cover q4 q7 q16))
                                               have q19 := Tropic.Lin.ofGood q4 q9 true q6 false q7 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q4 q9 2 q7 7 rfl rfl) (Classical.byContradiction q18)
                                               have q22 := fun (q13 : ¬Tropic.Good q4 true false q2) => have q15 := (Tropic.Lin.ofGood _ _ true q6 true _ _ (Tropic.spot_intro q4 q9 1 q2 7 rfl rfl) (Tropic.Step.sign_cover _ _ q13) :);
                                                 have q20 := (Tropic.Lin.plus q4 q9 true q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q15 (Tropic.Pack.spot (Nat.pow 7 2)) q19 :);
                                                 (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q4 q9 3 q6 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q20) 0 (@Tropic.checked q4 q9 _ 7 rfl rfl) (Tropic.Step.pos_one q4) :)
                                               have q24 := @Iff.mp _ (¬Tropic.Cmp q4 q2 q8 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                               let q25 := Tropic.Step.two q4
                                               have q26 := @Iff.mp _ (¬Tropic.Cmp q4 q25 (Scale.v z.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                               have q27 := Tropic.Step.cmp_link q4 (Scale.v z.sharp) (Scale.v z.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q26)
                                               have q28 := Tropic.spot_intro q4 q9 5 (Tropic.Step.cost q4 q8) 7 rfl rfl
                                               have q29 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.u) q8 q6) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                               have q30 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q4 q9 4 q8 7 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q4 q8) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q4
                                                 (Tropic.Mag.join q4 q2 q8))
                                               have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q9 _ q8 _ (@Tropic.spot_intro q4 q9 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ q2 q8 (@Tropic.Mag.rootMark q4 _))) _ q30
                                               have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q9 _ _ (@Tropic.Mag.ofOne q4 q9 _ (Tropic.spot_intro q4 q9 3 q6 7 rfl rfl))) _ q31
                                               have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q9 3 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q9 4 q8 7 rfl rfl) q24 q27 _ q32 (@Tropic.checked q4 q9 _ 7 rfl rfl)
                                               have q34 := Tropic.spot_intro q4 q9 6 (Tropic.Step.cost q4 q2) 7 rfl rfl
                                               have q35 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.u) q2 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                               have q36 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q4 q9 1 q2 7 rfl rfl) _ _ q34 (Tropic.Step.cost_lb q4 q2) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q4
                                                 (Tropic.Mag.join q4 q2 q8))
                                               have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q9 _ q2 _ (@Tropic.spot_intro q4 q9 6 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ q2 q8 (@Tropic.Mag.rootMark q4 _))) _ q36
                                               have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q9 _ _ (@Tropic.Mag.ofOne q4 q9 _ (Tropic.spot_intro q4 q9 3 q6 7 rfl rfl))) _ q37
                                               have q41 := fun (q23 : ¬Tropic.Cmp q4 q8 q2 q6) => have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q9 3 q6 7 rfl rfl) _ _
                                                 (Tropic.spot_intro q4 q9 1 q2 7 rfl rfl) q23 q27 _ q38 (@Tropic.checked q4 q9 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q39) :)
                                               have q42 := @And.intro (0 ≤ q2) (Scale.Mod (d z) q2) (Classical.byContradiction q22) (Classical.byContradiction q41)
                                               have q46 := fun (q1 : ¬Wide z q2) => have q44 := (fun (q12 : Tropic.Good q4 true true q5) => have q43 := (@And.intro (Width z q2) _ q42 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q2 q2) q12) :);
                                                 (q1 q43 :) :); (Tropic.Lin.finish q4 q9 true q5 true (Tropic.Pack.spot (Nat.pow 7 0)) (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) q11 0 (@Tropic.checked q4 q9 _ 7 rfl rfl) q44 :)
                                               exact Classical.byContradiction q46)

end Params

namespace Plates
section
variable {plain : Bool} (z : Plates plain)
variable [Pages z]
variable {s p} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem double_one : z.ver₂ s p 1 = Hom.id _ := by
  have hw := z.wide_floor
  have e := z.ey₂_vy₂ hs hp hw.1.diag
  rw [z.vy₂_one hp hw.1, Hom.comp_id] at e
  ext y
  obtain ⟨x,rfl⟩ := (z.ey₂_wide hs hp hw).1 y
  simpa using (Hom.congr e x).symm

theorem wrap_pour {q} (hq : z.Seat q) (m) : Wrap (z.pour s p q m) z.B :=
  ⟨z.pour_surj hs hp hq m,z.roll_le_tray hs hp hq m,z.pour_ker hs hp hq m⟩

theorem tray_base : z.tray s p 0 .canon = (z.Y₂ s p).rollIm (z.B/2) := by
  simpa only [Params.unwind_seat_zero] using z.tray_unwind hs hp z.zero_seat

theorem mount_ey {x} (hx : z.Width x) :
    Mounts (z.ey₂ s p x) (z.ey s p x) (z.slice x p) (z.pour s p 0 .canon) := by
  have h := z.pour_ey hs hp z.zero_seat hx
  rwa [show ((0:ℕˢ):ℤˢ) = 0 by (suffices q0 : @Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass)))) (@OfNat.ofNat Int (nat_lit 0) (@Zero.toOfNat0 Int
                                  (@MulZeroClass.toZero Int (@instMulZeroClassOfSemiring Int Int.instSemiring)))) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                   have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ 0)
                                   have q3 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt 0) _ q2
                                   have q4 := Transfer.tr_eq _ _ (hnatCast 0) _ _ _ q3 (@Transfer.tr_std ShelfModel.Stage.first ℤ 0)
                                   exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); rfl,z.powMat_zero,
    z.double_one hs hp,Hom.id_comp] at h

theorem dim_eye_arc {x} (hx : z.Width x) (e : s.t * p.log = x)
    {T} (t : T ≤ (z.arc p x s.a s.b).range) :
    ((z.ey s p x).image T).dim = T.dim := by
  have i := ((z.ey_arc_surj hs hp hx e).range)
  rw [Hom.range,Hom.image_comp,Hom.image_top] at i
  have d := (z.ey s p x).dim_inf_ker_add_image (z.arc p x s.a s.b).range
  have f := z.arc_free_mass hp hx s.a_pos s.lt.le (slot_slice p s).2.2
  rw [show x * (hlog (s.b/s.a) / p.log) = s.mu from e ▸ slot_share p s] at f
  rw [i,f.dim,Obj.Sub.dim_top,(z.free_Y_mass hs hp z.valid_canon).dim] at d
  apply sub_eq_zero.mp
  linarith [Obj.Sub.dim_mono (inf_le_inf t (le_refl (z.ey s p x).ker)),
    (T ⊓ (z.ey s p x).ker).dim_nonneg, (z.ey s p x).dim_inf_ker_add_image T]

end

variable (z : Plates true)

/-- Double-bar slot binding, defined via evaluation at one wide width. -/
def knot₂ (U : z.C.Zone z.w) (s p) :=
  (z.ey₂ s p z.floorWide).image (z.bind₂ U p z.floorWide)

/-- Single-bar slot binding in each mode, via pouring. -/
def knot (U : z.C.Zone z.w) (s p m) :=
  drip (z.pour s p 0 m) (z.knot₂ U s p)

theorem legal_knot₂ : Legal z.knot₂ := by unfold knot₂; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_2) (Plot.app (Plot.app
                                            (Sheets.legal_V₂ z.toSheets J_2) (legal_auto (Params.floorWide z.toParams) J_2)) ‹Plot x_2›)) (Plot.app (Plot.app (legal_Y₂ z J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                            (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (legal_ey₂ z J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                            (plot_id J_2)))) ‹Plot x_2›) (legal_auto (Params.floorWide z.toParams) J_2))) (Plot.app (Plot.app (Plot.app (legal_bind₂ z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›) (legal_auto (Params.floorWide z.toParams) J_2))
theorem legal_knot : Legal z.knot := by unfold knot; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                          (legal_drip J_3) (Plot.app (Plot.app (legal_Y₂ z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
                                          (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                                          (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›))
                                          (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                                          (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (legal_auto 0 J_3)) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pour z J_3) (Plot.app
                                          (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app
                                          (legal_ieval_const r_2 J_3) (plot_id J_3)))) (legal_auto 0 J_3)) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (legal_knot₂ z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
  (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))

theorem knot₂_mono {U V} (h : U ≤ V) (s p) :
    z.knot₂ U s p ≤ z.knot₂ V s p :=
  Hom.image_mono _ (z.bind₂_mono h ..)

theorem knot_mono {U V} (h : U ≤ V) (s p m) :
    z.knot U s p m ≤ z.knot V s p m :=
  drip_mono _ (z.knot₂_mono h ..)

end Plates

open OAI.NumberTheory.RankCircuits.HX.Obj

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p} (hs : z.Live s) (hp : z.Has p)
include u hs hp

theorem dim_eye {x} (hx : z.Width x) :
    ((z.ey s p x).image (z.bind U p x)).dim =
      (((z.ey₂ s p x).image (z.bind₂ U p x)).roll z.B).dim :=
  dim_crop (z.mount_ey hs hp hx) (z.wrap_pour hs hp z.zero_seat _)
    (z.free_V₂_dim hp _) (z.free_Y₂_mass hs hp)
    (half_pos z.B_pos).le (half_lt_self z.B_pos).le rfl
    (z.tray_base hs hp) (u.free_bind₂ hp hx)

set_option maxHeartbeats 4000000 in
theorem dim_eye_arc {x} (e : s.t*p.log = x) :
    ((z.ey s p x).image ((z.arc p x s.a s.b).image (z.bind U p x))).dim =
      z.B * (z.mass U * z.G.res s.mu) := by
  have slim : z.Slim x := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := z.toParams
                              have q3 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 := Scale.v (Params.basic q2)
                              let q7 := Params.ledge q2
                              let q8 := Tropic.Step.one q5
                              have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q8) (@Iff.refl _) q3
                              let q10 := Tropic.Step.two q5
                              let q11 := q2.toSettings
                              have q12 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Scale.v q11.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                              have q13 := Tropic.Step.cmp_link q5 (Scale.v q11.sharp) (Scale.v q11.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q12)
                              have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              let q16 := Tropic.Op.inv q5 2
                              have q17 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q5 q8 2) (Tropic.Op.oneRow q5)
                              let q18 := Params.slotCap q2
                              let q19 := Params.floorWide q2
                              let q20 := Tropic.Op.sub q5 q7 q8
                              let q21 := Tropic.Op.sub q5 x q7
                              let q22 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q7) (Tropic.fork q5 2 (fun h => HPrime.log p) fun h => q16))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q18) fun h => Tropic.Step.cost q5 q18) (Tropic.fork q5 6 (fun h => q19) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19)
                                                                 fun h => q6)))) (Tropic.fork q5 13 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q6) fun h => 1 / 2) (Tropic.fork q5 11 (fun h => Tropic.Op.sub q5 (1 / 2)
                                (HPrime.log p)) (Tropic.fork q5 12 (fun h => q20) fun h => Slot.t s))) (Tropic.fork q5 15 (Tropic.fork q5 14 (fun h => Slot.t s * HPrime.log p) fun h => q21) (Tropic.fork q5 16 (fun h => x) (Tropic.fork q5 17
                                (fun h => Tropic.Op.sub q5 (Slot.t s * HPrime.log p) x) fun h => Tropic.Op.sub q5 (Slot.t s) q18)))) }
                              have q23 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q22 10 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 3 q16 19 rfl rfl) _ _ q17
                              have q24 := Tropic.spot_intro q5 q22 2 (HPrime.log p) 19 rfl rfl
                              have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q22 11 _ 19 rfl rfl) _ _ q24 _ _ (Tropic.spot_intro q5 q22 10 (1 / 2) 19 rfl rfl) (Tropic.Op.subRow q5 (1 / 2) (HPrime.log p))
                              have q26 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
                              have q27 := Tropic.spot_intro q5 q22 11 (Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) 19 rfl rfl
                              have q28 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q5 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                              have q30 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                              have q32 := fun (q14 : ¬Tropic.Promo q5 true q16 (HPrime.log p)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q14)
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q27 q28) :);
                                (Tropic.Lin.finish q5 q22 true q16 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro q5 _ 3 q16 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 19 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 2)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))
                                   (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0 (@Tropic.checked q5 q22 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q30) :)
                              have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
                              have q36 := fun (q34 : Tropic.Good q5 false false q16) => Tropic.Op.scalePos _ _ _ _ q30 (Tropic.Step.of_zero _ _ true q34)
                              let q37 := Scale.v q11.u
                              have q38 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q37) q18) q19)
                              have q39 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q38)
                              have q40 := Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q11 p) hp) (Tropic.Step.cmp_link _ q10 _ _ q33 q36)
                                (Tropic.Mag.rightMark _ _ _ _ q39)
                              have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q20 _ (@Tropic.spot_intro q5 q22 12 q20 19 rfl rfl) q8 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) q7 _
                                (Tropic.spot_intro q5 q22 1 q7 19 rfl rfl) (@Tropic.Op.subRow q5 q7 q8))) _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.rscale q5 q22 q16 _ (Tropic.spot_intro q5 q22 3 q16 19 rfl rfl) q8 _
                                (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) 2 1 q30))
                              have q44 := Tropic.spot_intro q5 q22 13 (Slot.t s) 19 rfl rfl
                              have q45 := Tropic.spot_intro q5 q22 14 (Slot.t s * HPrime.log p) 19 rfl rfl
                              have q47 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (Slot.t s)
                              have q49 := fun (q46 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) q47 (Slot.t_pos s) (Tropic.Step.of_zero q5 (Slot.t s) true q46)
                              have q50 := Tropic.Step.prod_nz q5 (Slot.t s) (HPrime.log p) (Slot.t s * HPrime.log p) rfl q49 (Tropic.Step.cmp_link _ q10 _ _ q33 q36)
                              have q51 := Tropic.Mag.ofMul _ _ _ _ q44 _ _ q24 _ _ q45 rfl q50
                              have q52 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q18) q19) q37) _ q51
                              have q53 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q18) q19) q37)
                              have q54 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q53)
                              have q55 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q22 5 _ 19 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q54)
                              have q56 := @Iff.mp _ (¬Tropic.Cmp q5 q37 q18 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                              have q57 := Tropic.spot_intro q5 q22 5 (Tropic.Step.cost q5 q18) 19 rfl rfl
                              have q58 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q18) q19) q37)
                              have q59 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q22 4 q18 19 rfl rfl) _ _ q57 (Tropic.Step.cost_lb q5 q18) (Tropic.Step.cmp_z _ _ _ _ q56) q58
                              have q60 := Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.plus _ _ _ _ q55 _ q59)
                              have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q21 _ (@Tropic.spot_intro q5 q22 15 q21 19 rfl rfl) q7 _ (Tropic.spot_intro q5 q22 1 q7 19 rfl rfl) x _
                                (@Tropic.spot_intro q5 q22 16 x 19 rfl rfl) (@Tropic.Op.subRow q5 x q7))) _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 17 _ 19 rfl rfl) x _
                                (@Tropic.spot_intro q5 q22 16 x 19 rfl rfl) _ _ q45 (@Tropic.Op.subRow q5 _ x)))
                              have q63 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q42)
                              have q69 := fun (q67 : ¬Tropic.Good q5 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) q47 (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q67)
                              have q72 := fun (q70 : ¬Tropic.Good q5 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.sign_cover _ _ q70)
                              have q73 := Tropic.Step.prod_sign q5 (Slot.t s) (HPrime.log p) (Slot.t s * HPrime.log p) rfl false false (Classical.byContradiction q69) (Classical.byContradiction q72)
                              have q74 := Tropic.spot_intro q5 q22 17 (Tropic.Op.sub q5 (Slot.t s * HPrime.log p) x) 19 rfl rfl
                              have q75 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ x) e)
                              have q76 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Lin.ofGood _ _ _ x false _ _ q45 q73) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17)))
                                (Tropic.Lin.ofGood _ _ _ x _ _ _ q74 q75)
                              have q77 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ x _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 17 _ 19 rfl rfl) x _ (Tropic.spot_intro q5 q22 16 x 19 rfl rfl) _ _ q45
                                (@Tropic.Op.subRow q5 _ x))) _ q76
                              have q79 := fun (q66 : ¬Tropic.Good q5 true false x) => Tropic.Lin.finish q5 q22 true x false (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.spot_intro q5 q22 16 x 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))))) q77 0 (@Tropic.checked q5 q22 _ 19 rfl rfl) q66
                              have q86 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ x) e)
                              have q89 := fun (q87 : ¬Tropic.Good q5 true false q16) => Tropic.Op.scalePos _ _ _ _ q30 (Tropic.Step.sign_cover _ _ q87)
                              have q90 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q5 q22 3 q16 19 rfl rfl) (Classical.byContradiction q89)
                              have q91 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q90 2
                              have q92 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q74 q86) _ q91
                              have q96 := fun (q94 : Tropic.Good q5 true true q20) => @Iff.mp (1 < q7) _ (Tropic.Op.ltNot q5 q8 q7) (@And.left _ _ (@Params.ledge_gaps q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q7 q8) q94)
                              have q102 := fun (q99 : Tropic.Good q5 false false q20) => have q100 := (@Iff.mpr _ (Tropic.Good q5 true true q20) (Tropic.Op.leSub q5 q7 q8) (Tropic.Step.of_zero _ _ true q99) :);
                                (@Iff.mp (1 < q7) _ (Tropic.Op.ltNot q5 q8 q7) (And.left (Params.ledge_gaps q2)) q100 :)
                              have q106 := Tropic.spot_intro q5 q22 18 (Tropic.Op.sub q5 (Slot.t s) q18) 19 rfl rfl
                              have q107 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Slot.t s) q18)) (Tropic.Op.leSub q5 (Slot.t s) q18) (@And.right _ _ (@And.right _ _ hs))
                              have q108 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q106 q107
                              have q112 := fun (q104 : ¬Tropic.Promo q5 true (Slot.t s) q18) => have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 4 q18 19 rfl rfl) q104 :); have q109 := (Tropic.Lin.plus _ _ _ _
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))) q108 :); have q110 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ _ _
                                (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 18 _ 19 rfl rfl) q18 _ (Tropic.spot_intro q5 q22 4 q18 19 rfl rfl) _ _ q44 (@Tropic.Op.subRow q5 _ q18))) _ q109 :);
                                (Tropic.Lin.finish q5 q22 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 19 13)) q44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.Pack.spot
                                   (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))))) q110 0
                                   (@Tropic.checked q5 q22 _ 19 rfl rfl) (@Iff.mp _ _ q47 (Slot.t_pos s)) :)
                              have q113 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q112)
                              have q114 := Tropic.Mag.weak _ _ _ q10 _ _ q44 _ _ (Tropic.spot_intro q5 q22 4 q18 19 rfl rfl) q113 q49 q58
                              have q117 := @Iff.mp _ (¬Tropic.Cmp q5 q18 q19 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                              have q118 := @Iff.mp _ (¬Tropic.Cmp q5 q37 q19 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                              have q119 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q22 6 q19 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q19) (Tropic.Step.cmp_z _ _ _ _ q118) q58
                              have q120 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q22 _ q19 _ (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q19 (Tropic.Mag.leftMark _ _ _ _ q53))) _ q119
                              have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ q120
                              have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 6 q19 19 rfl rfl) q117 q13 _ q121 (@Tropic.checked q5 q22 _ 19 rfl rfl)
                              have q123 := @Iff.mp _ (¬Tropic.Cmp q5 q37 q6 q8) (@Iff.refl _) (@And.left _ _ (@Params.gaps_basic q2))
                              have q124 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q22 8 q6 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 9 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q123) q58
                              have q125 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q22 _ q6 _ (@Tropic.spot_intro q5 q22 9 _ 19 rfl rfl) (@Tropic.Mag.leftMark q5 _ q6 q18 q54)) _ q124
                              have q126 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ q125
                              have q127 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 8 q6 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                (Params.ledge_gaps q2)))) q13 _ q126 (@Tropic.checked q5 q22 _ 19 rfl rfl)
                              have q129 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 4 q18 19 rfl rfl) q56 q13 _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.ofUnit q5 q22 _ _
                                (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q55 _ q59)) (@Tropic.checked q5 q22 _ 19 rfl rfl)
                              have q139 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q37) q18) q19)
                              have q143 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.marked q5 q22 _ q18 _ q57
                                (@Tropic.Mag.rightMark q5 _ _ q18 (Tropic.Mag.leftMark _ _ _ _ q38))) _ (@Tropic.Mag.weak q5 q22 _ q10 q18 _ (Tropic.spot_intro q5 q22 4 q18 19 rfl rfl) _ _ q57 (Tropic.Step.cost_lb q5 q18)
                                (Tropic.Step.cmp_z _ _ _ _ q56) q139))
                              have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 4 q18 19 rfl rfl) q56 q13 _ q143 (@Tropic.checked q5 q22 _ 19 rfl rfl)
                              have q145 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.marked q5 q22 _ q19 _
                                (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q19 q38)) _ (@Tropic.Mag.weak q5 q22 _ q10 q19 _ (Tropic.spot_intro q5 q22 6 q19 19 rfl rfl) _ _
                                (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q19) (Tropic.Step.cmp_z _ _ _ _ q118) q139))
                              have q146 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 6 q19 19 rfl rfl) q117 q13 _ q145 (@Tropic.checked q5 q22 _ 19 rfl rfl)
                              have q148 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.marked q5 q22 _ q6 _
                                (@Tropic.spot_intro q5 q22 9 _ 19 rfl rfl) (@Tropic.Mag.leftMark q5 _ q6 q37 q39)) _ (@Tropic.Mag.weak q5 q22 _ q10 q6 _ (Tropic.spot_intro q5 q22 8 q6 19 rfl rfl) _ _
                                (@Tropic.spot_intro q5 q22 9 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q123) q139))
                              have q149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 8 q6 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                (Params.ledge_gaps q2)))) q13 _ q148 (@Tropic.checked q5 q22 _ 19 rfl rfl)
                              have q151 := fun (q1 : ¬Params.Slim q2 x) => have q81 := (fun (q65 : ¬Tropic.Good q5 true false q21) => have q80 := (@And.intro (0 ≤ x) _ (Classical.byContradiction q79) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 x q7)
                                (@Tropic.Step.sign_cover q5 q21 q65)) :); (q1 q80 :) :); have q83 := (fun (q64 : Tropic.Promo q5 false q20 q21) => Tropic.Step.promo_sign _ _ _ _ q64 (Classical.byContradiction q81) :);
                                have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 15 q21 19 rfl rfl) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ q63 (Tropic.Pack.spot (Nat.pow 19 15)) q84 :); have q98 := (fun
                                (q61 : ¬Tropic.Cmp q5 q10 q20 (Slot.t s * HPrime.log p)) => have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))
                                (Tropic.Lin.ofSmall _ _ true _ true _ _ q45 q61) _ q92 :); (Tropic.Lin.finish q5 q22 true q20 true (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.spot_intro q5 q22 12 q20 19 rfl rfl) (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 19 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 19 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 19 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1)))))) (Tropic.Pack.spot
                                (Nat.pow 19 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2))))
                                (Tropic.Lin.plus _ _ _ _ _ q85 _ q93) 0 (@Tropic.checked q5 q22 _ 19 rfl rfl) q96 :) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 12 q20 19 rfl rfl) _ _ q45
                                (Classical.byContradiction q98) q102 q58 :); have q131 := (fun (q43 : Tropic.Cmp q5 q10 q7 q20) => have q115 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q22 _ _
                                (@Tropic.Mag.weak q5 q22 _ q37 _ _ q24 q8 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q11 p) hp) (Tropic.Step.cmp_link _ q10 _ _ q33 q36)
                                (@Tropic.Mag.rightMark q5 _ _ q37 q53)) _ (@Tropic.Mag.weak q5 q22 _ q10 q7 _ (Tropic.spot_intro q5 q22 1 q7 19 rfl rfl) q20 _ (Tropic.spot_intro q5 q22 12 q20 19 rfl rfl) q43
                                (@Tropic.Step.cmp_z q5 q6 q7 q8 q9) q58)) _ (Tropic.Mag.plus _ _ _ _ q103 _ q114) :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _
                                (Tropic.spot_intro q5 q22 1 q7 19 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q60 _ q115) (@Tropic.checked q5 q22 _ 19 rfl rfl) :); have q128 := (Tropic.Mag.joinOut _ _ _ _
                                (Tropic.Mag.joinOut _ _ _ _ q116 q122) q127 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q128 q129) :) :); have q132 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                (Tropic.spot_intro q5 q22 12 q20 19 rfl rfl) q131 :); have q138 := (fun (q41 : ¬Tropic.Cmp q5 q10 q7 q16) => have q133 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                (Tropic.spot_intro q5 q22 3 q16 19 rfl rfl) q41 :); have q134 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q133 2 :); have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                (Nat.pow 19 12)) q132 _ q134 :); have q136 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q42) _ q135 :); (Tropic.Lin.finish q5 q22 false q7 false (Tropic.Pack.spot (Nat.pow 19 1))
                                (Tropic.spot_intro q5 q22 1 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 0)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                (Nat.pow 19 0)) 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2))) q136 0 (@Tropic.checked q5 q22 _ 19 rfl rfl)
                                (Tropic.Step.cmp_z _ _ _ _ q9) :) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 3 q16 19 rfl rfl) (Classical.byContradiction q138)
                                (Tropic.Step.cmp_z _ _ _ _ q9) q139 :); have q141 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q22 _ q10 q16 _ (Tropic.spot_intro q5 q22 3 q16 19 rfl rfl) _ _ q24 q33 q36
                                (@Tropic.Mag.twoMark q5 _)) _ q140 :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q9 q13 _
                                (Tropic.Mag.plus _ _ _ _ q40 _ q141) (@Tropic.checked q5 q22 _ 19 rfl rfl) :); have q147 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q142 q144) q146 :);
                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q147 q149) :)
                              exact Classical.byContradiction q151)
  have hx := z.slim_width slim
  rw [z.dim_eye_arc hs hp hx e (Hom.image_le_range ..), ← Plates.heat,
    u.heat_eq hp slim (slot_slice p s)]
  rw [← slot_share p s,e, Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := z.toParams
                                             let q3 := q2.toSettings
                                             let q4 := q3.G
                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                             let q7 := q3.bar
                                             let q8 := Tropic.Step.one q6
                                             have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.bigger q2)) q7 q8) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))
                                             let q10 := Scale.v q3.r
                                             have q11 := Tropic.Step.cmp_link q6 q10 q7 q8 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                             let q12 := Scale.v q3.h
                                             let q13 := Scale.v q4
                                             let q14 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v (Params.d q2)) q10) q12) q13
                                             have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q14)
                                             have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                             let q17 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q7) fun h => q12)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                               Tropic.Step.cost q6 q12) fun h => q13) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q13) fun h => x)) }
                                             have q18 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9) q16
                                             have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                               (@Params.gaps_d q2))) q11 _ q18 (@Tropic.checked q6 q17 _ 7 rfl rfl)
                                             have q20 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                             have q21 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q12 q8) (@Iff.refl _) (And.left (And.right q20))
                                             have q22 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl)
                                             have q23 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q22) _ (@Tropic.Mag.plus q6 q17 q14 _ (@Tropic.Mag.marked q6 q17 q14 q12 _ (@Tropic.spot_intro q6 q17 3 _ 7 rfl rfl)
                                               (@Tropic.Mag.rightMark q6 q14 _ q12 q15)) _ (@Tropic.Mag.weak q6 q17 q14 _ q12 _ (Tropic.spot_intro q6 q17 2 q12 7 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 3 _ 7 rfl rfl)
                                               (@Tropic.Step.cost_lb q6 q12) (@Tropic.Step.cmp_z q6 q10 q12 q8 q21) (@Tropic.Mag.twoMark q6 q14)))
                                             have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q12 7 rfl rfl) q21 q11 _ q23 (@Tropic.checked q6 q17 _ 7 rfl rfl)
                                             have q25 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q17 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q6 q14 _ q13 (Tropic.Mag.rootMark q6 q14))
                                             have q26 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q13 q8) (@Iff.refl _) (@And.right _ _ (And.right q20))
                                             have q27 := Tropic.spot_intro q6 q17 5 (Tropic.Step.cost q6 q13) 7 rfl rfl
                                             have q28 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q6) _ _ (Tropic.spot_intro q6 q17 4 q13 7 rfl rfl) _ _ q27 (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q26)
                                               (Tropic.Mag.twoMark q6 q14)
                                             have q29 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q22) _ (Tropic.Mag.plus _ _ _ _ q25 _ q28)
                                             have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 q13 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                               (And.right q20))) q11 _ q29 (@Tropic.checked q6 q17 _ 7 rfl rfl)
                                             have q31 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q24) q30
                                             have q33 := fun (q1 : ¬Scale.Mod q4 x) => have q32 := (Tropic.Mag.joinOut _ _ _ _ q31 (@Tropic.Mag.forceOut q6 q17 q14 q13 q8 _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) x _
                                               (@Tropic.spot_intro q6 q17 6 x 7 rfl rfl) q1 q11 _ (@Tropic.Mag.weak q6 q17 q14 _ x _ (@Tropic.spot_intro q6 q17 6 x 7 rfl rfl) q8 _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl)
                                               (@And.right _ _ hx) (@Tropic.Step.cmp_z q6 q13 x q8 q1) (@Tropic.Mag.leftMark q6 q14 _ q10 (Tropic.Mag.leftMark _ _ _ _ q15))) (@Tropic.checked q6 q17 _ 7 rfl rfl)) :);
                                               (Tropic.Mag.finish _ _ q32 :)
                                             exact Classical.byContradiction q33)) ((slot_slice p s).share_mod _)]
  ring

theorem ey₂_mono {x y} (hx : z.Width x) (hy : z.Width y) (h : x ≤ₐ[z.sharp.v] y) :
    (z.ey₂ s p x).image (z.bind₂ U p x) ≤ (z.ey₂ s p y).image (z.bind₂ U p y) := by
  have i := (z.ey₂ s p y).image_mono (u.vy₂ hp (hx.pass hy h))
  rwa [← Hom.image_comp,z.ey₂_vy₂ hs hp (hx.pass hy h),z.double_one hs hp,Hom.id_comp] at i

set_option maxHeartbeats 4000000 in
/-- Double-bar evaluation on binding is sharp: kernel is reduced cold
kernel on cut; image free of expected density. -/
theorem kernel_eye {x} (hx : z.Wide x) :
    z.bind₂ U p x ⊓ (z.ey₂ s p x).ker =
      z.onDouble p (z.restrict U x ⊓ (z.ev s x).ker) ∧
    ((z.ey₂ s p x).image (z.bind₂ U p x)).Free (2*z.B) (z.mass U * z.G.res s.mu) := by
  let J := (z.ey₂ s p x).image (z.bind₂ U p x)
  have b := z.B_pos
  have lower : 2*z.B * (z.mass U * z.G.res s.mu) ≤ J.dim := by
    have slim : z.Slim (s.t*p.log) := by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := z.toParams
                                          let q3 := HPrime.log p
                                          let q4 := Slot.t s * q3
                                          have q5 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                          let q8 := Scale.v (Params.basic q2)
                                          let q9 := Params.ledge q2
                                          let q10 := Tropic.Step.one q7
                                          have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10) (@Iff.refl _) q5
                                          let q12 := Tropic.Step.two q7
                                          let q13 := q2.toSettings
                                          let q14 := Scale.v q13.G
                                          have q15 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q14 q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                          have q16 := Tropic.Step.cmp_link q7 (Scale.v q13.sharp) q14 q10 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                          have q18 := Tropic.Op.ltNot q7 (Tropic.Step.zero q7) (Slot.t s)
                                          have q20 := fun (q17 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) q18 (Slot.t_pos s) (Tropic.Step.of_zero q7 (Slot.t s) true q17)
                                          have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q23 := Tropic.Op.inv q7 2
                                          let q24 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                          have q25 := Tropic.Op.scaleMul _ _ _ q24 _ _ (Tropic.Op.divRow q7 q10 2) (Tropic.Op.oneRow q7)
                                          let q26 := Params.slotCap q2
                                          let q27 := Tropic.Op.sub q7 q9 q10
                                          let q28 := Params.floorWide q2
                                          let q29 := Tropic.Op.sub q7 q24 q3
                                          let q30 := Tropic.Op.sub q7 (Slot.t s) q26
                                          let q31 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => Slot.t s) fun h =>
                                                                             q3)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q4) fun h => Tropic.Step.cost q7 q26) (Tropic.fork q7 6 (fun h => q26) fun h => q27))) (Tropic.fork q7 11
                                            (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q28) fun h => Tropic.Step.cost q7 q28) (Tropic.fork q7 10 (fun h => q8) fun h => Tropic.Step.cost q7 q8)) (Tropic.fork q7 13 (Tropic.fork q7 12
                                            (fun h => q24) fun h => q23) (Tropic.fork q7 14 (fun h => q29) (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 q4 q9) fun h => q30)))) }
                                          have q32 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q31 12 q24 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 13 q23 17 rfl rfl) _ _ q25
                                          have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q31 14 q29 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 3 q3 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 12 q24 17 rfl rfl)
                                            (Tropic.Op.subRow q7 q24 q3)
                                          have q34 := Tropic.Lin.ofZero _ _ true q23 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
                                          have q36 := @Iff.mp _ (Tropic.Good q7 true true q29) (Tropic.Op.leSub q7 q24 q3) (And.left (HPrime.log_bounds p))
                                          have q37 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q7 q31 14 q29 17 rfl rfl) q36
                                          have q39 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                          have q41 := fun (q21 : ¬Tropic.Promo q7 true q23 q3) => have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q31 3 q3 17 rfl rfl) q21 :); have q38 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))) q37 :);
                                            (Tropic.Lin.finish q7 q31 true q23 true (Tropic.Pack.spot (Nat.pow 17 13)) (@Tropic.spot_intro q7 _ 13 q23 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                               (Tropic.Pack.spot (Nat.pow 17 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 13)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14))
                                               (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 17 14))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q38) 0 (@Tropic.checked q7 q31 _ 17 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q39) :)
                                          have q42 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q41)
                                          have q45 := fun (q43 : Tropic.Good q7 false false q23) => Tropic.Op.scalePos _ _ _ _ q39 (Tropic.Step.of_zero _ _ true q43)
                                          have q46 := Tropic.Step.prod_nz q7 (Slot.t s) q3 q4 rfl q20 (Tropic.Step.cmp_link _ q12 _ _ q42 q45)
                                          have q47 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q31 2 (Slot.t s) 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 3 q3 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 4 q4 17 rfl rfl) (@Eq.refl
                                            (NSA.Obj.El (fixed ℝ)) q4) q46
                                          let q48 := Scale.v q13.u
                                          let q49 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q26) q28) q48
                                          have q50 := Tropic.Mag.leftMark q7 q49 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q26) q28) q48 (Tropic.Mag.rootMark q7 q49)
                                          have q51 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q50)
                                          have q52 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q31 5 _ 17 rfl rfl) q51
                                          have q53 := @Iff.mp _ (¬Tropic.Cmp q7 q48 q26 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                          have q54 := Tropic.spot_intro q7 q31 5 (Tropic.Step.cost q7 q26) 17 rfl rfl
                                          have q55 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q31 6 q26 17 rfl rfl) _ _ q54 (Tropic.Step.cost_lb q7 q26) (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Mag.twoMark q7 q49)
                                          have q56 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q47) _ (Tropic.Mag.plus _ _ _ _ q52 _ q55)
                                          have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 3 q3 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 0 q10 17 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q13 p) hp)
                                            (Tropic.Step.cmp_link _ q12 _ _ q42 q45) (@Tropic.Mag.rightMark q7 q49 _ q48 (Tropic.Mag.rootMark q7 q49))
                                          have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q31 _ (@Tropic.Lin.rscale q7 q31 q23 _ (Tropic.spot_intro q7 q31 13 q23 17 rfl rfl) q10 _
                                            (Tropic.spot_intro q7 q31 0 q10 17 rfl rfl) 2 1 q39)) _ (@Tropic.Lin.rzNeg q7 q31 _ (@Tropic.Lin.radd q7 q31 q27 _ (Tropic.spot_intro q7 q31 7 q27 17 rfl rfl) q10 _
                                            (Tropic.spot_intro q7 q31 0 q10 17 rfl rfl) q9 _ (Tropic.spot_intro q7 q31 1 q9 17 rfl rfl) (@Tropic.Op.subRow q7 q9 q10)))
                                          let q61 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q48) q26) q28
                                          have q62 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q61)
                                          have q63 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q62)
                                          have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 3 q3 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 0 q10 17 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q13 p) hp)
                                            (Tropic.Step.cmp_link _ q12 _ _ q42 q45) q63
                                          have q67 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q31 0 q10 17 rfl rfl)
                                          have q68 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q67) _ (@Tropic.Mag.plus q7 q31 q61 _ (@Tropic.Mag.marked q7 q31 q61 q26 _ q54 (@Tropic.Mag.rightMark q7 q61 _ q26 q62)) _
                                            (@Tropic.Mag.weak q7 q31 q61 q12 q26 _ (Tropic.spot_intro q7 q31 6 q26 17 rfl rfl) _ _ q54 (Tropic.Step.cost_lb q7 q26) (Tropic.Step.cmp_z _ _ _ _ q53) (@Tropic.Mag.twoMark q7 q61)))
                                          have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 6 q26 17 rfl rfl) q53 q16 _ q68 (@Tropic.checked q7 q31 _ 17 rfl rfl)
                                          have q70 := @Iff.mp _ (¬Tropic.Cmp q7 q26 q28 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                          have q71 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q31 9 _ 17 rfl rfl) (@Tropic.Mag.rightMark q7 q61 _ q28 (Tropic.Mag.rootMark q7 q61))
                                          have q72 := @Iff.mp _ (¬Tropic.Cmp q7 q48 q28 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                          have q73 := Tropic.spot_intro q7 q31 9 (Tropic.Step.cost q7 q28) 17 rfl rfl
                                          have q74 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q31 8 q28 17 rfl rfl) _ _ q73 (Tropic.Step.cost_lb q7 q28) (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Mag.twoMark q7 q61)
                                          have q75 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q67) _ (Tropic.Mag.plus _ _ _ _ q71 _ q74)
                                          have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 8 q28 17 rfl rfl) q70 q16 _ q75 (@Tropic.checked q7 q31 _ 17 rfl rfl)
                                          have q78 := @Iff.mp _ (¬Tropic.Cmp q7 q28 q8 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                          have q79 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q62)
                                          have q80 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q31 11 _ 17 rfl rfl) q79
                                          have q81 := @Iff.mp _ (¬Tropic.Cmp q7 q48 q8 q10) (@Iff.refl _) (@And.left _ _ (@Params.gaps_basic q2))
                                          have q82 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q31 10 q8 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 11 _ 17 rfl rfl) (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q81)
                                            (Tropic.Mag.twoMark q7 q61)
                                          have q83 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q67) _ (Tropic.Mag.plus _ _ _ _ q80 _ q82)
                                          have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 10 q8 17 rfl rfl) q78 q16 _ q83 (@Tropic.checked q7 q31 _ 17 rfl rfl)
                                          have q86 := fun (q60 : Tropic.Cmp q7 q12 q9 q23) => have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.plus q7 q31 q61 _ (@Tropic.Mag.weak q7 q31 q61 q12 q23 _
                                            (Tropic.spot_intro q7 q31 13 q23 17 rfl rfl) q3 _ (Tropic.spot_intro q7 q31 3 q3 17 rfl rfl) q42 q45 (@Tropic.Mag.twoMark q7 q61)) _ (@Tropic.Mag.weak q7 q31 q61 q12 q9 _
                                            (Tropic.spot_intro q7 q31 1 q9 17 rfl rfl) q23 _ (Tropic.spot_intro q7 q31 13 q23 17 rfl rfl) q60 (@Tropic.Step.cmp_z q7 q8 q9 q10 q11) (@Tropic.Mag.twoMark q7 q61))) :);
                                            have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 1 q9 17 rfl rfl) q11 q16 _ q65 (@Tropic.checked q7 q31 _ 17 rfl rfl) :);
                                            have q77 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q69) q76 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q77 q84) :)
                                          have q87 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q31 13 q23 17 rfl rfl) q86
                                          have q88 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 13)) q87 2
                                          have q93 := fun (q58 : ¬Tropic.Cmp q7 q12 q9 q27) => have q89 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q31 7 q27 17 rfl rfl) q58 :);
                                            have q90 := (Tropic.Lin.plus _ _ _ _ _ q88 (Tropic.Pack.spot (Nat.pow 17 7)) q89 :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q59) _ q90 :);
                                            (Tropic.Lin.finish q7 q31 false q9 false (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q7 q31 1 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                               (Nat.pow 17 13)) 2) (Tropic.Pack.spot (Nat.pow 17 7)))) q91 0 (@Tropic.checked q7 q31 _ 17 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q11) :)
                                          have q94 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 1 q9 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 7 q27 17 rfl rfl) (Classical.byContradiction q93) (Tropic.Step.cmp_z _ _ _ _ q11)
                                            (Tropic.Mag.twoMark q7 q49)
                                          have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q31 _ (@Tropic.Lin.radd q7 q31 _ _ (@Tropic.spot_intro q7 q31 15 _ 17 rfl rfl) q9 _ (Tropic.spot_intro q7 q31 1 q9 17 rfl rfl) q4 _
                                            (Tropic.spot_intro q7 q31 4 q4 17 rfl rfl) (@Tropic.Op.subRow q7 q4 q9))) _ q59
                                          have q102 := fun (q100 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) q18 (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q100)
                                          have q105 := fun (q103 : ¬Tropic.Good q7 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q41) (Tropic.Step.sign_cover _ _ q103)
                                          have q106 := Tropic.Step.prod_sign q7 (Slot.t s) q3 q4 rfl false false (Classical.byContradiction q102) (Classical.byContradiction q105)
                                          have q112 := fun (q110 : ¬Tropic.Good q7 true false q23) => Tropic.Op.scalePos _ _ _ _ q39 (Tropic.Step.sign_cover _ _ q110)
                                          have q113 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q7 q31 13 q23 17 rfl rfl) (Classical.byContradiction q112)
                                          have q114 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 13)) q113 2
                                          have q118 := fun (q116 : Tropic.Good q7 true true q27) => @Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (@And.left _ _ (@Params.ledge_gaps q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q9 q10) q116)
                                          have q124 := fun (q121 : Tropic.Good q7 false false q27) => have q122 := (@Iff.mpr _ (Tropic.Good q7 true true q27) (Tropic.Op.leSub q7 q9 q10) (Tropic.Step.of_zero _ _ true q121) :);
                                            (@Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (Params.ledge_gaps q2)) q122 :)
                                          have q128 := @Iff.mp _ (Tropic.Good q7 true true q30) (Tropic.Op.leSub q7 (Slot.t s) q26) (@And.right _ _ (@And.right _ _ hs))
                                          have q129 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q7 q31 16 q30 17 rfl rfl) q128
                                          have q133 := fun (q126 : ¬Tropic.Promo q7 true (Slot.t s) q26) => have q127 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q31 6 q26 17 rfl rfl) q126 :);
                                            have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q127 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))) q129 :);
                                            have q131 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q31 _ _ _ (@Tropic.Lin.radd q7 q31 q30 _ (@Tropic.spot_intro q7 q31 16 q30 17 rfl rfl) q26 _
                                            (Tropic.spot_intro q7 q31 6 q26 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 2 (Slot.t s) 17 rfl rfl) (@Tropic.Op.subRow q7 _ q26))) _ q130 :);
                                            (Tropic.Lin.finish q7 q31 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q7 q31 2 (Slot.t s) 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))))) q131 0 (@Tropic.checked q7 q31 _ 17 rfl rfl) (@Iff.mp _ _ q18 (Slot.t_pos s)) :)
                                          have q134 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q133)
                                          have q135 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q31 2 (Slot.t s) 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 6 q26 17 rfl rfl) q134 q20 (Tropic.Mag.twoMark q7 q49)
                                          have q138 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q67) _ (@Tropic.Mag.plus q7 q31 q49 _ (@Tropic.Mag.marked q7 q31 q49 q28 _ q73 (@Tropic.Mag.rightMark q7 q49 _ q28 q50)) _
                                            (@Tropic.Mag.weak q7 q31 q49 q12 q28 _ (Tropic.spot_intro q7 q31 8 q28 17 rfl rfl) _ _ q73 (Tropic.Step.cost_lb q7 q28) (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Mag.twoMark q7 q49)))
                                          have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 8 q28 17 rfl rfl) q70 q16 _ q138 (@Tropic.checked q7 q31 _ 17 rfl rfl)
                                          have q140 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q67) _ (@Tropic.Mag.plus q7 q31 q49 _ (@Tropic.Mag.marked q7 q31 q49 q8 _ (@Tropic.spot_intro q7 q31 11 _ 17 rfl rfl)
                                            (@Tropic.Mag.leftMark q7 q49 q8 q26 (Tropic.Mag.leftMark _ _ _ _ q50))) _ (@Tropic.Mag.weak q7 q31 q49 q12 q8 _ (Tropic.spot_intro q7 q31 10 q8 17 rfl rfl) _ _
                                            (@Tropic.spot_intro q7 q31 11 _ 17 rfl rfl) (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q81) (Tropic.Mag.twoMark q7 q49)))
                                          have q141 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q31 10 q8 17 rfl rfl) q78 q16 _ q140 (@Tropic.checked q7 q31 _ 17 rfl rfl)
                                          have q144 := fun (q1 : ¬Params.Slim q2 q4) => have q108 := (fun (q99 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q4 q9)) => have q107 := (@And.intro (0 ≤ q4) _ q106 (@Iff.mpr _ _
                                            (@Tropic.Op.leSub q7 q4 q9) (@Tropic.Step.sign_cover q7 _ q99)) :); (q1 q107 :) :); have q109 := (Tropic.Lin.ofGood _ _ _ q27 _ _ _ (@Tropic.spot_intro q7 q31 15 _ 17 rfl rfl)
                                            (Classical.byContradiction q108) :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 15)) q109 _ q114 :); have q120 := (fun (q95 : ¬Tropic.Cmp q7 q12 q27 q4) =>
                                            have q97 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q31 4 q4 17 rfl rfl) q95 :); have q98 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q96)
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q97 :); (Tropic.Lin.finish q7 q31 true q27 true (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.spot_intro q7 q31 7 q27 17 rfl rfl) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 15)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                            (Nat.pow 17 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 17 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 15)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 13)) 2)))
                                            (Tropic.Lin.plus _ _ _ _ _ q98 _ q115) 0 (@Tropic.checked q7 q31 _ 17 rfl rfl) q118 :) :); have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 7 q27 17 rfl rfl) _ _
                                            (Tropic.spot_intro q7 q31 4 q4 17 rfl rfl) (Classical.byContradiction q120) q124 (Tropic.Mag.twoMark q7 q49) :); have q136 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q57 _ q94) _
                                            (Tropic.Mag.plus _ _ _ _ q125 _ q135) :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) q11 q16 _
                                            (Tropic.Mag.plus _ _ _ _ q56 _ q136) (@Tropic.checked q7 q31 _ 17 rfl rfl) :); have q142 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q137 q139) q141 :);
                                            have q143 := (Tropic.Mag.joinOut _ _ _ _ q142 (@Tropic.Mag.forceOut q7 q31 q49 q48 q10 _ (Tropic.spot_intro q7 q31 0 q10 17 rfl rfl) q26 _ (Tropic.spot_intro q7 q31 6 q26 17 rfl rfl) q53 q16 _
                                            (@Tropic.Mag.plus q7 q31 q49 _ (Tropic.Mag.ofUnit _ _ q49 _ q67) _ (Tropic.Mag.plus _ _ _ _ q52 _ q55)) (@Tropic.checked q7 q31 _ 17 rfl rfl)) :); (Tropic.Mag.finish _ _ q143 :)
                                          exact Classical.byContradiction q144)
    have hw := z.slim_width slim
    have i : z.B * (z.mass U * z.G.res s.mu) ≤ (J.roll z.B).dim := by
      rw [← u.dim_eye_arc hs hp rfl]
      apply le_trans (Sub.dim_mono (Hom.image_mono _ (u.arc hp slim s.a_pos s.b)))
      rw [u.dim_eye hs hp hw]
      exact Sub.dim_mono (Sub.roll_mono _ (u.ey₂_mono hs hp hw hx.width (by (set_option backward.isDefEq.respectTransparency false in
                                                                             let q2 := z.toParams
                                                                             let q3 := q2.toSettings
                                                                             let q4 := Scale.v q3.sharp
                                                                             let q5 := Slot.t s * HPrime.log p
                                                                             have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                             let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                             let q9 := Tropic.Step.two q8
                                                                             let q10 := Params.floorWide q2
                                                                             let q11 := Tropic.Step.one q8
                                                                             let q12 := Tropic.Op.sub q8 q10 q11
                                                                             let q13 := q5 - x
                                                                             let q14 := max q13 0
                                                                             let q15 := Tropic.Step.zero q8
                                                                             let q16 := Tropic.Op.sub q8 q14 q15
                                                                             let q17 := Tropic.Op.sub q8 q10 x
                                                                             have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                             let q19 := Tropic.Op.inv q8 2
                                                                             let q20 := Params.slotCap q2
                                                                             let q21 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                                             let q22 := Tropic.Op.sub q8 q21 (HPrime.log p)
                                                                             let q23 := Tropic.Op.sub q8 (Slot.t s) q20
                                                                             let q24 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 8 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q16) fun h => q15)
                                                                                                                (Tropic.fork q8 2 (fun h => q14) fun h => q13)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => x) fun h => q5) (Tropic.fork q8 6
                                                                                                                (fun h => Tropic.Op.sub q8 q14 q13) (Tropic.fork q8 7 (fun h => q17) fun h => q10)))) (Tropic.fork q8 13 (Tropic.fork q8 10
                                                                               (Tropic.fork q8 9 (fun h => q19) fun h => q11) (Tropic.fork q8 11 (fun h => q12) (Tropic.fork q8 12 (fun h => Slot.t s) fun h => HPrime.log p)))
                                                                               (Tropic.fork q8 15 (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8 q20) fun h => q20) (Tropic.fork q8 16 (fun h => q21) (Tropic.fork q8 17 (fun h => q22)
                                                                               fun h => q23)))) }
                                                                             have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q24 3 q13 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 x 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q8 q24 5 q5 23 rfl rfl) (Tropic.Op.subRow q8 q5 x)
                                                                             have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q24 6 _ 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 3 q13 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q8 q24 2 q14 23 rfl rfl) (Tropic.Op.subRow q8 q14 q13)
                                                                             have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
                                                                             have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q24 7 q17 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 x 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q8 q24 8 q10 23 rfl rfl) (Tropic.Op.subRow q8 q10 x)
                                                                             have q29 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                                                                             have q30 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q24 9 q19 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) _ _ q29
                                                                             have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q30) _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q12 _
                                                                               (@Tropic.spot_intro q8 q24 11 q12 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q24 8 q10 23 rfl rfl)
                                                                               (@Tropic.Op.subRow q8 q10 q11)))
                                                                             have q32 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q31)
                                                                             have q34 := @Iff.mp _ (¬Tropic.Cmp q8 q20 q10 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                             let q35 := q3.bar
                                                                             have q36 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (Params.bigger q2)) q35 q11) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))
                                                                             have q37 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q35 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                             have q38 := Tropic.spot_intro q8 q24 12 (Slot.t s) 23 rfl rfl
                                                                             have q39 := Tropic.spot_intro q8 q24 13 (HPrime.log p) 23 rfl rfl
                                                                             have q42 := fun (q40 : Tropic.Good q8 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q15 (Slot.t s))
                                                                               (Slot.t_pos s) (Tropic.Step.of_zero q8 (Slot.t s) true q40)
                                                                             have q44 := Tropic.Op.scaleMul _ _ _ q21 _ _ (Tropic.Op.divRow q8 q11 2) (Tropic.Op.oneRow q8)
                                                                             have q45 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q24 16 q21 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 9 q19 23 rfl rfl) _ _ q44
                                                                             have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q24 17 q22 23 rfl rfl) _ _ q39 _ _ (Tropic.spot_intro q8 q24 16 q21 23 rfl rfl) (Tropic.Op.subRow q8 q21
                                                                               (HPrime.log p))
                                                                             have q47 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q46)
                                                                             have q48 := @Iff.mp _ (Tropic.Good q8 true true q22) (Tropic.Op.leSub q8 q21 (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                                             have q49 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q8 q24 17 q22 23 rfl rfl) q48
                                                                             have q52 := fun (q43 : ¬Tropic.Promo q8 true q19 (HPrime.log p)) => have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))
                                                                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q43) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) q49 :);
                                                                               (Tropic.Lin.finish q8 q24 true q19 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q8 q24 9 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1)))
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 23 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))))
                                                                                  (Tropic.Lin.plus _ _ _ _ _ q47 _ q50) 0 (@Tropic.checked q8 q24 _ 23 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q29) :)
                                                                             have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
                                                                             have q56 := fun (q54 : Tropic.Good q8 false false q19) => Tropic.Op.scalePos _ _ _ _ q29 (Tropic.Step.of_zero _ _ true q54)
                                                                             have q57 := Tropic.Step.prod_nz q8 (Slot.t s) (HPrime.log p) q5 rfl q42 (Tropic.Step.cmp_link _ q9 _ _ q53 q56)
                                                                             have q58 := Tropic.Mag.ofMul _ _ _ _ q38 _ _ q39 _ _ (Tropic.spot_intro q8 q24 5 q5 23 rfl rfl) rfl q57
                                                                             let q59 := Scale.v q3.u
                                                                             let q60 := Tropic.Mag.join q8 q20 q59
                                                                             have q61 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q60)
                                                                             have q62 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q24 14 _ 23 rfl rfl) q61
                                                                             have q63 := @Iff.mp _ (¬Tropic.Cmp q8 q59 q20 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                             have q64 := Tropic.spot_intro q8 q24 14 (Tropic.Step.cost q8 q20) 23 rfl rfl
                                                                             have q65 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q8 q24 15 q20 23 rfl rfl) _ _ q64 (Tropic.Step.cost_lb q8 q20) (Tropic.Step.cmp_z _ _ _ _ q63)
                                                                               (Tropic.Mag.twoMark q8 q60)
                                                                             have q66 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q60 _ q58) _ (Tropic.Mag.plus _ _ _ _ q62 _ q65)
                                                                             have q67 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q60)
                                                                             have q68 := Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp)
                                                                               (Tropic.Step.cmp_link _ q9 _ _ q53 q56) q67
                                                                             have q71 := @Iff.mp _ (Tropic.Good q8 true true q23) (Tropic.Op.leSub q8 (Slot.t s) q20) (@And.right _ _ (@And.right _ _ hs))
                                                                             have q72 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q8 q24 18 q23 23 rfl rfl) q71
                                                                             have q76 := fun (q69 : ¬Tropic.Promo q8 true (Slot.t s) q20) => have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 15 q20 23 rfl rfl) q69 :);
                                                                               have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q72 :);
                                                                               have q74 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q24 _ _ _ (@Tropic.Lin.radd q8 q24 q23 _ (@Tropic.spot_intro q8 q24 18 q23 23 rfl rfl) q20 _
                                                                               (Tropic.spot_intro q8 q24 15 q20 23 rfl rfl) _ _ q38 (@Tropic.Op.subRow q8 _ q20))) _ q73 :);
                                                                               (Tropic.Lin.finish q8 q24 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 12)) q38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                  (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                  (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))) q74 0 (@Tropic.checked q8 q24 _ 23 rfl rfl) (@Iff.mp _ _
                                                                               (Tropic.Op.ltNot q8 q15 (Slot.t s)) (Slot.t_pos s)) :)
                                                                             have q77 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76)
                                                                             have q78 := Tropic.Mag.weak _ _ _ q9 _ _ q38 _ _ (Tropic.spot_intro q8 q24 15 q20 23 rfl rfl) q77 q42 (Tropic.Mag.twoMark q8 q60)
                                                                             have q81 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q8 q24 9 q19 23 rfl rfl) _ _ q39 q53 q56 (Tropic.Mag.twoMark q8 q60)
                                                                             have q82 := @Iff.mp _ (¬Tropic.Cmp q8 q59 q10 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                             have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 15 q20 23 rfl rfl) q63 q37 _
                                                                               (@Tropic.Mag.plus q8 q24 q60 _ (@Tropic.Mag.ofUnit q8 q24 q60 _ (@Tropic.Mag.ofOne q8 q24 _ (Tropic.spot_intro q8 q24 10 q11 23 rfl rfl))) _
                                                                               (Tropic.Mag.plus _ _ _ _ q62 _ q65)) (@Tropic.checked q8 q24 _ 23 rfl rfl)
                                                                             have q88 := fun (q80 : Tropic.Cmp q8 q9 q10 q19) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 8 q10 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q8 q24 9 q19 23 rfl rfl) q80 (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q8 q60) :); have q84 := (Tropic.Mag.plus _ _ _ _ q68 _
                                                                               (Tropic.Mag.plus _ _ _ _ q81 _ q83) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q8 q24 8 q10 23 rfl rfl) q34 q37 _ q84 (@Tropic.checked q8 q24 _ 23 rfl rfl) :);
                                                                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q85 q86) :)
                                                                             have q89 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q24 9 q19 23 rfl rfl) q88
                                                                             have q90 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q89 2
                                                                             have q95 := fun (q79 : ¬Tropic.Cmp q8 q9 q10 q12) => have q91 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q24 11 q12 23 rfl rfl) q79 :);
                                                                               have q92 := (Tropic.Lin.plus _ _ _ _ _ q90 (Tropic.Pack.spot (Nat.pow 23 11)) q91 :); have q93 := (Tropic.Lin.plus _ _ _ _ _
                                                                               (@Tropic.Lin.ofZero q8 q24 _ q10 _ q31) _ q92 :);
                                                                               (Tropic.Lin.finish q8 q24 false q10 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q8 q24 8 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                  (Nat.pow 23 10)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10)))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2) (Tropic.Pack.spot
                                                                                  (Nat.pow 23 11)))) q93 0 (@Tropic.checked q8 q24 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q82) :)
                                                                             have q96 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 8 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 11 q12 23 rfl rfl)
                                                                               (Classical.byContradiction q95) (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q8 q60)
                                                                             have q100 := fun (q97 : Tropic.Good q8 false false q12) => have q98 := (@Iff.mpr _ (Tropic.Good q8 true true q12) (Tropic.Op.leSub q8 q10 q11)
                                                                               (Tropic.Step.of_zero _ _ true q97) :); (@Iff.mp (1 < q10) _ (Tropic.Op.ltNot q8 q11 q10) (And.left (Params.gaps_floorWide q2)) q98 :)
                                                                             have q105 := fun (q33 : Tropic.Cmp q8 q9 q12 q5) => have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 11 q12 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q8 q24 5 q5 23 rfl rfl) q33 q100 (Tropic.Mag.twoMark q8 q60) :); have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q68 _ q78) _
                                                                               (Tropic.Mag.plus _ _ _ _ q96 _ q101) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q8 q24 8 q10 23 rfl rfl) q34 q37 _ (Tropic.Mag.plus _ _ _ _ q66 _ q102) (@Tropic.checked q8 q24 _ 23 rfl rfl) :);
                                                                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q103 q86) :)
                                                                             have q106 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 5 q5 23 rfl rfl) q105
                                                                             have q109 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q16 _ (@Tropic.spot_intro q8 q24 0 q16 23 rfl rfl) q15 _
                                                                               (@Tropic.spot_intro q8 q24 1 q15 23 rfl rfl) q14 _ (Tropic.spot_intro q8 q24 2 q14 23 rfl rfl) (@Tropic.Op.subRow q8 q14 q15)))
                                                                             have q110 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                                                             have q111 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q24 1 q15 23 rfl rfl) q110
                                                                             have q112 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q8 q24 0 q16 23 rfl rfl) (Tropic.Op.maxY q8 q13 q15)
                                                                             have q113 := Tropic.Lin.plus q8 q24 true q14 (Tropic.Pack.spot (Nat.pow 23 1)) q111 (Tropic.Pack.spot (Nat.pow 23 0)) q112
                                                                             have q115 := fun (q108 : ¬Tropic.Good q8 true false q14) => Tropic.Lin.finish q8 q24 true q14 false (Tropic.Pack.spot (Nat.pow 23 2))
                                                                               (Tropic.spot_intro q8 q24 2 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                                               (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot
                                                                               (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q109 _ q113) 0 (@Tropic.checked q8 q24 _ 23 rfl rfl) q108
                                                                             have q117 := fun (q107 : Tropic.Promo q8 false q12 q14) => Tropic.Step.promo_sign _ _ _ _ q107 (Classical.byContradiction q115)
                                                                             have q118 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 2 q14 23 rfl rfl) q117
                                                                             have q119 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q106 (Tropic.Pack.spot (Nat.pow 23 2)) q118
                                                                             have q120 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q32) _ q119
                                                                             have q121 := @Iff.mp _ (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q10 x) (@And.right _ _ hx)
                                                                             have q122 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q24 7 q17 23 rfl rfl) q121
                                                                             have q125 := fun (q123 : ¬Tropic.Good q8 true false q19) => Tropic.Op.scalePos _ _ _ _ q29 (Tropic.Step.sign_cover _ _ q123)
                                                                             have q126 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q24 9 q19 23 rfl rfl) (Classical.byContradiction q125)
                                                                             have q127 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q126 2
                                                                             have q128 := Tropic.Lin.plus q8 q24 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q122 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2) q127
                                                                             have q133 := fun (q131 : Tropic.Good q8 true true q12) => @Iff.mp (1 < q10) _ (Tropic.Op.ltNot q8 q11 q10) (And.left (Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                                               (Tropic.Op.leSub q8 q10 q11) q131)
                                                                             have q135 := fun (q6 : ¬Tropic.Cmp q8 q9 q12 (Tropic.Op.sub q8 q14 q13)) => have q129 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                               (@Tropic.spot_intro q8 q24 6 _ 23 rfl rfl) q6 :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q129 _ q128 :);
                                                                               (Tropic.Lin.finish q8 q24 true q12 true (Tropic.Pack.spot (Nat.pow 23 11)) (@Tropic.spot_intro q8 _ 11 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4)))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot
                                                                                  (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                  (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 10)) 1)))) (Tropic.Pack.swap
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 23 8)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.times
                                                                                  (Tropic.Pack.spot (Nat.pow 23 9)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q120 _ q130) 0 (@Tropic.checked q8 q24 _ 23 rfl rfl) q133 :)
                                                                             have q136 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q135) q100
                                                                             have q137 := Tropic.Step.of_zero _ q16 true (Tropic.Op.maxComp q8 q13 q15 q136)
                                                                             have q138 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q24 0 q16 23 rfl rfl) q137
                                                                             have q139 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                                                             have q140 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q24 1 q15 23 rfl rfl) q139
                                                                             have q141 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q140 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q138
                                                                             have q142 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q24 0 q16 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q15 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q8 q24 2 q14 23 rfl rfl) (Tropic.Op.subRow q8 q14 q15)
                                                                             have q143 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q142) _ q141
                                                                             have q151 := fun (q1 : ¬AlmostLE q4 q5 x) => have q146 := (fun (q145 : ¬Tropic.Cmp q8 q4 q11 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q145) :); have q149 := (fun
                                                                               (q144 : Tropic.Good q8 true true q14) => have q147 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q115) q144 :); (Tropic.Step.cmp_link _ _ _ _
                                                                               (Classical.byContradiction q146) q37 q147 :) :);
                                                                               (Tropic.Lin.finish q8 q24 true q14 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) q143 0
                                                                                  (@Tropic.checked q8 q24 _ 23 rfl rfl) q149 :)
                                                                             exact Classical.byContradiction q151))))
    have k : J.roll (2*z.B) = ⊥ :=
      bot_unique ((Sub.roll_le_rollIm ..).trans (z.free_Y₂_mass hs hp).kill.le)
    have pos : 0 < 2*z.B := by linarith
    have c := Sub.roll_chord k (mul_div_cancel₀ J.dim pos.ne').symm b.le (by linarith)
    rw [show 2*z.B-z.B=z.B by ring, ← mul_div_assoc, le_div_iff₀ pos] at c
    apply le_of_mul_le_mul_left _ b
    linarith [mul_le_mul_of_nonneg_right i pos.le]
  have incl : z.onDouble p (z.restrict U x ⊓ (z.ev s x).ker) ≤
      z.bind₂ U p x ⊓ (z.ey₂ s p x).ker := by
    apply le_inf (z.onDouble_mono p inf_le_left)
    rw [← Sub.zone_le, z.zone_onDouble, (z.ey₂_wide hs hp hx).2]
    exact z.Q.red_mono _ (Sub.zone_le.mpr inf_le_right)
  have d := (z.ev s x).dim_inf_ker_add_image (z.restrict U x)
  rw [u.ev_eq hs hx.width (by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := z.toParams
                               let q3 := q2.toSettings
                               let q4 := Scale.v q3.sharp
                               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                               let q8 := Tropic.Step.two q7
                               let q9 := Params.floorWide q2
                               let q10 := Tropic.Step.one q7
                               let q11 := Tropic.Op.sub q7 q9 q10
                               let q12 := Slot.mu s - x
                               let q13 := max q12 0
                               let q14 := Slot.t s * Slot.ell s
                               let q15 := Tropic.Step.zero q7
                               let q16 := Tropic.Op.sub q7 q13 q15
                               let q17 := Tropic.Op.sub q7 q9 x
                               let q18 := HB.ell (Slot.I s)
                               let q19 := Tropic.Op.sub q7 q10 q18
                               let q20 := Params.slotCap q2
                               let q21 := Tropic.Op.sub q7 (Slot.t s) q20
                               have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q23 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                               let q24 := Tropic.Op.sub q7 q23 (HPrime.log p)
                               let q25 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q16) fun h => q15) (Tropic.fork q7 2 (fun h => q13) (Tropic.fork q7 3
                                                                  (fun h => q12) fun h => x))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q14) fun h => Tropic.Op.sub q7 q13 q12) (Tropic.fork q7 7 (fun h => q17) (Tropic.fork q7 8
                                                                  (fun h => q9) fun h => q19)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q18) fun h => q10) (Tropic.fork q7 12 (fun h => q11) (Tropic.fork q7 13
                                 (fun h => q21) fun h => q20))) (Tropic.fork q7 17 (Tropic.fork q7 15 (fun h => Slot.t s) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q20) fun h => HPrime.log p)) (Tropic.fork q7 18 (fun h =>
                                 Tropic.Op.inv q7 2) (Tropic.fork q7 19 (fun h => q23) fun h => q24)))) }
                               have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q25 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 4 x 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 5 q14 23 rfl rfl) (Tropic.Op.subRow q7 q14 x)
                               have q27 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q25 6 _ 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 2 q13 23 rfl rfl) (Tropic.Op.subRow q7 q13 q12)
                               have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ q27
                               have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q25 7 q17 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 4 x 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) (Tropic.Op.subRow q7 q9 x)
                               have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q25 _ (@Tropic.Lin.radd q7 q25 q19 _ (@Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) q18 _ (@Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) q10 _
                                 (@Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q18))) _ (@Tropic.Lin.rzNeg q7 q25 _ (@Tropic.Lin.radd q7 q25 q11 _ (@Tropic.spot_intro q7 q25 12 q11 23 rfl rfl) q10 _
                                 (@Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) q9 _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) (@Tropic.Op.subRow q7 q9 q10)))
                               have q31 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30)
                               have q34 := fun (q32 : ¬Tropic.Good q7 true false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q15 q18) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q32)
                               have q35 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) (Classical.byContradiction q34)
                               have q37 := @Iff.mp _ (¬Tropic.Cmp q7 q20 q9 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                               let q38 := Scale.v q3.u
                               let q39 := q3.bar
                               have q40 := @Iff.mp _ (¬Tropic.Cmp q7 q38 q39 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                               have q41 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q39 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q40)
                               have q42 := Tropic.spot_intro q7 q25 15 (Slot.t s) 23 rfl rfl
                               have q45 := fun (q43 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q15 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q7
                                 (Slot.t s) true q43)
                               have q48 := fun (q46 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q15 q18) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q7 q18 true q46)
                               have q49 := Tropic.Step.prod_nz q7 (Slot.t s) q18 q14 rfl q45 q48
                               have q50 := Tropic.Mag.ofMul _ _ _ _ q42 _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 5 q14 23 rfl rfl) rfl q49
                               let q51 := Tropic.Mag.join q7 q20 q38
                               have q52 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q51)
                               have q53 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q25 16 _ 23 rfl rfl) q52
                               have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q51 _ q50) _ q53
                               have q55 := @Iff.mp _ (¬Tropic.Cmp q7 q38 q20 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                               have q56 := Tropic.spot_intro q7 q25 16 (Tropic.Step.cost q7 q20) 23 rfl rfl
                               have q57 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q25 14 q20 23 rfl rfl) _ _ q56 (Tropic.Step.cost_lb q7 q20) (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.twoMark q7 q51)
                               have q58 := Tropic.spot_intro q7 q25 17 (HPrime.log p) 23 rfl rfl
                               have q60 := Tropic.spot_intro q7 q25 18 (Tropic.Op.inv q7 2) 23 rfl rfl
                               have q61 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                               have q62 := Tropic.Lin.rscale _ _ _ _ q60 _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) _ _ q61
                               have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q25 _ (@Tropic.Lin.radd q7 q25 q19 _ (@Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) q18 _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) q10 _
                                 (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q18))) _ q62
                               have q64 := Tropic.Op.scaleMul _ _ _ q23 _ _ (Tropic.Op.divRow q7 q10 2) (Tropic.Op.oneRow q7)
                               have q65 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q25 19 q23 23 rfl rfl) _ _ q60 _ _ q64
                               have q66 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q65 2) _ (@Tropic.Lin.rzTimes q7 q25 _ (@Tropic.Lin.radd q7 q25 q24 _ (@Tropic.spot_intro q7 q25 20 q24 23 rfl rfl) _ _ q58 q23 _
                                 (Tropic.spot_intro q7 q25 19 q23 23 rfl rfl) (@Tropic.Op.subRow q7 q23 _)) 2)
                               have q67 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q63 _ q66)
                               have q70 := fun (q68 : ¬Tropic.Good q7 true false q19) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q18) (@Tropic.Step.sign_cover q7 q19 q68))
                               have q71 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) (Classical.byContradiction q70)
                               have q72 := Tropic.Lin.plus _ _ _ _ _ q67 (Tropic.Pack.spot (Nat.pow 23 9)) q71
                               have q74 := @Iff.mp _ (Tropic.Good q7 true true q24) (Tropic.Op.leSub q7 q23 (HPrime.log p)) (And.left (HPrime.log_bounds p))
                               have q75 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q25 20 q24 23 rfl rfl) q74
                               have q76 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))) q75 2
                               have q79 := fun (q59 : ¬Tropic.Promo q7 true q18 (HPrime.log p)) => have q73 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q58 q59) 2 :);
                                 have q77 := (Tropic.Lin.plus _ _ _ _ _ q72 _ (Tropic.Lin.plus _ _ _ _ _ q73 _ q76) :);
                                 (Tropic.Lin.finish q7 q25 true q18 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus
                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19)))) 2))) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.times
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))) 2))) q77 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) (@Iff.mp _ _
                                 (Tropic.Op.ltNot q7 q15 q18) (HB.ell_pos (Slot.I s))) :)
                               have q80 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79)
                               have q81 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q51)
                               have q82 := Tropic.Mag.weak _ _ _ _ _ _ q58 _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q8 _ _ q80 q48) q81
                               have q83 := Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q57 _ q82)
                               have q84 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) _ _ q58 q80 q48 (Tropic.Mag.twoMark q7 q51)
                               have q87 := @Iff.mp _ (¬Tropic.Cmp q7 q38 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                               have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 14 q20 23 rfl rfl) q55 q41 _ (@Tropic.Mag.plus q7 q25 q51 _
                                 (@Tropic.Mag.ofUnit q7 q25 q51 _ (@Tropic.Mag.ofOne q7 q25 _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl))) _ (@Tropic.Mag.plus q7 q25 q51 _ q53 _ q57)) (@Tropic.checked q7 q25 _ 23 rfl rfl)
                               have q93 := fun (q86 : Tropic.Cmp q7 q8 q9 q18) => have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) q86
                                 (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q7 q51) :); have q89 := (Tropic.Mag.plus _ _ _ _ q82 _ (Tropic.Mag.plus _ _ _ _ q84 _ q88) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) q37 q41 _ q89 (@Tropic.checked q7 q25 _ 23 rfl rfl) :);
                                 (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q90 q91) :)
                               have q94 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) q93
                               have q95 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q25 _ q9 _ q30) (Tropic.Pack.spot (Nat.pow 23 10)) q94
                               have q98 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q7 q25 _ (@Tropic.Lin.radd q7 q25 q19 _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) q18 _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) q10 _
                                 (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q18)))
                               have q100 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) (Classical.byContradiction q34)
                               have q104 := fun (q102 : Tropic.Good q7 true true q19) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q18) q102)
                               have q106 := fun (q97 : ¬Tropic.Cmp q7 q8 q19 q10) => have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) q97 :); have q101 := (Tropic.Lin.plus _ _ _ _
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q99 (Tropic.Pack.spot (Nat.pow 23 10)) q100 :);
                                 (Tropic.Lin.finish q7 q25 true q19 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.spot
                                    (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q98 _ q101) 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) q104 :)
                               have q110 := fun (q107 : Tropic.Good q7 false false q19) => have q108 := (@Iff.mpr _ (Tropic.Good q7 true true q19) (Tropic.Op.leSub q7 q10 q18) (Tropic.Step.of_zero _ _ true q107) :);
                                 (@Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q10) (Slot.ell_lt s) q108 :)
                               have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) (Classical.byContradiction q106) q110 (Tropic.Mag.twoMark q7 q20)
                               have q114 := fun (q96 : Tropic.Cmp q7 q8 q9 q19) => have q112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) q96
                                 (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q7 q20) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) _ _
                                 (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) q37 q41 _ (Tropic.Mag.plus _ _ _ _ q111 _ q112) (@Tropic.checked q7 q25 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q113 :)
                               have q115 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) q114
                               have q119 := fun (q85 : ¬Tropic.Cmp q7 q8 q9 q11) => have q116 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q25 12 q11 23 rfl rfl) q85 :); have q117 := (Tropic.Lin.plus _ _ _ _
                                 (Tropic.Pack.spot (Nat.pow 23 9)) q115 (Tropic.Pack.spot (Nat.pow 23 12)) q116 :);
                                 (Tropic.Lin.finish q7 q25 false q9 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Lin.plus _ _ _ _ _ q95 _ q117) 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q87) :)
                               have q120 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 12 q11 23 rfl rfl) (Classical.byContradiction q119) (Tropic.Step.cmp_z _ _ _ _ q87)
                                 (Tropic.Mag.twoMark q7 q51)
                               have q124 := fun (q121 : Tropic.Good q7 false false q11) => have q122 := (@Iff.mpr _ (Tropic.Good q7 true true q11) (Tropic.Op.leSub q7 q9 q10) (Tropic.Step.of_zero _ _ true q121) :);
                                 (@Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (Params.gaps_floorWide q2)) q122 :)
                               have q128 := @Iff.mp _ (Tropic.Good q7 true true q21) (Tropic.Op.leSub q7 (Slot.t s) q20) (@And.right _ _ (@And.right _ _ hs))
                               have q129 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q7 q25 13 q21 23 rfl rfl) q128
                               have q133 := fun (q126 : ¬Tropic.Promo q7 true (Slot.t s) q20) => have q127 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q25 14 q20 23 rfl rfl) q126 :); have q130 := (Tropic.Lin.plus _ _ _ _
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q127 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q129 :); have q131 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q25 _ _ _
                                 (@Tropic.Lin.radd q7 q25 q21 _ (@Tropic.spot_intro q7 q25 13 q21 23 rfl rfl) q20 _ (Tropic.spot_intro q7 q25 14 q20 23 rfl rfl) _ _ q42 (@Tropic.Op.subRow q7 _ q20))) _ q130 :);
                                 (Tropic.Lin.finish q7 q25 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 15)) q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot
                                    (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 23 13))))) q131 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q15 (Slot.t s)) (Slot.t_pos s)) :)
                               have q134 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q133)
                               have q135 := Tropic.Mag.weak _ _ _ q8 _ _ q42 _ _ (Tropic.spot_intro q7 q25 14 q20 23 rfl rfl) q134 q45 (Tropic.Mag.twoMark q7 q51)
                               have q139 := fun (q36 : Tropic.Cmp q7 q8 q11 q14) => have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q25 12 q11 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 5 q14 23 rfl rfl) q36 q124
                                 (Tropic.Mag.twoMark q7 q51) :); have q136 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q84 _ q120) _ (Tropic.Mag.plus _ _ _ _ q125 _ q135) :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) q37 q41 _ (Tropic.Mag.plus _ _ _ _ q83 _ q136) (@Tropic.checked q7 q25 _ 23 rfl rfl) :);
                                 (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q137 q91) :)
                               have q140 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q25 5 q14 23 rfl rfl) q139
                               have q141 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q140
                               have q142 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q31) _ q141
                               have q145 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q7 q25 _ (@Tropic.Lin.radd q7 q25 q16 _ (@Tropic.spot_intro q7 q25 0 q16 23 rfl rfl) q15 _ (@Tropic.spot_intro q7 q25 1 q15 23 rfl rfl) q13 _
                                 (Tropic.spot_intro q7 q25 2 q13 23 rfl rfl) (@Tropic.Op.subRow q7 q13 q15)))
                               have q146 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                               have q147 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q25 1 q15 23 rfl rfl) q146
                               have q148 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q7 q25 0 q16 23 rfl rfl) (Tropic.Op.maxY q7 q12 q15)
                               have q149 := Tropic.Lin.plus q7 q25 true q13 (Tropic.Pack.spot (Nat.pow 23 1)) q147 (Tropic.Pack.spot (Nat.pow 23 0)) q148
                               have q151 := fun (q144 : ¬Tropic.Good q7 true false q13) => Tropic.Lin.finish q7 q25 true q13 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q25 2 q13 23 rfl rfl) (Tropic.Pack.plus
                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q145 _ q149) 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) q144
                               have q153 := fun (q143 : Tropic.Promo q7 false q11 q13) => Tropic.Step.promo_sign _ _ _ _ q143 (Classical.byContradiction q151)
                               have q154 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q25 2 q13 23 rfl rfl) q153
                               have q157 := @Iff.mp _ (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 q9 x) (@And.right _ _ hx)
                               have q158 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q25 7 q17 23 rfl rfl) q157
                               have q159 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) (Classical.byContradiction q70)
                               have q160 := Tropic.Lin.plus q7 q25 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q158 (Tropic.Pack.spot (Nat.pow 23 9)) q159
                               have q164 := fun (q162 : Tropic.Good q7 true true q11) => @Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (Params.gaps_floorWide q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q7 q9 q10) q162)
                               have q166 := fun (q5 : ¬Tropic.Cmp q7 q8 q11 (Tropic.Op.sub q7 q13 q12)) => have q155 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q7 q25 6 _ 23 rfl rfl) q5 :);
                                 have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q155 :); have q161 := (Tropic.Lin.plus _ _ _ _ _ q142 _
                                 (Tropic.Lin.plus _ _ _ _ _ q156 _ q160) :); (Tropic.Lin.finish q7 q25 true q11 true (Tropic.Pack.spot (Nat.pow 23 12)) (@Tropic.spot_intro q7 _ 12 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4)))
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot
                                                                                (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))
                                                                                (Tropic.Pack.spot (Nat.pow 23 9))))) q161 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) q164 :)
                               have q167 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q166) q124
                               have q168 := Tropic.Step.of_zero _ q16 true (Tropic.Op.maxComp q7 q12 q15 q167)
                               have q169 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q25 0 q16 23 rfl rfl) q168
                               have q170 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                               have q171 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q25 1 q15 23 rfl rfl) q170
                               have q172 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q171 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q169
                               have q173 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q25 0 q16 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 2 q13 23 rfl rfl) (Tropic.Op.subRow q7 q13 q15)
                               have q174 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q173) _ q172
                               have q182 := fun (q1 : ¬AlmostLE q4 (Slot.mu s) x) => have q177 := (fun (q176 : ¬Tropic.Cmp q7 q4 q10 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q176) :); have q180 := (fun (q175 : Tropic.Good q7 true true q13) =>
                                 have q178 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q151) q175 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q177) q41 q178 :) :);
                                 (Tropic.Lin.finish q7 q25 true q13 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                    (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 23 0))))) q174 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) q180 :)
                               exact Classical.byContradiction q182)), u.dim_restrict hx.width,u.dim_restrict hs.mu] at d
  have eq := (Sub.eq_of_le_of_dim_ge incl (by
    rw [(z.free_onDouble hp _).dim]
    have w := (z.ey₂ s p x).dim_inf_ker_add_image (z.bind₂ U p x)
    rw [(u.free_bind₂ hp hx.width).dim, ← d, mul_add] at w
    unfold J at lower
    linarith only [w,lower])).symm
  refine ⟨eq,?_⟩
  have k := z.free_onDouble hp (z.restrict U x ⊓ (z.ev s x).ker)
  rw [← eq] at k
  have j := (u.free_bind₂ hp hx.width).image _ k
  rwa [← d, add_sub_cancel_left] at j

theorem free_knot₂ :
    (z.knot₂ U s p).Free (2*z.B) (z.mass U * z.G.res s.mu) :=
  (u.kernel_eye hs hp z.wide_floor).2

theorem free_knot (m) :
    (z.knot U s p m).Free z.B (z.mass U * z.G.res s.mu) :=
  (z.wrap_pour hs hp z.zero_seat m).free_drip (z.free_Y₂_mass hs hp) (u.free_knot₂ hs hp)

/-- Independence of wide width. -/
theorem ey₂_eq {x} (hx : z.Wide x) :
    (z.ey₂ s p x).image (z.bind₂ U p x) = z.knot₂ U s p := by
  symm
  apply Sub.eq_of_le_of_dim_ge (u.ey₂_mono hs hp z.wide_floor.width hx.width (by (set_option backward.isDefEq.respectTransparency false in
                                                                                  let q2 := z.toParams
                                                                                  let q3 := q2.toSettings
                                                                                  let q4 := Scale.v q3.sharp
                                                                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                  let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                  let q8 := Tropic.Step.two q7
                                                                                  let q9 := Params.floorWide q2 - x
                                                                                  let q10 := max q9 0
                                                                                  let q11 := Tropic.Op.sub q7 q10 q9
                                                                                  let q12 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q11) fun h => q9) (Tropic.fork q7 2 (fun h => q10)
                                                                                    (Tropic.fork q7 3 (fun h => Tropic.Op.sub q7 q10 (Tropic.Step.zero q7)) fun h => Tropic.Step.zero q7)) }
                                                                                  have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 0 q11 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q9 11 rfl rfl) _ _
                                                                                    (Tropic.spot_intro q7 q12 2 q10 11 rfl rfl) (Tropic.Op.subRow q7 q10 q9)
                                                                                  have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) _ _
                                                                                    (@Tropic.spot_intro q7 q12 4 _ 11 rfl rfl) q10 _ (Tropic.spot_intro q7 q12 2 q10 11 rfl rfl) (@Tropic.Op.subRow q7 q10 _))
                                                                                  have q15 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                                                                                  have q16 := Tropic.spot_intro q7 q12 4 (Tropic.Step.zero q7) 11 rfl rfl
                                                                                  have q17 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                                                                                  have q18 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q16 (Tropic.Step.of_zero _ _ false q17)
                                                                                  have q19 := Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.spot (Nat.pow 11 4)) q18
                                                                                  have q21 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) (Tropic.Op.maxY q7 q9 (Tropic.Step.zero q7))
                                                                                  let q28 := Tropic.Step.one q7
                                                                                  let q30 := q3.bar
                                                                                  have q31 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q30 q28) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                  have q32 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q30 q28 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q31)
                                                                                  have q55 := fun (q1 : ¬AlmostLE q4 (Params.floorWide q2) x) => have q29 := (fun (q27 : ¬Tropic.Cmp q7 q4 q28 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :);
                                                                                    have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q32 :); have q40 := (fun (q34 : ¬Tropic.Good q7 false false q11) =>
                                                                                    have q35 := (Tropic.Op.maxComp q7 q9 (Tropic.Step.zero q7) q34 :); have q36 := (Tropic.Lin.ofGood _ _ false q10 true _ _
                                                                                    (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                                    (Tropic.Lin.ofGood _ _ false q10 true _ _ q16 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _
                                                                                    (@Tropic.Lin.ofZero q7 q12 _ q10 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) _ _ q16 q10 _
                                                                                    (Tropic.spot_intro q7 q12 2 q10 11 rfl rfl) (@Tropic.Op.subRow q7 q10 _))) _ q37 :); (Tropic.Lin.finish q7 q12 false q10 true (Tropic.Pack.spot
                                                                                    (Nat.pow 11 2)) (Tropic.spot_intro q7 q12 2 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                                                    (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q38 0 (@Tropic.checked q7 q12 _ 11 rfl rfl) q33 :) :); have q42 := (fun
                                                                                    (q26 : Tropic.Cmp q7 q8 q10 q11) => Tropic.Step.cmp_link _ _ _ _ q26 q33 (Classical.byContradiction q40) :);
                                                                                    have q43 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q12 0 q11 11 rfl rfl) q42 :); have q47 := (fun
                                                                                    (q24 : ¬Tropic.Cmp q7 q8 q10 q9) => have q25 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q12 1 q9 11 rfl rfl) q24 :);
                                                                                    have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q43 :);
                                                                                    have q45 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q12 _ q10 _ q13) _ q44 :); (Tropic.Lin.finish _ _ _ _ true _
                                                                                    (Tropic.spot_intro q7 q12 2 q10 11 rfl rfl) _ q45 0 (@Tropic.checked q7 q12 _ 11 rfl rfl) q33 :) :); have q50 := (fun
                                                                                    (q23 : Tropic.Good q7 true false q9) => have q48 := (Tropic.Step.sign_zero _ _ q23 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ x) (@And.right _ _ hx)) :);
                                                                                    (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q33 q48 :) :); have q52 := (fun (q5 : ¬Tropic.Cmp q7 q8 q9 q11) =>
                                                                                    have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q12 0 q11 11 rfl rfl) q5 :); have q22 := (Tropic.Lin.plus _ _ _ _
                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q20 (Tropic.Pack.spot (Nat.pow 11 3)) q21 :); (Tropic.Lin.finish q7 q12 true q9 false (Tropic.Pack.spot
                                                                                    (Nat.pow 11 1)) (@Tropic.spot_intro q7 _ 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot
                                                                                    (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 0 (@Tropic.checked q7 q12 _ 11 rfl rfl) q50 :) :); have q53 := (Tropic.Step.cmp_link _ _ _ _
                                                                                    (Classical.byContradiction q47) q33 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q53 (Classical.byContradiction q40) :)
                                                                                  exact Classical.byContradiction q55)))
  rw [(u.kernel_eye hs hp hx).2.dim,(u.kernel_eye hs hp z.wide_floor).2.dim]

theorem ey₂ {x} (hx : z.Width x) :
    (z.ey₂ s p x).image (z.bind₂ U p x) ≤ z.knot₂ U s p := by
  rcases le_total x z.floorWide with h|h
  · exact u.ey₂_mono hs hp hx z.wide_floor.width (by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := z.toParams
                                                      let q3 := q2.toSettings
                                                      let q4 := Scale.v q3.sharp
                                                      have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                      let q8 := Tropic.Step.two q7
                                                      let q9 := x - Params.floorWide q2
                                                      let q10 := max q9 0
                                                      let q11 := Tropic.Op.sub q7 q10 q9
                                                      let q12 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q11) fun h => q9) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3 (fun h =>
                                                        Tropic.Op.sub q7 q10 (Tropic.Step.zero q7)) fun h => Tropic.Step.zero q7)) }
                                                      have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 0 q11 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 2 q10 11 rfl rfl)
                                                        (Tropic.Op.subRow q7 q10 q9)
                                                      have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 4 _ 11 rfl rfl) q10 _
                                                        (Tropic.spot_intro q7 q12 2 q10 11 rfl rfl) (@Tropic.Op.subRow q7 q10 _))
                                                      have q15 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                                                      have q16 := Tropic.spot_intro q7 q12 4 (Tropic.Step.zero q7) 11 rfl rfl
                                                      have q17 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                                                      have q18 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q16 (Tropic.Step.of_zero _ _ false q17)
                                                      have q19 := Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.spot (Nat.pow 11 4)) q18
                                                      have q21 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) (Tropic.Op.maxY q7 q9 (Tropic.Step.zero q7))
                                                      let q28 := Tropic.Step.one q7
                                                      let q30 := q3.bar
                                                      have q31 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q30 q28) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                      have q32 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q30 q28 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q31)
                                                      have q55 := fun (q1 : ¬AlmostLE q4 x (Params.floorWide q2)) => have q29 := (fun (q27 : ¬Tropic.Cmp q7 q4 q28 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :);
                                                        have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q32 :); have q40 := (fun (q34 : ¬Tropic.Good q7 false false q11) => have q35 := (Tropic.Op.maxComp q7 q9
                                                        (Tropic.Step.zero q7) q34 :); have q36 := (Tropic.Lin.ofGood _ _ false q10 true _ _ (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ false q10 true _ _ q16 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q36 :);
                                                        have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q12 _ q10 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) _ _ q16 q10 _
                                                        (Tropic.spot_intro q7 q12 2 q10 11 rfl rfl) (@Tropic.Op.subRow q7 q10 _))) _ q37 :); (Tropic.Lin.finish q7 q12 false q10 true (Tropic.Pack.spot (Nat.pow 11 2))
                                                        (Tropic.spot_intro q7 q12 2 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q38 0
                                                        (@Tropic.checked q7 q12 _ 11 rfl rfl) q33 :) :); have q42 := (fun (q26 : Tropic.Cmp q7 q8 q10 q11) => Tropic.Step.cmp_link _ _ _ _ q26 q33 (Classical.byContradiction q40) :);
                                                        have q43 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q12 0 q11 11 rfl rfl) q42 :); have q47 := (fun (q24 : ¬Tropic.Cmp q7 q8 q10 q9) =>
                                                        have q25 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q12 1 q9 11 rfl rfl) q24 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 11 1))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q12 _ q10 _ q13) _ q44 :);
                                                        (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q7 q12 2 q10 11 rfl rfl) _ q45 0 (@Tropic.checked q7 q12 _ 11 rfl rfl) q33 :) :); have q50 := (fun
                                                        (q23 : Tropic.Good q7 true false q9) => have q48 := (Tropic.Step.sign_zero _ _ q23 (@Iff.mp _ _ (@Tropic.Op.leSub q7 x _) h) :); (Tropic.Step.cmp_link _ _ _ _
                                                        (Classical.byContradiction q47) q33 q48 :) :); have q52 := (fun (q5 : ¬Tropic.Cmp q7 q8 q9 q11) => have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                        (Tropic.spot_intro q7 q12 0 q11 11 rfl rfl) q5 :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q20 (Tropic.Pack.spot
                                                        (Nat.pow 11 3)) q21 :); (Tropic.Lin.finish q7 q12 true q9 false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q7 _ 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))
                                                        (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 0
                                                        (@Tropic.checked q7 q12 _ 11 rfl rfl) q50 :) :); have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q33 :);
                                                        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q53 (Classical.byContradiction q40) :)
                                                      exact Classical.byContradiction q55))
  exact (u.ey₂_eq hs hp ⟨hx,h⟩).le

theorem ey {x} (hx : z.Width x) :
    (z.ey s p x).image (z.bind U p x) ≤ z.knot U s p .canon :=
  (z.mount_ey hs hp hx).drip_le (u.ey₂ hs hp hx)

set_option maxHeartbeats 4000000 in
theorem ey_arc {x} (e : s.t*p.log = x) :
    (z.ey s p x).image ((z.arc p x s.a s.b).image (z.bind U p x)) =
      z.knot U s p .canon := by
  apply Sub.eq_of_le_of_dim_ge ((Hom.image_mono _
    (u.arc hp (by (set_option backward.isDefEq.respectTransparency false in
                   let q2 := z.toParams
                   have q3 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                   let q6 := Scale.v (Params.basic q2)
                   let q7 := Params.ledge q2
                   let q8 := Tropic.Step.one q5
                   have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q8) (@Iff.refl _) q3
                   let q10 := Tropic.Step.two q5
                   let q11 := q2.toSettings
                   have q12 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Scale.v q11.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                   have q13 := Tropic.Step.cmp_link q5 (Scale.v q11.sharp) (Scale.v q11.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q12)
                   have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   let q16 := Tropic.Op.inv q5 2
                   have q17 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q5 q8 2) (Tropic.Op.oneRow q5)
                   let q18 := Params.slotCap q2
                   let q19 := Params.floorWide q2
                   let q20 := Tropic.Op.sub q5 q7 q8
                   let q21 := Tropic.Op.sub q5 x q7
                   let q22 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q7) (Tropic.fork q5 2 (fun h => HPrime.log p) fun h => q16))
                                                      (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q18) fun h => Tropic.Step.cost q5 q18) (Tropic.fork q5 6 (fun h => q19) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h => q6))))
                                                      (Tropic.fork q5 13 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q6) fun h => 1 / 2) (Tropic.fork q5 11 (fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p))
                     (Tropic.fork q5 12 (fun h => q20) fun h => Slot.t s))) (Tropic.fork q5 15 (Tropic.fork q5 14 (fun h => Slot.t s * HPrime.log p) fun h => q21) (Tropic.fork q5 16 (fun h => x) (Tropic.fork q5 17 (fun h => Tropic.Op.sub q5
                     (Slot.t s * HPrime.log p) x) fun h => Tropic.Op.sub q5 (Slot.t s) q18)))) }
                   have q23 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q22 10 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 3 q16 19 rfl rfl) _ _ q17
                   have q24 := Tropic.spot_intro q5 q22 2 (HPrime.log p) 19 rfl rfl
                   have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q22 11 _ 19 rfl rfl) _ _ q24 _ _ (Tropic.spot_intro q5 q22 10 (1 / 2) 19 rfl rfl) (Tropic.Op.subRow q5 (1 / 2) (HPrime.log p))
                   have q26 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
                   have q27 := Tropic.spot_intro q5 q22 11 (Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) 19 rfl rfl
                   have q28 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q5 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                   have q30 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                   have q32 := fun (q14 : ¬Tropic.Promo q5 true q16 (HPrime.log p)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q14) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q27 q28) :); (Tropic.Lin.finish q5 q22 true q16 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro q5 _ 3 q16 19 rfl rfl) (Tropic.Pack.plus
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                            (Tropic.Pack.spot (Nat.pow 19 3)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot
                                                                                                            (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                            (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0
                                                                                                            (@Tropic.checked q5 q22 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q30) :)
                   have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
                   have q36 := fun (q34 : Tropic.Good q5 false false q16) => Tropic.Op.scalePos _ _ _ _ q30 (Tropic.Step.of_zero _ _ true q34)
                   let q37 := Scale.v q11.u
                   have q38 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q37) q18) q19)
                   have q39 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q38)
                   have q40 := Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q11 p) hp) (Tropic.Step.cmp_link _ q10 _ _ q33 q36) (Tropic.Mag.rightMark _ _ _ _ q39)
                   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q20 _ (@Tropic.spot_intro q5 q22 12 q20 19 rfl rfl) q8 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) q7 _
                     (Tropic.spot_intro q5 q22 1 q7 19 rfl rfl) (@Tropic.Op.subRow q5 q7 q8))) _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.rscale q5 q22 q16 _ (Tropic.spot_intro q5 q22 3 q16 19 rfl rfl) q8 _
                     (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) 2 1 q30))
                   have q44 := Tropic.spot_intro q5 q22 13 (Slot.t s) 19 rfl rfl
                   have q45 := Tropic.spot_intro q5 q22 14 (Slot.t s * HPrime.log p) 19 rfl rfl
                   have q47 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (Slot.t s)
                   have q49 := fun (q46 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) q47 (Slot.t_pos s) (Tropic.Step.of_zero q5 (Slot.t s) true q46)
                   have q50 := Tropic.Step.prod_nz q5 (Slot.t s) (HPrime.log p) (Slot.t s * HPrime.log p) rfl q49 (Tropic.Step.cmp_link _ q10 _ _ q33 q36)
                   have q51 := Tropic.Mag.ofMul _ _ _ _ q44 _ _ q24 _ _ q45 rfl q50
                   have q52 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q18) q19) q37) _ q51
                   have q53 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q18) q19) q37)
                   have q54 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q53)
                   have q55 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q22 5 _ 19 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q54)
                   have q56 := @Iff.mp _ (¬Tropic.Cmp q5 q37 q18 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                   have q57 := Tropic.spot_intro q5 q22 5 (Tropic.Step.cost q5 q18) 19 rfl rfl
                   have q58 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q18) q19) q37)
                   have q59 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q22 4 q18 19 rfl rfl) _ _ q57 (Tropic.Step.cost_lb q5 q18) (Tropic.Step.cmp_z _ _ _ _ q56) q58
                   have q60 := Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.plus _ _ _ _ q55 _ q59)
                   have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q21 _ (@Tropic.spot_intro q5 q22 15 q21 19 rfl rfl) q7 _ (Tropic.spot_intro q5 q22 1 q7 19 rfl rfl) x _
                     (@Tropic.spot_intro q5 q22 16 x 19 rfl rfl) (@Tropic.Op.subRow q5 x q7))) _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 17 _ 19 rfl rfl) x _
                     (@Tropic.spot_intro q5 q22 16 x 19 rfl rfl) _ _ q45 (@Tropic.Op.subRow q5 _ x)))
                   have q63 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q42)
                   have q69 := fun (q67 : ¬Tropic.Good q5 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) q47 (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q67)
                   have q72 := fun (q70 : ¬Tropic.Good q5 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.sign_cover _ _ q70)
                   have q73 := Tropic.Step.prod_sign q5 (Slot.t s) (HPrime.log p) (Slot.t s * HPrime.log p) rfl false false (Classical.byContradiction q69) (Classical.byContradiction q72)
                   have q74 := Tropic.spot_intro q5 q22 17 (Tropic.Op.sub q5 (Slot.t s * HPrime.log p) x) 19 rfl rfl
                   have q75 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ x) e)
                   have q76 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Lin.ofGood _ _ _ x false _ _ q45 q73) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Lin.ofGood _ _ _ x _ _ _ q74 q75)
                   have q77 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ x _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 17 _ 19 rfl rfl) x _ (Tropic.spot_intro q5 q22 16 x 19 rfl rfl) _ _ q45
                     (@Tropic.Op.subRow q5 _ x))) _ q76
                   have q79 := fun (q66 : ¬Tropic.Good q5 true false x) => Tropic.Lin.finish q5 q22 true x false (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.spot_intro q5 q22 16 x 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 19 17))))) q77 0 (@Tropic.checked q5 q22 _ 19 rfl rfl) q66
                   have q86 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ x) e)
                   have q89 := fun (q87 : ¬Tropic.Good q5 true false q16) => Tropic.Op.scalePos _ _ _ _ q30 (Tropic.Step.sign_cover _ _ q87)
                   have q90 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q5 q22 3 q16 19 rfl rfl) (Classical.byContradiction q89)
                   have q91 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q90 2
                   have q92 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q74 q86) _ q91
                   have q96 := fun (q94 : Tropic.Good q5 true true q20) => @Iff.mp (1 < q7) _ (Tropic.Op.ltNot q5 q8 q7) (@And.left _ _ (@Params.ledge_gaps q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q7 q8) q94)
                   have q102 := fun (q99 : Tropic.Good q5 false false q20) => have q100 := (@Iff.mpr _ (Tropic.Good q5 true true q20) (Tropic.Op.leSub q5 q7 q8) (Tropic.Step.of_zero _ _ true q99) :);
                     (@Iff.mp (1 < q7) _ (Tropic.Op.ltNot q5 q8 q7) (And.left (Params.ledge_gaps q2)) q100 :)
                   have q106 := Tropic.spot_intro q5 q22 18 (Tropic.Op.sub q5 (Slot.t s) q18) 19 rfl rfl
                   have q107 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Slot.t s) q18)) (Tropic.Op.leSub q5 (Slot.t s) q18) (@And.right _ _ (@And.right _ _ hs))
                   have q108 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q106 q107
                   have q112 := fun (q104 : ¬Tropic.Promo q5 true (Slot.t s) q18) => have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 4 q18 19 rfl rfl) q104 :); have q109 := (Tropic.Lin.plus _ _ _ _
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))) q108 :); have q110 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ _ _
                     (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 18 _ 19 rfl rfl) q18 _ (Tropic.spot_intro q5 q22 4 q18 19 rfl rfl) _ _ q44 (@Tropic.Op.subRow q5 _ q18))) _ q109 :);
                     (Tropic.Lin.finish q5 q22 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 19 13)) q44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.Pack.spot (Nat.pow 19 4)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))))) q110 0
                        (@Tropic.checked q5 q22 _ 19 rfl rfl) (@Iff.mp _ _ q47 (Slot.t_pos s)) :)
                   have q113 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q112)
                   have q114 := Tropic.Mag.weak _ _ _ q10 _ _ q44 _ _ (Tropic.spot_intro q5 q22 4 q18 19 rfl rfl) q113 q49 q58
                   have q117 := @Iff.mp _ (¬Tropic.Cmp q5 q18 q19 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                   have q118 := @Iff.mp _ (¬Tropic.Cmp q5 q37 q19 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                   have q119 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q22 6 q19 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q19) (Tropic.Step.cmp_z _ _ _ _ q118) q58
                   have q120 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q22 _ q19 _ (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q19 (Tropic.Mag.leftMark _ _ _ _ q53))) _ q119
                   have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ q120
                   have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 6 q19 19 rfl rfl) q117 q13 _ q121 (@Tropic.checked q5 q22 _ 19 rfl rfl)
                   have q123 := @Iff.mp _ (¬Tropic.Cmp q5 q37 q6 q8) (@Iff.refl _) (@And.left _ _ (@Params.gaps_basic q2))
                   have q124 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q22 8 q6 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 9 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q123) q58
                   have q125 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q22 _ q6 _ (@Tropic.spot_intro q5 q22 9 _ 19 rfl rfl) (@Tropic.Mag.leftMark q5 _ q6 q18 q54)) _ q124
                   have q126 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ q125
                   have q127 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 8 q6 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _
                     (Params.ledge_gaps q2)))) q13 _ q126 (@Tropic.checked q5 q22 _ 19 rfl rfl)
                   have q129 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 4 q18 19 rfl rfl) q56 q13 _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.ofUnit q5 q22 _ _
                     (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q55 _ q59)) (@Tropic.checked q5 q22 _ 19 rfl rfl)
                   have q139 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q37) q18) q19)
                   have q143 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.marked q5 q22 _ q18 _ q57
                     (@Tropic.Mag.rightMark q5 _ _ q18 (Tropic.Mag.leftMark _ _ _ _ q38))) _ (@Tropic.Mag.weak q5 q22 _ q10 q18 _ (Tropic.spot_intro q5 q22 4 q18 19 rfl rfl) _ _ q57 (Tropic.Step.cost_lb q5 q18)
                     (Tropic.Step.cmp_z _ _ _ _ q56) q139))
                   have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 4 q18 19 rfl rfl) q56 q13 _ q143 (@Tropic.checked q5 q22 _ 19 rfl rfl)
                   have q145 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.marked q5 q22 _ q19 _
                     (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q19 q38)) _ (@Tropic.Mag.weak q5 q22 _ q10 q19 _ (Tropic.spot_intro q5 q22 6 q19 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl)
                     (Tropic.Step.cost_lb q5 q19) (Tropic.Step.cmp_z _ _ _ _ q118) q139))
                   have q146 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 6 q19 19 rfl rfl) q117 q13 _ q145 (@Tropic.checked q5 q22 _ 19 rfl rfl)
                   have q148 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.marked q5 q22 _ q6 _
                     (@Tropic.spot_intro q5 q22 9 _ 19 rfl rfl) (@Tropic.Mag.leftMark q5 _ q6 q37 q39)) _ (@Tropic.Mag.weak q5 q22 _ q10 q6 _ (Tropic.spot_intro q5 q22 8 q6 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 9 _ 19 rfl rfl)
                     (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q123) q139))
                   have q149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 8 q6 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _
                     (Params.ledge_gaps q2)))) q13 _ q148 (@Tropic.checked q5 q22 _ 19 rfl rfl)
                   have q151 := fun (q1 : ¬Params.Slim q2 x) => have q81 := (fun (q65 : ¬Tropic.Good q5 true false q21) => have q80 := (@And.intro (0 ≤ x) _ (Classical.byContradiction q79) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 x q7)
                     (@Tropic.Step.sign_cover q5 q21 q65)) :); (q1 q80 :) :); have q83 := (fun (q64 : Tropic.Promo q5 false q20 q21) => Tropic.Step.promo_sign _ _ _ _ q64 (Classical.byContradiction q81) :);
                     have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 15 q21 19 rfl rfl) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ q63 (Tropic.Pack.spot (Nat.pow 19 15)) q84 :); have q98 := (fun
                     (q61 : ¬Tropic.Cmp q5 q10 q20 (Slot.t s * HPrime.log p)) => have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q45 q61) _ q92 :);
                     (Tropic.Lin.finish q5 q22 true q20 true (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.spot_intro q5 q22 12 q20 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2) (Tropic.Pack.swap
                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1)))))) (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 19 17)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q93) 0 (@Tropic.checked q5 q22 _ 19 rfl rfl) q96 :) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q5 q22 12 q20 19 rfl rfl) _ _ q45 (Classical.byContradiction q98) q102 q58 :); have q131 := (fun (q43 : Tropic.Cmp q5 q10 q7 q20) => have q115 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q22 _ _
                     (@Tropic.Mag.weak q5 q22 _ q37 _ _ q24 q8 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q11 p) hp) (Tropic.Step.cmp_link _ q10 _ _ q33 q36) (@Tropic.Mag.rightMark q5 _ _ q37 q53)) _
                     (@Tropic.Mag.weak q5 q22 _ q10 q7 _ (Tropic.spot_intro q5 q22 1 q7 19 rfl rfl) q20 _ (Tropic.spot_intro q5 q22 12 q20 19 rfl rfl) q43 (@Tropic.Step.cmp_z q5 q6 q7 q8 q9) q58)) _ (Tropic.Mag.plus _ _ _ _ q103 _ q114) :);
                     have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q7 19 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q60 _ q115)
                     (@Tropic.checked q5 q22 _ 19 rfl rfl) :); have q128 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q116 q122) q127 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q128 q129) :) :);
                     have q132 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q22 12 q20 19 rfl rfl) q131 :); have q138 := (fun (q41 : ¬Tropic.Cmp q5 q10 q7 q16) => have q133 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                     (Tropic.spot_intro q5 q22 3 q16 19 rfl rfl) q41 :); have q134 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q133 2 :); have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                     (Nat.pow 19 12)) q132 _ q134 :); have q136 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q42) _ q135 :); (Tropic.Lin.finish q5 q22 false q7 false (Tropic.Pack.spot (Nat.pow 19 1))
                     (Tropic.spot_intro q5 q22 1 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 0)))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 19 0)) 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2))) q136 0 (@Tropic.checked q5 q22 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q9) :) :);
                     have q140 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 3 q16 19 rfl rfl) (Classical.byContradiction q138) (Tropic.Step.cmp_z _ _ _ _ q9) q139 :);
                     have q141 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q22 _ q10 q16 _ (Tropic.spot_intro q5 q22 3 q16 19 rfl rfl) _ _ q24 q33 q36 (@Tropic.Mag.twoMark q5 _)) _ q140 :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _
                     (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q40 _ q141) (@Tropic.checked q5 q22 _ 19 rfl rfl) :); have q147 := (Tropic.Mag.joinOut _ _ _ _
                     (Tropic.Mag.joinOut _ _ _ _ q142 q144) q146 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q147 q149) :)
                   exact Classical.byContradiction q151)) s.a_pos s.b)).trans (u.ey hs hp (by (set_option backward.isDefEq.respectTransparency false in
                                                                                               let q2 := z.toParams
                                                                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                               let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                               let q6 := Scale.v (Params.d q2)
                                                                                               let q7 := Tropic.Step.one q5
                                                                                               let q10 := HPrime.log p
                                                                                               let q11 := Slot.t s * q10
                                                                                               let q12 := Params.slotCap q2
                                                                                               let q13 := Params.floorWide q2
                                                                                               have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                               let q15 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                                                               let q16 := Tropic.Op.inv q5 2
                                                                                               let q17 := Tropic.Op.sub q5 q15 q10
                                                                                               let q18 := Tropic.Op.sub q5 (Slot.t s) q12
                                                                                               let q19 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h =>
                                                                                                                                  x) (Tropic.fork q5 2 (fun h => Slot.t s) fun h => q10)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q11)
                                                                                                                                  fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 6 (fun h => q12) fun h => q13))) (Tropic.fork q5 11
                                                                                                 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h => q6) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q6)
                                                                                                 fun h => Tropic.Op.sub q5 q11 x)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q15) fun h => q16) (Tropic.fork q5 14 (fun h => q17) fun h =>
                                                                                                 q18))) }
                                                                                               have q20 := Tropic.spot_intro q5 q19 11 (Tropic.Op.sub q5 q11 x) 15 rfl rfl
                                                                                               have q21 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q11 x) e)
                                                                                               have q26 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (Slot.t s)
                                                                                               have q28 := fun (q25 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) q26 (Slot.t_pos s)
                                                                                                 (Tropic.Step.of_zero q5 (Slot.t s) true q25)
                                                                                               have q30 := Tropic.Op.scaleMul _ _ _ q15 _ _ (Tropic.Op.divRow q5 q7 2) (Tropic.Op.oneRow q5)
                                                                                               have q31 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q19 12 q15 15 rfl rfl) _ _ (Tropic.spot_intro q5 q19 13 q16 15 rfl rfl) _ _ q30
                                                                                               have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q19 14 q17 15 rfl rfl) _ _ (Tropic.spot_intro q5 q19 3 q10 15 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q5 q19 12 q15 15 rfl rfl) (Tropic.Op.subRow q5 q15 q10)
                                                                                               have q33 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q32)
                                                                                               have q35 := @Iff.mp _ (Tropic.Good q5 true true q17) (Tropic.Op.leSub q5 q15 q10) (And.left (HPrime.log_bounds p))
                                                                                               have q36 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q5 q19 14 q17 15 rfl rfl) q35
                                                                                               have q38 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                                                                                               have q40 := fun (q29 : ¬Tropic.Promo q5 true q16 q10) => have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                 (Tropic.spot_intro q5 q19 3 q10 15 rfl rfl) q29 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 15 3))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) q36 :);
                                                                                                 (Tropic.Lin.finish q5 q19 true q16 true (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.spot_intro q5 q19 13 q16 15 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                    (Tropic.Pack.spot (Nat.pow 15 13)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot
                                                                                                    (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q37) 0
                                                                                                    (@Tropic.checked q5 q19 _ 15 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q38) :)
                                                                                               have q41 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40)
                                                                                               have q44 := fun (q42 : Tropic.Good q5 false false q16) => Tropic.Op.scalePos _ _ _ _ q38 (Tropic.Step.of_zero _ _ true q42)
                                                                                               let q45 := Tropic.Step.two q5
                                                                                               have q48 := fun (q46 : ¬Tropic.Good q5 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) q26 (Slot.t_pos s)
                                                                                                 (Tropic.Step.sign_cover _ _ q46)
                                                                                               have q51 := fun (q49 : ¬Tropic.Good q5 true false q10) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q40)
                                                                                                 (Tropic.Step.sign_cover _ _ q49)
                                                                                               have q52 := Tropic.Step.prod_sign q5 (Slot.t s) q10 q11 rfl false false (Classical.byContradiction q48) (Classical.byContradiction q51)
                                                                                               have q54 := fun (q24 : Tropic.Good q5 true true q11) => Tropic.Step.prod_nz q5 (Slot.t s) q10 q11 rfl q28
                                                                                                 (Tropic.Step.cmp_link _ q45 _ _ q41 q44) (Tropic.Step.sign_zero _ _ q52 q24)
                                                                                               have q56 := fun (q9 : ¬Tropic.Promo q5 true q11 x) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))
                                                                                                 (@Tropic.Lin.ofNotPromo q5 _ q11 _ x _ (@Tropic.spot_intro q5 _ 1 x 15 rfl rfl) q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                                 (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q20 q21) :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q11 _
                                                                                                 (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 11 _ 15 rfl rfl) x _ (@Tropic.spot_intro q5 _ 1 x 15 rfl rfl) q11 _
                                                                                                 (@Tropic.spot_intro q5 _ 4 q11 15 rfl rfl) (@Tropic.Op.subRow q5 q11 x))) _ q22 :);
                                                                                                 (Tropic.Lin.finish q5 q19 true q11 true (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro q5 _ 4 q11 15 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.spot (Nat.pow 15 11))))) q23 0 (@Tropic.checked q5 q19 _ 15 rfl rfl) q54 :)
                                                                                               have q58 := fun (q8 : ¬Tropic.Good q5 true false x) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q56)
                                                                                                 (Tropic.Step.sign_cover _ _ q8)
                                                                                               let q61 := q2.toSettings
                                                                                               let q62 := Scale.v q61.G
                                                                                               have q63 := @Iff.mp _ (¬Tropic.Cmp q5 q45 q62 q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                                               have q64 := Tropic.Step.cmp_link q5 (Scale.v q61.sharp) q62 q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q63)
                                                                                               let q65 := Scale.v q61.u
                                                                                               let q66 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q12) q13) q65
                                                                                               have q67 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q66)
                                                                                               have q68 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q67)
                                                                                               have q69 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 5 _ 15 rfl rfl) q68
                                                                                               have q70 := @Iff.mp _ (¬Tropic.Cmp q5 q65 q12 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                               have q71 := Tropic.spot_intro q5 q19 5 (Tropic.Step.cost q5 q12) 15 rfl rfl
                                                                                               have q72 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q5 q19 6 q12 15 rfl rfl) _ _ q71 (Tropic.Step.cost_lb q5 q12)
                                                                                                 (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q5 q66)
                                                                                               have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q19 _ _ (@Tropic.Mag.ofMul q5 q19 _ _ (@Tropic.spot_intro q5 q19 2 _ 15 rfl rfl) q10 _
                                                                                                 (Tropic.spot_intro q5 q19 3 q10 15 rfl rfl) q11 _ (@Tropic.spot_intro q5 q19 4 q11 15 rfl rfl) rfl (@Tropic.Step.prod_nz q5 _ q10 q11 rfl q28
                                                                                                 (Tropic.Step.cmp_link _ q45 _ _ q41 q44)))) _ (Tropic.Mag.plus _ _ _ _ q69 _ q72)
                                                                                               have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q10 15 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q7 15 rfl rfl)
                                                                                                 (@Tropic.Op.impApp _ _ (@Settings.on_p q61 p) hp) (Tropic.Step.cmp_link _ q45 _ _ q41 q44) (@Tropic.Mag.rightMark q5 q66 _ q65
                                                                                                 (Tropic.Mag.rootMark q5 q66))
                                                                                               have q76 := Tropic.Lin.ofZero _ _ true x _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ q20 x _
                                                                                                 (Tropic.spot_intro q5 q19 1 x 15 rfl rfl) q11 _ (Tropic.spot_intro q5 q19 4 q11 15 rfl rfl) (@Tropic.Op.subRow q5 q11 x)))
                                                                                               have q78 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q11 x) e)
                                                                                               have q80 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q56)
                                                                                               have q82 := fun (q75 : ¬Tropic.Cmp q5 q45 x q11) => have q77 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                 (Tropic.spot_intro q5 q19 4 q11 15 rfl rfl) q75 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 15 4))) q77 (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Lin.ofGood _ _ _ x _ _ _ q20 q78) :);
                                                                                                 (Tropic.Lin.finish q5 q19 true x true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q19 1 x 15 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))
                                                                                                    (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q79) 0 (@Tropic.checked q5 q19 _ 15 rfl rfl) q80 :)
                                                                                               have q83 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
                                                                                               have q84 := Tropic.Step.prod_nz q5 (Slot.t s) q10 q11 rfl q28 (Tropic.Step.cmp_link _ q45 _ _ q41 q44)
                                                                                               have q85 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 x 15 rfl rfl) _ _ (Tropic.spot_intro q5 q19 4 q11 15 rfl rfl)
                                                                                                 (Classical.byContradiction q82) (Tropic.Step.cmp_link _ q45 _ _ q83 q84) (Tropic.Mag.twoMark q5 q66)
                                                                                               have q88 := @Iff.mp _ (Tropic.Good q5 true true q18) (Tropic.Op.leSub q5 (Slot.t s) q12) (@And.right _ _ (@And.right _ _ hs))
                                                                                               have q89 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q5 q19 15 q18 15 rfl rfl) q88
                                                                                               have q93 := fun (q86 : ¬Tropic.Promo q5 true (Slot.t s) q12) => have q87 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                 (Tropic.spot_intro q5 q19 6 q12 15 rfl rfl) q86 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 15 6))) q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) q89 :); have q91 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                 (@Tropic.Lin.ofZero q5 q19 _ _ _ (@Tropic.Lin.radd q5 q19 q18 _ (@Tropic.spot_intro q5 q19 15 q18 15 rfl rfl) q12 _
                                                                                                 (Tropic.spot_intro q5 q19 6 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 (Slot.t s) 15 rfl rfl) (@Tropic.Op.subRow q5 _ q12))) _ q90 :);
                                                                                                 (Tropic.Lin.finish q5 q19 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q19 2 (Slot.t s) 15 rfl rfl)
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 6)))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))))) q91 0 (@Tropic.checked q5 q19 _ 15 rfl rfl) (@Iff.mp _ _ q26 (Slot.t_pos s)) :)
                                                                                               have q94 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93)
                                                                                               have q95 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q5 q19 2 (Slot.t s) 15 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q5 q19 6 q12 15 rfl rfl) q94 q28 (Tropic.Mag.twoMark q5 q66)
                                                                                               have q96 := Tropic.Mag.plus _ _ _ _ q74 _ (Tropic.Mag.plus _ _ _ _ q85 _ q95)
                                                                                               have q98 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q13 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                               have q99 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q19 0 q7 15 rfl rfl)
                                                                                               have q100 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 8 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 q66 _ q13 q67)
                                                                                               have q101 := @Iff.mp _ (¬Tropic.Cmp q5 q65 q13 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                                               have q102 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q5 q19 7 q13 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 8 _ 15 rfl rfl)
                                                                                                 (Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_z _ _ _ _ q101) (Tropic.Mag.twoMark q5 q66)
                                                                                               have q103 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q66 _ q99) _ (Tropic.Mag.plus _ _ _ _ q100 _ q102)
                                                                                               have q104 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q7 15 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q5 q19 7 q13 15 rfl rfl) q98 q64 _ q103 (@Tropic.checked q5 q19 _ 15 rfl rfl)
                                                                                               have q105 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q6 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                                               have q106 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q66 _ q99) _ (@Tropic.Mag.plus q5 q19 q66 _ (@Tropic.Mag.marked q5 q19 q66 q6 _
                                                                                                 (@Tropic.spot_intro q5 q19 10 _ 15 rfl rfl) (@Tropic.Mag.leftMark q5 q66 q6 q12 (Tropic.Mag.leftMark _ _ _ _ q67))) _
                                                                                                 (@Tropic.Mag.weak q5 q19 q66 q45 q6 _ (Tropic.spot_intro q5 q19 9 q6 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 10 _ 15 rfl rfl)
                                                                                                 (@Tropic.Step.cost_lb q5 q6) (@Tropic.Step.cmp_z q5 q13 q6 q7 q105) (Tropic.Mag.twoMark q5 q66)))
                                                                                               have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q7 15 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q5 q19 9 q6 15 rfl rfl) q105 q64 _ q106 (@Tropic.checked q5 q19 _ 15 rfl rfl)
                                                                                               have q109 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q19 9 q6 15 rfl rfl)
                                                                                                 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))) q64 _ q106 (@Tropic.checked q5 q19 _ 15 rfl rfl)
                                                                                               have q111 := fun (q1 : ¬Params.Width q2 x) => have q60 := (fun (q3 : Tropic.Cmp q5 q6 x q7) => have q59 := (@And.intro (0 ≤ x) (Scale.Mod
                                                                                                 (Params.d q2) x) (Classical.byContradiction q58) q3 :); (q1 q59 :) :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                 (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 x 15 rfl rfl) q60 q64 _ (Tropic.Mag.plus _ _ _ _ q73 _ q96)
                                                                                                 (@Tropic.checked q5 q19 _ 15 rfl rfl) :); have q108 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q97 q104) q107 :);
                                                                                                 (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q108 q109) :)
                                                                                               exact Classical.byContradiction q111))))
  rw [u.dim_eye_arc hs hp e,(u.free_knot hs hp _).dim]

theorem ey_eq {x} (hx : z.Width x) (h : s.t*p.log ≤ₐ[z.sharp.v] x) :
    (z.ey s p x).image (z.bind U p x) = z.knot U s p .canon := by
  apply Sub.eq_of_le_of_dim_ge (u.ey hs hp hx)
  have hw : z.Width (s.t*p.log) := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := z.toParams
                                       let q3 := HPrime.log p
                                       let q4 := Slot.t s * q3
                                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                       let q8 := Scale.v (Params.d q2)
                                       let q9 := Tropic.Step.one q7
                                       have q11 := Tropic.Op.ltNot q7 (Tropic.Step.zero q7) (Slot.t s)
                                       have q13 := fun (q10 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) q11 (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q10)
                                       have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let q17 := Tropic.Op.inv q7 2
                                       let q18 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                       have q19 := Tropic.Op.scaleMul _ _ _ q18 _ _ (Tropic.Op.divRow q7 q9 2) (Tropic.Op.oneRow q7)
                                       let q20 := Params.slotCap q2
                                       let q21 := Params.floorWide q2
                                       let q22 := Tropic.Op.sub q7 q18 q3
                                       let q23 := Tropic.Op.sub q7 (Slot.t s) q20
                                       let q24 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4) fun h => Slot.t s)) (Tropic.fork q7 4
                                                                          (Tropic.fork q7 3 (fun h => q3) fun h => Tropic.Step.cost q7 q20) (Tropic.fork q7 5 (fun h => q20) fun h => q21))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h =>
                                         Tropic.Step.cost q7 q21) (Tropic.fork q7 8 (fun h => q8) fun h => Tropic.Step.cost q7 q8)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q18) fun h => q17) (Tropic.fork q7 12 (fun h => q22)
                                         fun h => q23))) }
                                       have q25 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q24 10 q18 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 11 q17 13 rfl rfl) _ _ q19
                                       have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q24 12 q22 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q3 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 10 q18 13 rfl rfl)
                                         (Tropic.Op.subRow q7 q18 q3)
                                       have q27 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
                                       have q29 := @Iff.mp _ (Tropic.Good q7 true true q22) (Tropic.Op.leSub q7 q18 q3) (And.left (HPrime.log_bounds p))
                                       have q30 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q7 q24 12 q22 13 rfl rfl) q29
                                       have q32 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                       have q34 := fun (q15 : ¬Tropic.Promo q7 true q17 q3) => have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q3 13 rfl rfl) q15 :); have q31 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))) q30 :);
                                         (Tropic.Lin.finish q7 q24 true q17 true (Tropic.Pack.spot (Nat.pow 13 11)) (@Tropic.spot_intro q7 _ 11 q17 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                            (Tropic.Pack.spot (Nat.pow 13 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 11)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 12))
                                            (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 13 12))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 0 (@Tropic.checked q7 q24 _ 13 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q32) :)
                                       have q36 := fun (q14 : ¬Tropic.Good q7 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q34) (Tropic.Step.sign_cover _ _ q14)
                                       have q37 := Tropic.Step.prod_sign q7 (Slot.t s) q3 q4 rfl false false (Classical.byContradiction q13) (Classical.byContradiction q36)
                                       let q40 := q2.toSettings
                                       let q41 := Scale.v q40.G
                                       have q42 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q40.h) q41 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                                       have q43 := Tropic.Step.cmp_link q7 (Scale.v q40.sharp) q41 q9 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q42)
                                       have q46 := fun (q44 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) q11 (Slot.t_pos s) (Tropic.Step.of_zero q7 (Slot.t s) true q44)
                                       have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34)
                                       have q50 := fun (q48 : Tropic.Good q7 false false q17) => Tropic.Op.scalePos _ _ _ _ q32 (Tropic.Step.of_zero _ _ true q48)
                                       let q51 := Tropic.Step.two q7
                                       have q52 := Tropic.Step.prod_nz q7 (Slot.t s) q3 q4 rfl q46 (Tropic.Step.cmp_link _ q51 _ _ q47 q50)
                                       have q53 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q24 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q3 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q4 13 rfl rfl) rfl q52
                                       let q54 := Scale.v q40.u
                                       let q55 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q20) q21) q54
                                       have q56 := Tropic.Mag.leftMark q7 q55 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q20) q21) q54 (Tropic.Mag.rootMark q7 q55)
                                       have q57 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q56)
                                       have q58 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q24 4 _ 13 rfl rfl) q57
                                       have q59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q55 _ q53) _ q58
                                       have q60 := @Iff.mp _ (¬Tropic.Cmp q7 q54 q20 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                       have q61 := Tropic.spot_intro q7 q24 4 (Tropic.Step.cost q7 q20) 13 rfl rfl
                                       have q62 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q7 q24 5 q20 13 rfl rfl) _ _ q61 (Tropic.Step.cost_lb q7 q20) (Tropic.Step.cmp_z _ _ _ _ q60) (Tropic.Mag.twoMark q7 q55)
                                       have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q3 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q40 p) hp)
                                         (Tropic.Step.cmp_link _ q51 _ _ q47 q50) (@Tropic.Mag.rightMark q7 q55 _ q54 (Tropic.Mag.rootMark q7 q55))
                                       have q66 := @Iff.mp _ (Tropic.Good q7 true true q23) (Tropic.Op.leSub q7 (Slot.t s) q20) (@And.right _ _ (@And.right _ _ hs))
                                       have q67 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q7 q24 13 q23 13 rfl rfl) q66
                                       have q71 := fun (q64 : ¬Tropic.Promo q7 true (Slot.t s) q20) => have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 5 q20 13 rfl rfl) q64 :); have q68 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13))) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ _ _
                                         (@Tropic.Lin.radd q7 q24 q23 _ (@Tropic.spot_intro q7 q24 13 q23 13 rfl rfl) q20 _ (Tropic.spot_intro q7 q24 5 q20 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 2 (Slot.t s) 13 rfl rfl)
                                         (@Tropic.Op.subRow q7 _ q20))) _ q68 :); (Tropic.Lin.finish q7 q24 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q7 q24 2 (Slot.t s) 13 rfl rfl) (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 13)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13))))) q69 0
                                                                                     (@Tropic.checked q7 q24 _ 13 rfl rfl) (@Iff.mp _ _ q11 (Slot.t_pos s)) :)
                                       have q72 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71)
                                       have q73 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q7 q24 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q20 13 rfl rfl) q72 q46 (Tropic.Mag.twoMark q7 q55)
                                       have q74 := Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.plus _ _ _ _ q63 _ q73)
                                       have q76 := @Iff.mp _ (¬Tropic.Cmp q7 q20 q21 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                       have q77 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl)
                                       have q78 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q24 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 q55 _ q21 q56)
                                       have q79 := @Iff.mp _ (¬Tropic.Cmp q7 q54 q21 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                       have q80 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q7 q24 6 q21 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q79)
                                         (Tropic.Mag.twoMark q7 q55)
                                       have q81 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q55 _ q77) _ (Tropic.Mag.plus _ _ _ _ q78 _ q80)
                                       have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 6 q21 13 rfl rfl) q76 q43 _ q81 (@Tropic.checked q7 q24 _ 13 rfl rfl)
                                       have q83 := @Iff.mp _ (¬Tropic.Cmp q7 q21 q8 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                       have q84 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q55 _ q77) _ (@Tropic.Mag.plus q7 q24 q55 _ (@Tropic.Mag.marked q7 q24 q55 q8 _ (@Tropic.spot_intro q7 q24 9 _ 13 rfl rfl)
                                         (@Tropic.Mag.leftMark q7 q55 q8 q20 (Tropic.Mag.leftMark _ _ _ _ q56))) _ (@Tropic.Mag.weak q7 q24 q55 q51 q8 _ (Tropic.spot_intro q7 q24 8 q8 13 rfl rfl) _ _
                                         (@Tropic.spot_intro q7 q24 9 _ 13 rfl rfl) (@Tropic.Step.cost_lb q7 q8) (@Tropic.Step.cmp_z q7 q21 q8 q9 q83) (Tropic.Mag.twoMark q7 q55)))
                                       have q85 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 8 q8 13 rfl rfl) q83 q43 _ q84 (@Tropic.checked q7 q24 _ 13 rfl rfl)
                                       have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 8 q8 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                         (@Params.gaps_d q2))) q43 _ q84 (@Tropic.checked q7 q24 _ 13 rfl rfl)
                                       have q89 := fun (q1 : ¬Params.Width q2 q4) => have q39 := (fun (q5 : Tropic.Cmp q7 q8 q4 q9) => have q38 := (@And.intro (0 ≤ q4) (Scale.Mod (Params.d q2) q4) q37 q5 :); (q1 q38 :) :);
                                         have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q4 13 rfl rfl) q39 q43 _ (Tropic.Mag.plus _ _ _ _ q59 _ q74)
                                         (@Tropic.checked q7 q24 _ 13 rfl rfl) :); have q86 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q75 q82) q85 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q86 q87) :)
                                       exact Classical.byContradiction q89)
  rw [← u.ey_arc hs hp rfl]
  apply le_trans (Sub.dim_mono (Hom.image_mono _ (u.arc hp (by (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 := z.toParams
                                                                let q3 := Slot.t s * HPrime.log p
                                                                have q4 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                let q7 := Scale.v (Params.basic q2)
                                                                let q8 := Params.ledge q2
                                                                let q9 := Tropic.Step.one q6
                                                                have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) q4
                                                                let q11 := q2.toSettings
                                                                let q12 := q11.bar
                                                                have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.bigger q2)) q12 q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))
                                                                have q14 := Tropic.Step.cmp_link q6 (Scale.v q11.r) q12 q9 (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                                have q16 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (Slot.t s)
                                                                have q18 := fun (q15 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) q16 (Slot.t_pos s) (Tropic.Step.of_zero q6
                                                                  (Slot.t s) true q15)
                                                                have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                let q21 := Tropic.Op.inv q6 2
                                                                let q22 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                                have q23 := Tropic.Op.scaleMul _ _ _ q22 _ _ (Tropic.Op.divRow q6 q9 2) (Tropic.Op.oneRow q6)
                                                                let q24 := Params.slotCap q2
                                                                let q25 := Tropic.Op.sub q6 q8 q9
                                                                let q26 := Params.floorWide q2
                                                                let q27 := Tropic.Op.sub q6 q22 (HPrime.log p)
                                                                let q28 := Tropic.Op.sub q6 (Slot.t s) q24
                                                                let q29 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2
                                                                                                   (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q24)
                                                                                                   (Tropic.fork q6 6 (fun h => q24) fun h => q25))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q26) fun h =>
                                                                  Tropic.Step.cost q6 q26) (Tropic.fork q6 10 (fun h => q7) fun h => Tropic.Step.cost q6 q7)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q22) fun h => q21)
                                                                  (Tropic.fork q6 14 (fun h => q27) (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 q3 q8) fun h => q28)))) }
                                                                have q30 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q29 12 q22 17 rfl rfl) _ _ (Tropic.spot_intro q6 q29 13 q21 17 rfl rfl) _ _ q23
                                                                have q31 := Tropic.spot_intro q6 q29 3 (HPrime.log p) 17 rfl rfl
                                                                have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q29 14 q27 17 rfl rfl) _ _ q31 _ _ (Tropic.spot_intro q6 q29 12 q22 17 rfl rfl) (Tropic.Op.subRow q6 q22
                                                                  (HPrime.log p))
                                                                have q33 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q32)
                                                                have q34 := @Iff.mp _ (Tropic.Good q6 true true q27) (Tropic.Op.leSub q6 q22 (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                                have q35 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q6 q29 14 q27 17 rfl rfl) q34
                                                                have q37 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                                                have q39 := fun (q19 : ¬Tropic.Promo q6 true q21 (HPrime.log p)) => have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))
                                                                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))) q35 :);
                                                                  (Tropic.Lin.finish q6 q29 true q21 true (Tropic.Pack.spot (Nat.pow 17 13)) (@Tropic.spot_intro q6 _ 13 q21 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 13)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 0 (@Tropic.checked q6 q29 _ 17 rfl rfl)
                                                                     (Tropic.Op.scalePos _ _ _ _ q37) :)
                                                                have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
                                                                have q43 := fun (q41 : Tropic.Good q6 false false q21) => Tropic.Op.scalePos _ _ _ _ q37 (Tropic.Step.of_zero _ _ true q41)
                                                                let q44 := Tropic.Step.two q6
                                                                have q45 := Tropic.Step.prod_nz q6 (Slot.t s) (HPrime.log p) q3 rfl q18 (Tropic.Step.cmp_link _ q44 _ _ q40 q43)
                                                                have q46 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q29 2 (Slot.t s) 17 rfl rfl) _ _ q31 _ _ (Tropic.spot_intro q6 q29 4 q3 17 rfl rfl) (@Eq.refl (NSA.Obj.El
                                                                  (fixed ℝ)) q3) q45
                                                                let q47 := Scale.v q11.u
                                                                let q48 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q24) q26) q47
                                                                have q49 := Tropic.Mag.leftMark q6 q48 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q24) q26) q47 (Tropic.Mag.rootMark q6 q48)
                                                                have q50 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q49)
                                                                have q51 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q29 5 _ 17 rfl rfl) q50
                                                                have q52 := @Iff.mp _ (¬Tropic.Cmp q6 q47 q24 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                have q53 := Tropic.spot_intro q6 q29 5 (Tropic.Step.cost q6 q24) 17 rfl rfl
                                                                have q54 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q6 q29 6 q24 17 rfl rfl) _ _ q53 (Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q52)
                                                                  (Tropic.Mag.twoMark q6 q48)
                                                                have q55 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q48 _ q46) _ (Tropic.Mag.plus _ _ _ _ q51 _ q54)
                                                                have q56 := Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q6 q29 0 q9 17 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q11 p) hp)
                                                                  (Tropic.Step.cmp_link _ q44 _ _ q40 q43) (@Tropic.Mag.rightMark q6 q48 _ q47 (Tropic.Mag.rootMark q6 q48))
                                                                have q58 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzPlus q6 q29 _ (@Tropic.Lin.rscale q6 q29 q21 _ (Tropic.spot_intro q6 q29 13 q21 17 rfl rfl) q9 _
                                                                  (Tropic.spot_intro q6 q29 0 q9 17 rfl rfl) 2 1 q37) _ (@Tropic.Lin.radd q6 q29 q25 _ (Tropic.spot_intro q6 q29 7 q25 17 rfl rfl) q9 _
                                                                  (Tropic.spot_intro q6 q29 0 q9 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q29 1 q8 17 rfl rfl) (@Tropic.Op.subRow q6 q8 q9)))
                                                                let q60 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q47) q24) q26
                                                                have q61 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q60)
                                                                have q62 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q61)
                                                                have q63 := Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q6 q29 0 q9 17 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q11 p) hp)
                                                                  (Tropic.Step.cmp_link _ q44 _ _ q40 q43) q62
                                                                have q66 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q29 0 q9 17 rfl rfl)
                                                                have q67 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q60 _ q66) _ (@Tropic.Mag.plus q6 q29 q60 _ (@Tropic.Mag.marked q6 q29 q60 q24 _ q53
                                                                  (@Tropic.Mag.rightMark q6 q60 _ q24 q61)) _ (@Tropic.Mag.weak q6 q29 q60 q44 q24 _ (Tropic.spot_intro q6 q29 6 q24 17 rfl rfl) _ _ q53 (Tropic.Step.cost_lb q6 q24)
                                                                  (Tropic.Step.cmp_z _ _ _ _ q52) (@Tropic.Mag.twoMark q6 q60)))
                                                                have q68 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q29 6 q24 17 rfl rfl) q52 q14 _ q67
                                                                  (@Tropic.checked q6 q29 _ 17 rfl rfl)
                                                                have q69 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q26 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                have q70 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q29 9 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 q60 _ q26 (Tropic.Mag.rootMark q6 q60))
                                                                have q71 := @Iff.mp _ (¬Tropic.Cmp q6 q47 q26 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                have q72 := Tropic.spot_intro q6 q29 9 (Tropic.Step.cost q6 q26) 17 rfl rfl
                                                                have q73 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q6 q29 8 q26 17 rfl rfl) _ _ q72 (Tropic.Step.cost_lb q6 q26) (Tropic.Step.cmp_z _ _ _ _ q71)
                                                                  (Tropic.Mag.twoMark q6 q60)
                                                                have q74 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q60 _ q66) _ (Tropic.Mag.plus _ _ _ _ q70 _ q73)
                                                                have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q29 8 q26 17 rfl rfl) q69 q14 _ q74
                                                                  (@Tropic.checked q6 q29 _ 17 rfl rfl)
                                                                have q77 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q7 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                                                have q78 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q61)
                                                                have q79 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q29 11 _ 17 rfl rfl) q78
                                                                have q80 := @Iff.mp _ (¬Tropic.Cmp q6 q47 q7 q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_basic q2))
                                                                have q81 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q6 q29 10 q7 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 11 _ 17 rfl rfl) (Tropic.Step.cost_lb q6 q7)
                                                                  (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q6 q60)
                                                                have q82 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q60 _ q66) _ (Tropic.Mag.plus _ _ _ _ q79 _ q81)
                                                                have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q29 10 q7 17 rfl rfl) q77 q14 _ q82
                                                                  (@Tropic.checked q6 q29 _ 17 rfl rfl)
                                                                have q85 := fun (q59 : Tropic.Cmp q6 q44 q8 q21) => have q64 := (Tropic.Mag.plus _ _ _ _ q63 _ (@Tropic.Mag.plus q6 q29 q60 _ (@Tropic.Mag.weak q6 q29 q60 q44 q21 _
                                                                  (Tropic.spot_intro q6 q29 13 q21 17 rfl rfl) _ _ q31 q40 q43 (@Tropic.Mag.twoMark q6 q60)) _ (@Tropic.Mag.weak q6 q29 q60 q44 q8 _
                                                                  (Tropic.spot_intro q6 q29 1 q8 17 rfl rfl) q21 _ (Tropic.spot_intro q6 q29 13 q21 17 rfl rfl) q59 (@Tropic.Step.cmp_z q6 q7 q8 q9 q10) (@Tropic.Mag.twoMark q6 q60))) :);
                                                                  have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q8 17 rfl rfl) q10 q14 _ q64
                                                                  (@Tropic.checked q6 q29 _ 17 rfl rfl) :); have q76 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q68) q75 :);
                                                                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q76 q83) :)
                                                                have q86 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q29 13 q21 17 rfl rfl) q85
                                                                have q87 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))) q86 2
                                                                have q91 := fun (q57 : ¬Tropic.Cmp q6 q44 q8 q25) => have q88 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q29 7 q25 17 rfl rfl) q57 :);
                                                                  have q89 := (Tropic.Lin.plus _ _ _ _ _ q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q88 :);
                                                                  (Tropic.Lin.finish q6 q29 false q8 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q6 q29 1 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q89) 0
                                                                     (@Tropic.checked q6 q29 _ 17 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q10) :)
                                                                have q92 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q29 7 q25 17 rfl rfl) (Classical.byContradiction q91)
                                                                  (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q6 q48)
                                                                have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 15 _ 17 rfl rfl) q8 _
                                                                  (Tropic.spot_intro q6 q29 1 q8 17 rfl rfl) q3 _ (Tropic.spot_intro q6 q29 4 q3 17 rfl rfl) (@Tropic.Op.subRow q6 q3 q8))) _ (@Tropic.Lin.rzNeg q6 q29 _
                                                                  (@Tropic.Lin.radd q6 q29 q25 _ (Tropic.spot_intro q6 q29 7 q25 17 rfl rfl) q9 _ (Tropic.spot_intro q6 q29 0 q9 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q29 1 q8 17 rfl rfl)
                                                                  (@Tropic.Op.subRow q6 q8 q9)))
                                                                have q97 := fun (q95 : ¬Tropic.Good q6 true false q9) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q95)
                                                                have q98 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q6 q29 0 q9 17 rfl rfl) (Classical.byContradiction q97)
                                                                have q99 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q94) (Tropic.Pack.spot (Nat.pow 17 0)) q98
                                                                have q108 := fun (q106 : Tropic.Good q6 true true q25) => @Iff.mp (1 < q8) _ (Tropic.Op.ltNot q6 q9 q8) (@And.left _ _ (@Params.ledge_gaps q2)) (@Iff.mpr _ _
                                                                  (@Tropic.Op.leSub q6 q8 q9) q106)
                                                                have q114 := fun (q111 : Tropic.Good q6 false false q25) => have q112 := (@Iff.mpr _ (Tropic.Good q6 true true q25) (Tropic.Op.leSub q6 q8 q9)
                                                                  (Tropic.Step.of_zero _ _ true q111) :); (@Iff.mp (1 < q8) _ (Tropic.Op.ltNot q6 q9 q8) (And.left (Params.ledge_gaps q2)) q112 :)
                                                                have q118 := @Iff.mp _ (Tropic.Good q6 true true q28) (Tropic.Op.leSub q6 (Slot.t s) q24) (@And.right _ _ (@And.right _ _ hs))
                                                                have q119 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q6 q29 16 q28 17 rfl rfl) q118
                                                                have q123 := fun (q116 : ¬Tropic.Promo q6 true (Slot.t s) q24) => have q117 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 6 q24 17 rfl rfl) q116 :);
                                                                  have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q117 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))) q119 :);
                                                                  have q121 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ _ _ (@Tropic.Lin.radd q6 q29 q28 _ (@Tropic.spot_intro q6 q29 16 q28 17 rfl rfl) q24 _
                                                                  (Tropic.spot_intro q6 q29 6 q24 17 rfl rfl) _ _ (Tropic.spot_intro q6 q29 2 (Slot.t s) 17 rfl rfl) (@Tropic.Op.subRow q6 _ q24))) _ q120 :);
                                                                  (Tropic.Lin.finish q6 q29 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q6 q29 2 (Slot.t s) 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))))) q121 0 (@Tropic.checked q6 q29 _ 17 rfl rfl) (@Iff.mp _ _ q16
                                                                  (Slot.t_pos s)) :)
                                                                have q124 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q123)
                                                                have q125 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q6 q29 2 (Slot.t s) 17 rfl rfl) _ _ (Tropic.spot_intro q6 q29 6 q24 17 rfl rfl) q124 q18
                                                                  (Tropic.Mag.twoMark q6 q48)
                                                                have q128 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q48 _ q66) _ (@Tropic.Mag.plus q6 q29 q48 _ (@Tropic.Mag.marked q6 q29 q48 q26 _ q72
                                                                  (@Tropic.Mag.rightMark q6 q48 _ q26 q49)) _ (@Tropic.Mag.weak q6 q29 q48 q44 q26 _ (Tropic.spot_intro q6 q29 8 q26 17 rfl rfl) _ _ q72 (Tropic.Step.cost_lb q6 q26)
                                                                  (Tropic.Step.cmp_z _ _ _ _ q71) (Tropic.Mag.twoMark q6 q48)))
                                                                have q129 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q29 8 q26 17 rfl rfl) q69 q14 _ q128
                                                                  (@Tropic.checked q6 q29 _ 17 rfl rfl)
                                                                have q130 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q48 _ q66) _ (@Tropic.Mag.plus q6 q29 q48 _ (@Tropic.Mag.marked q6 q29 q48 q7 _
                                                                  (@Tropic.spot_intro q6 q29 11 _ 17 rfl rfl) (@Tropic.Mag.leftMark q6 q48 q7 q24 (Tropic.Mag.leftMark _ _ _ _ q49))) _ (@Tropic.Mag.weak q6 q29 q48 q44 q7 _
                                                                  (Tropic.spot_intro q6 q29 10 q7 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 11 _ 17 rfl rfl) (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q80)
                                                                  (Tropic.Mag.twoMark q6 q48)))
                                                                have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q29 10 q7 17 rfl rfl) q77 q14 _ q130
                                                                  (@Tropic.checked q6 q29 _ 17 rfl rfl)
                                                                have q134 := fun (q1 : ¬Params.Slim q2 q3) => have q103 := (fun (q101 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 q8)) => q1 (@And.intro _ _ (@And.left _ _ hw)
                                                                  (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 q8) (@Tropic.Step.sign_cover q6 _ q101))) :); have q104 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _
                                                                  (@Tropic.spot_intro q6 q29 15 _ 17 rfl rfl) (Classical.byContradiction q103) :); have q110 := (fun (q93 : ¬Tropic.Cmp q6 q44 q25 q3) =>
                                                                  have q100 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 4 q3 17 rfl rfl) q93 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 17 4))) q100 (Tropic.Pack.spot (Nat.pow 17 15)) q104 :); (Tropic.Lin.finish q6 q29 true q25 true (Tropic.Pack.spot (Nat.pow 17 7))
                                                                  (Tropic.spot_intro q6 q29 7 q25 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 17 15)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.spot (Nat.pow 17 0)))
                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.spot (Nat.pow 17 15)))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q105) 0
                                                                  (@Tropic.checked q6 q29 _ 17 rfl rfl) q108 :) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 7 q25 17 rfl rfl) _ _
                                                                  (Tropic.spot_intro q6 q29 4 q3 17 rfl rfl) (Classical.byContradiction q110) q114 (Tropic.Mag.twoMark q6 q48) :); have q126 := (Tropic.Mag.plus _ _ _ _
                                                                  (Tropic.Mag.plus _ _ _ _ q56 _ q92) _ (Tropic.Mag.plus _ _ _ _ q115 _ q125) :); have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _
                                                                  (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) q10 q14 _ (Tropic.Mag.plus _ _ _ _ q55 _ q126) (@Tropic.checked q6 q29 _ 17 rfl rfl) :); have q132 := (Tropic.Mag.joinOut _ _ _ _
                                                                  (Tropic.Mag.joinOut _ _ _ _ q127 q129) q131 :); have q133 := (Tropic.Mag.joinOut _ _ _ _ q132 (@Tropic.Mag.forceOut q6 q29 q48 q47 q9 _
                                                                  (Tropic.spot_intro q6 q29 0 q9 17 rfl rfl) q24 _ (Tropic.spot_intro q6 q29 6 q24 17 rfl rfl) q52 q14 _ (@Tropic.Mag.plus q6 q29 q48 _ (Tropic.Mag.ofUnit _ _ q48 _ q66) _
                                                                  (Tropic.Mag.plus _ _ _ _ q51 _ q54)) (@Tropic.checked q6 q29 _ 17 rfl rfl)) :); (Tropic.Mag.finish _ _ q133 :)
                                                                exact Classical.byContradiction q134)) s.a_pos s.b)))
  rw [u.dim_eye hs hp hx,u.dim_eye hs hp hw]
  exact Sub.dim_mono (Sub.roll_mono _ (u.ey₂_mono hs hp hw hx h))

set_option linter.unusedSectionVars false in
theorem res₂ {t} (ht : t ≤ s) :
    (z.res₂ s t p).image (z.knot₂ U s p) = z.knot₂ U t p := by
  unfold Plates.knot₂
  rw [← Hom.image_comp,z.res₂_ey₂ hs ht hp z.wide_floor.width]

theorem resY {t m} (ht : t ≤ s) (hm : z.Valid m) :
    (z.resY s t p m).image (z.knot U s p m) ≤ z.knot U t p m :=
  (z.pour_res hs ht hp z.zero_seat hm).drip_le (u.res₂ hs hp ht).le

theorem ver₂_short {A} (ha : z.OK A) (small : z.d.Mod (z.ht A)) :
    (z.ver₂ s p A).image (z.knot₂ U s p) ≤ z.knot₂ U s p := by
  have hy : z.Width (z.floorWide + z.ht A) := by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := z.toParams
                                                  let q3 := Params.floorWide q2
                                                  let q4 := Params.ht q2 A
                                                  let q5 := q3 + q4
                                                  have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                  let q9 := Tropic.Step.two q8
                                                  let q10 := Tropic.Step.one q8
                                                  have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q12 := Scale.v (Params.d q2)
                                                  let q13 : (Tropic.Basis q8) := { base := 15, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q3) fun h => q4) (Tropic.fork q8 2 (fun h => q5) fun h =>
                                                                                     Tropic.Op.sub q8 q3 q10)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q10) fun h => Tropic.Op.inv q8 2) (Tropic.fork q8 6 (fun h =>
                                                    Tropic.Step.cost q8 q3) (Tropic.fork q8 7 (fun h => q12) fun h => Tropic.Step.cost q8 q12))) }
                                                  have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q13 0 q3 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 1 q4 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl) (@Eq.refl
                                                    (NSA.Obj.El (fixed ℝ)) q5)
                                                  have q15 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                  have q17 := @Iff.mp _ (¬Tropic.Cmp q8 (Params.slotCap q2) q3 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                  have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (@Tropic.Lin.rzNeg q8 q13 _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 3 _ 15 rfl rfl) q10 _
                                                    (Tropic.spot_intro q8 q13 4 q10 15 rfl rfl) q3 _ (Tropic.spot_intro q8 q13 0 q3 15 rfl rfl) (@Tropic.Op.subRow q8 q3 q10)))
                                                  have q25 := fun (q23 : ¬Tropic.Good q8 true false q10) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q23)
                                                  have q26 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q8 q13 4 q10 15 rfl rfl) (Classical.byContradiction q25)
                                                  have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q22) (Tropic.Pack.spot (Nat.pow 15 4)) q26
                                                  have q31 := fun (q29 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q3 q10)) => @Iff.mp (1 < q3) _ (Tropic.Op.ltNot q8 q10 q3) (@And.left _ _ (@Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                    (@Tropic.Op.leSub q8 q3 q10) (@Tropic.Step.sign_cover q8 _ q29))
                                                  have q32 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q8 q13 3 _ 15 rfl rfl) (Classical.byContradiction q31)
                                                  let q43 := q2.toSettings
                                                  have q44 := @Iff.mp _ (¬Tropic.Cmp q8 q9 (Scale.v q43.G) q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                  have q45 := Tropic.Step.cmp_link q8 (Scale.v q43.sharp) (Scale.v q43.G) q10 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q44)
                                                  have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q13 _ _ (@Tropic.Mag.ofOne q8 q13 _ (Tropic.spot_intro q8 q13 4 q10 15 rfl rfl))) _ (@Tropic.Mag.marked q8 q13 _ q3 _
                                                    (@Tropic.spot_intro q8 q13 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q8 _ q12 q3 (@Tropic.Mag.rootMark q8 _)))
                                                  have q50 := Tropic.spot_intro q8 q13 6 (Tropic.Step.cost q8 q3) 15 rfl rfl
                                                  have q51 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q12 q3)
                                                  have q52 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q8 q13 0 q3 15 rfl rfl) _ _ q50 (Tropic.Step.cost_lb q8 q3) (Tropic.Step.cmp_z _ _ _ _ q17) q51
                                                  have q57 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q12 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                  have q58 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q43.u) q12 q10) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                  have q59 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q8 q13 7 q12 15 rfl rfl) _ _ (@Tropic.spot_intro q8 q13 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q8 q12)
                                                    (Tropic.Step.cmp_z _ _ _ _ q58) q51
                                                  have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q13 _ q12 _ (@Tropic.spot_intro q8 q13 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q8 _ q12 q3 (@Tropic.Mag.rootMark q8 _))) _ q59
                                                  have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q13 _ _ (@Tropic.Mag.ofOne q8 q13 _ (Tropic.spot_intro q8 q13 4 q10 15 rfl rfl))) _ q60
                                                  have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q13 4 q10 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 7 q12 15 rfl rfl) q57 q45 _ q61 (@Tropic.checked q8 q13 _ 15 rfl rfl)
                                                  have q83 := Tropic.spot_intro q8 q13 5 (Tropic.Op.inv q8 2) 15 rfl rfl
                                                  have q84 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                                                  have q85 := Tropic.Lin.rscale _ _ _ _ q83 _ _ (Tropic.spot_intro q8 q13 4 q10 15 rfl rfl) _ _ q84
                                                  have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q13 _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 3 _ 15 rfl rfl) q10 _ (Tropic.spot_intro q8 q13 4 q10 15 rfl rfl) q3 _
                                                    (Tropic.spot_intro q8 q13 0 q3 15 rfl rfl) (@Tropic.Op.subRow q8 q3 q10))) _ (Tropic.Lin.rzNeg _ _ _ q85)
                                                  have q87 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q86
                                                  have q88 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q8 q13 1 q4 15 rfl rfl) (Params.ht_nonneg q2 A)
                                                  have q89 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q87) (Tropic.Pack.spot (Nat.pow 15 1)) q88
                                                  have q92 := fun (q90 : ¬Tropic.Good q8 true false (Tropic.Op.inv q8 2)) => Tropic.Op.scalePos _ _ _ _ q84 (Tropic.Step.sign_cover _ _ q90)
                                                  have q93 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q83 (Classical.byContradiction q92)
                                                  have q94 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q93 2
                                                  have q95 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.Lin.ofGood q8 q13 _ q5 _ _ _ (@Tropic.spot_intro q8 q13 3 _ 15 rfl rfl) (Classical.byContradiction q31)) _ q94
                                                  have q97 := fun (q82 : ¬Tropic.Good q8 true false q5) => Tropic.Lin.finish q8 q13 true q5 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                                    (Tropic.Pack.spot (Nat.pow 15 4)) 1)))))) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2)))
                                                    (Tropic.Lin.plus _ _ _ _ _ q89 _ q95) 0 (@Tropic.checked q8 q13 _ 15 rfl rfl) q82
                                                  have q119 := fun (q1 : ¬Params.Width q2 q5) => have q74 := (fun (q18 : ¬Tropic.Good q8 false false q4) => have q36 := (fun (q34 : Tropic.Good q8 true true q4) =>
                                                    have q35 := (Tropic.Step.sign_zero q8 q4 (Params.ht_nonneg q2 A) q34 :); (q18 q35 :) :); have q38 := (fun (q21 : ¬Tropic.Promo q8 true q4 q5) =>
                                                    have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl) q21 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 15 2))) q28 (Tropic.Pack.spot (Nat.pow 15 3)) q32 :); (Tropic.Lin.finish q8 q13 true q4 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q8 q13 1 q4 15 rfl rfl)
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.spot
                                                    (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q33) 0 (@Tropic.checked q8 q13 _ 15 rfl rfl) q36 :) :); have q40 := (fun (q20 : ¬Tropic.Good q8 true false q5) =>
                                                    Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.sign_cover _ _ q20) :); have q42 := (fun (q19 : Tropic.Cmp q8 q12 q5 q10) => have q41 := (@And.intro (0 ≤ q5)
                                                    (Scale.Mod (Params.d q2) q5) (Classical.byContradiction q40) q19 :); (q1 q41 :) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q13 1 q4 15 rfl rfl) _ _
                                                    (Tropic.spot_intro q8 q13 4 q10 15 rfl rfl) small q18 (Tropic.Mag.rootMark q8 q12) :); have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q38) :); have q64 := (fun
                                                    (q48 : Tropic.Promo q8 true q5 q3) => have q54 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 0 q3 15 rfl rfl)
                                                    (Tropic.Step.promo_cmp _ _ _ _ q48) (Tropic.Step.cmp_link _ q9 _ _ q53 q18) q51 :); have q55 := (Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.plus _ _ _ _ q52 _ q54) :);
                                                    have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q13 4 q10 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl) q42 q45 _ q55
                                                    (@Tropic.checked q8 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q56 q62) :) :); have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                    (Tropic.spot_intro q8 q13 0 q3 15 rfl rfl) q64 :); have q69 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q38) :); have q71 := (fun (q47 : ¬Tropic.Cmp q8 q9 q5 q4) =>
                                                    have q66 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q13 1 q4 15 rfl rfl) q47 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 15 0))) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q13 _ q5 _ q14) _ q67 :);
                                                    (Tropic.Lin.finish q8 q13 true q5 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) q68 0 (@Tropic.checked q8 q13 _ 15 rfl rfl) q69 :) :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _
                                                    (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 1 q4 15 rfl rfl) (Classical.byContradiction q71) (Tropic.Step.cmp_link _ q9 _ _ q53 q18)
                                                    (Tropic.Mag.twoMark q8 q12) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q13 4 q10 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl) q42 q45 _
                                                    (Tropic.Mag.plus _ _ _ _ q46 _ q72) (@Tropic.checked q8 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :) :); have q76 := (fun (q16 : Tropic.Cmp q8 q9 q3 q4) =>
                                                    Tropic.Step.cmp_link _ _ _ _ q16 (Tropic.Step.cmp_z _ _ _ _ q17) (Classical.byContradiction q74) :); have q77 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                    (Tropic.spot_intro q8 q13 1 q4 15 rfl rfl) q76 :); have q81 := (fun (q6 : ¬Tropic.Cmp q8 q9 q3 q5) => have q78 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                    (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl) q6 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q78 :);
                                                    (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q8 _ 0 q3 15 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q79) 0 (@Tropic.checked q8 q13 _ 15 rfl rfl)
                                                    (Tropic.Step.cmp_z _ _ _ _ q17) :) :); have q102 := (fun (q100 : Tropic.Cmp q8 q12 q5 q10) => q1 (@And.intro _ _ (Classical.byContradiction q97) q100) :); have q106 := (fun
                                                    (q99 : Tropic.Promo q8 true q5 q3) => have q103 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q8 q13 _ _ q52 _ (@Tropic.Mag.weak q8 q13 _ q9 q5 _
                                                    (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl) q3 _ (Tropic.spot_intro q8 q13 0 q3 15 rfl rfl) (@Tropic.Step.promo_cmp q8 q5 q3 _ q99) (@Tropic.Step.cmp_link q8 q9 q3 q5
                                                    (Classical.byContradiction q81) (Tropic.Step.cmp_z _ _ _ _ q17)) q51)) :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q13 4 q10 15 rfl rfl) _ _
                                                    (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl) q102 q45 _ q103 (@Tropic.checked q8 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q104 q62) :) :);
                                                    have q107 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q13 0 q3 15 rfl rfl) q106 :); have q109 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81)
                                                    (Tropic.Step.cmp_z _ _ _ _ q17) :); have q111 := (fun (q108 : Tropic.Cmp q8 q9 q5 q4) => Tropic.Step.cmp_link _ _ _ _ q108 q109 (Classical.byContradiction q74) :);
                                                    have q112 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q13 1 q4 15 rfl rfl) q111 :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 15 0))) q107 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q112 :); have q114 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q13 _ q5 _ q14) _ q113 :);
                                                    have q116 := (fun (q98 : ¬Tropic.Good q8 true true q5) => Tropic.Lin.finish q8 q13 true q5 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl)
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) q114 0 (@Tropic.checked q8 q13 _ 15 rfl rfl) q98 :);
                                                    have q117 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q97) (Classical.byContradiction q116) :);
                                                    (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) (Tropic.Step.cmp_z _ _ _ _ q17) q117 :)
                                                  exact Classical.byContradiction q119)
  have i : z.Pass z.floorWide _ A := ⟨z.wide_floor.width,hy,ha,by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := z.toParams
                                                                   let q3 := q2.toSettings
                                                                   let q4 := Scale.v q3.sharp
                                                                   let q5 := Params.floorWide q2 + Params.ht q2 A
                                                                   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                   let q8 := q5 - q5
                                                                   let q9 := max q8 0
                                                                   let q10 := Tropic.Op.sub q7 q9 q8
                                                                   let q11 := Tropic.Step.zero q7
                                                                   let q12 := Tropic.Op.sub q7 q9 q11
                                                                   let q13 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q5) fun h => q10)) (Tropic.fork q7 3
                                                                     (fun h => q9) (Tropic.fork q7 4 (fun h => q12) fun h => q11)) }
                                                                   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q5 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q5 13 rfl rfl)
                                                                     (Tropic.Op.subRow q7 q5 q5)
                                                                   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 2 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 3 q9 13 rfl rfl)
                                                                     (Tropic.Op.subRow q7 q9 q8)
                                                                   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                                                   let q19 := Tropic.Step.one q7
                                                                   let q21 := q3.bar
                                                                   have q22 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q21 q19) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                   have q23 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q21 q19 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q22)
                                                                   have q26 := Tropic.Lin.rzPlus _ _ _ q14 _ (@Tropic.Lin.rzPlus q7 q13 _ (@Tropic.Lin.rzNeg q7 q13 _ q15) _ (@Tropic.Lin.radd q7 q13 q12 _
                                                                     (@Tropic.spot_intro q7 q13 4 q12 13 rfl rfl) q11 _ (@Tropic.spot_intro q7 q13 5 q11 13 rfl rfl) q9 _ (Tropic.spot_intro q7 q13 3 q9 13 rfl rfl)
                                                                     (@Tropic.Op.subRow q7 q9 q11)))
                                                                   have q27 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                                                                   have q28 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q13 5 q11 13 rfl rfl) q27
                                                                   have q37 := fun (q25 : ¬Tropic.Good q7 false false q10) => have q29 := (Tropic.Step.of_zero _ q12 true (Tropic.Op.maxComp q7 q8 q11 q25) :);
                                                                     have q30 := (Tropic.Lin.ofGood q7 q13 true q10 true q12 (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q7 q13 4 q12 13 rfl rfl) q29 :);
                                                                     have q31 := (Tropic.Lin.plus q7 q13 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q30 :);
                                                                     have q32 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q26) _ q31 :); have q35 := (fun (q33 : Tropic.Good q7 true true q10) =>
                                                                     have q34 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxX q7 q8 q11) q33 :); (q25 q34 :) :);
                                                                     (Tropic.Lin.finish q7 q13 true q10 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q7 q13 2 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q32 0
                                                                        (@Tropic.checked q7 q13 _ 13 rfl rfl) q35 :)
                                                                   have q43 := fun (q1 : ¬AlmostLE q4 q5 q5) => have q20 := (fun (q18 : ¬Tropic.Cmp q7 q4 q19 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :);
                                                                     have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23 :); have q39 := (fun (q17 : Tropic.Cmp q7 (Tropic.Step.two q7) q9 q10) =>
                                                                     Tropic.Step.cmp_link _ _ _ _ q17 q24 (Classical.byContradiction q37) :); have q40 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                     (Tropic.spot_intro q7 q13 2 q10 13 rfl rfl) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 13 2))) q40 :); (Tropic.Lin.finish q7 q13 false q9 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                                                                                                 (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q41 0
                                                                                                 (@Tropic.checked q7 q13 _ 13 rfl rfl) q24 :)
                                                                   exact Classical.byContradiction q43)⟩
  unfold Plates.knot₂
  rw [← Hom.image_comp, ← z.ey₂_vy₂ hs hp i,Hom.image_comp]
  exact (Hom.image_mono _ (u.vy₂ hp i)).trans (u.ey₂ hs hp hy)

theorem drip_pour {q m} (hq : z.Seat q) (hm : z.Valid m) :
    drip (z.pour s p q m) (z.knot₂ U s p) = z.knot U s p m := by
  symm
  apply Sub.eq_of_le_of_dim_ge
  · have e := z.pour_more hs hp z.zero_seat hq hm (by (suffices qqq0 : ∀ {q : ℕ}, 0 ≤ q from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          have qq11 := fun (qq1 : ShelfModel.Stage) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1)
                                                            (@Transfer.tr_std qq1 ℕ 0) :); have qq9 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 q qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                            (fixed ℕ) _ q _ qq2 qq4 qq3 :); have qq6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq5 :); have qq8 := (Transfer.finish _ _ qq6 (fun (qq7 : ShelfModel.Sample) =>
                                                            @qqq0 (qq2 qq7)) :); (Transfer.doneBase qq1 _ qq8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq9 :)
                                                          exact Transfer.doneClose _ _ qq11); clear q hq; intro q); exact Nat.zero_le _)
    rw [show ((0:ℕˢ):ℤˢ) = 0 by (suffices qqq0 : @Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass)))) (@OfNat.ofNat Int (nat_lit 0) (@Zero.toOfNat0 Int
                                   (@MulZeroClass.toZero Int (@instMulZeroClassOfSemiring Int Int.instSemiring)))) from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have qq1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                    have qq2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) qq1 (@Transfer.tr_std ShelfModel.Stage.first ℕ 0)
                                    have qq3 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt 0) _ qq2
                                    have qq4 := Transfer.tr_eq _ _ (hnatCast 0) _ _ _ qq3 (@Transfer.tr_std ShelfModel.Stage.first ℤ 0)
                                    exact Transfer.finish _ _ qq4 (fun (qq5 : ShelfModel.Sample) => qqq0))); rfl,sub_zero] at e
    rw [← image_identity (z.knot U s p m)]
    exact e.drip_le (u.ver₂_short hs hp (z.ok_powMat z.q q) (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let qq2 := z.toParams
                                                                 let qq3 := qq2.toSettings
                                                                 let qq4 := qq3.q
                                                                 let qq5 := Params.ht qq2 (Params.powMat qq2 qq4 (hnatCast q))
                                                                 have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let qq7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                                                                 let qq8 := Tropic.Step.two qq7
                                                                 let qq9 := Tropic.Step.one qq7
                                                                 have qq10 := @Iff.mp _ (¬Tropic.Cmp qq7 qq8 (Scale.v qq3.G) qq9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G qq3))
                                                                 have qq11 := Tropic.Step.cmp_link qq7 (Scale.v qq3.sharp) (Scale.v qq3.G) qq9 (@And.right _ _ (@And.right _ _ (@Settings.on_G qq3))) (Tropic.Step.cmp_z _ _ _ _ qq10)
                                                                 let qq12 := Scale.v (Params.d qq2)
                                                                 let qq13 := Tropic.Mag.join qq7 qq12 (Scale.v qq3.u)
                                                                 let qq14 : (Hy ℝ) := hintCast (hnatCast q)
                                                                 let qq15 : (Hy ℝ) := hnatCast qq3.n
                                                                 let qq16 := HPrime.log qq4
                                                                 let qq17 := qq14 * qq16
                                                                 have qq18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                 let qq19 := Tropic.Op.inv qq7 2
                                                                 let qq20 : (Tropic.Basis qq7) := { base := 19, env := Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq9) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq14))
                                                                                                      (Tropic.fork qq7 4 (Tropic.fork qq7 3 (fun h => Tropic.Op.inv qq7 qq15) fun h => qq14 / qq15) (Tropic.fork qq7 5 (fun h => qq16) fun h =>
                                                                                                      qq17))) (Tropic.fork qq7 9 (Tropic.fork qq7 7 (fun h => qq17 / qq15) (Tropic.fork qq7 8 (fun h => qq12) fun h =>
                                                                   Tropic.Step.cost qq7 qq12)) (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => Tropic.Op.sub qq7 qq5 (qq17 / qq15)) fun h => 1 / 2) (Tropic.fork qq7 12 (fun h => qq19)
                                                                   fun h => Tropic.Op.sub qq7 (1 / 2) qq16))) }
                                                                 have qq21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq7 qq20 0 qq9 19 rfl rfl)
                                                                 have qq22 := Tropic.Mag.ofUnit _ _ qq13 _ (Tropic.Mag.negUnit _ _ _ qq21)
                                                                 have qq26 := Tropic.spot_intro qq7 qq20 10 (Tropic.Op.sub qq7 qq5 (qq17 / qq15)) 19 rfl rfl
                                                                 have qq27 := @Iff.mp (qq5 ≤ Params.fare qq2 qq4 (hnatCast q)) (Tropic.Good qq7 true true (Tropic.Op.sub qq7 qq5 (qq17 / qq15))) (@Tropic.Op.leSub qq7 qq5 _)
                                                                   (Params.ht_powMat qq2 qq4 q)
                                                                 have qq39 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v qq3.sharp) qq15 (hnatCast qq3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds qq3))
                                                                 have qq41 := fun (qq38 : Tropic.Good qq7 false false (Tropic.Op.inv qq7 qq15)) => have qq40 := (Iff.mp (@Tropic.Step.inv_good qq7 qq15 _ rfl _ _) qq38 :);
                                                                   (Tropic.Step.cmp_z _ _ _ _ qq39 qq40 :)
                                                                 have qq51 := Tropic.Op.impApp _ _ (Settings.on_p qq3 qq4) (Settings.q_mem qq3)
                                                                 have qq53 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow qq7 qq9 2) (Tropic.Op.oneRow qq7)
                                                                 have qq54 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq7 qq20 11 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 12 qq19 19 rfl rfl) _ _ qq53
                                                                 have qq55 := Tropic.Lin.rzPlus _ _ _ qq54 _ (@Tropic.Lin.radd qq7 qq20 _ _ (@Tropic.spot_intro qq7 qq20 13 _ 19 rfl rfl) qq16 _
                                                                   (Tropic.spot_intro qq7 qq20 5 qq16 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 11 (1 / 2) 19 rfl rfl) (@Tropic.Op.subRow qq7 _ qq16))
                                                                 have qq57 := Tropic.spot_intro qq7 qq20 13 (Tropic.Op.sub qq7 (1 / 2) qq16) 19 rfl rfl
                                                                 have qq58 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 (1 / 2) qq16)) (Tropic.Op.leSub qq7 (1 / 2) qq16) (@And.left _ _ (@HPrime.log_bounds qq4))
                                                                 have qq61 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow qq7 2)
                                                                 have qq63 := fun (qq52 : ¬Tropic.Promo qq7 true qq19 qq16) => have qq56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq20 5 qq16 19 rfl rfl) qq52 :);
                                                                   have qq59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) qq56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))
                                                                   (Tropic.Lin.ofGood _ _ _ qq19 _ _ _ qq57 qq58) :); have qq60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq19 _ qq55) _ qq59 :);
                                                                   (Tropic.Lin.finish qq7 qq20 true qq19 true (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.spot_intro qq7 qq20 12 qq19 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 12)) 1))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) qq60 0 (@Tropic.checked qq7 qq20 _ 19 rfl rfl)
                                                                      (Tropic.Op.scalePos _ _ _ _ qq61) :)
                                                                 have qq64 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq63)
                                                                 have qq67 := fun (qq65 : Tropic.Good qq7 false false qq19) => Tropic.Op.scalePos _ _ _ _ qq61 (Tropic.Step.of_zero _ _ true qq65)
                                                                 have qq68 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq20 5 qq16 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 0 qq9 19 rfl rfl) qq51
                                                                   (Tropic.Step.cmp_link _ qq8 _ _ qq64 qq67) (@Tropic.Mag.rightMark qq7 qq13 qq12 _ (@Tropic.Mag.rootMark qq7 qq13))
                                                                 have qq71 := Tropic.checked qq7 qq20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 19 1)))))))) 19 rfl rfl
                                                                 have qq73 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq7 qq20 9 _ 19 rfl rfl) (@Tropic.Mag.leftMark qq7 qq13 qq12 _ (@Tropic.Mag.rootMark qq7 qq13))
                                                                 have qq74 := @Iff.mp _ (¬Tropic.Cmp qq7 (Params.floorWide qq2) qq12 qq9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide qq2)))
                                                                 have qq75 := Tropic.Mag.weak _ _ _ qq8 _ _ (Tropic.spot_intro qq7 qq20 8 qq12 19 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 9 _ 19 rfl rfl) (Tropic.Step.cost_lb qq7 qq12)
                                                                   (Tropic.Step.cmp_z _ _ _ _ qq74) (Tropic.Mag.twoMark qq7 qq13)
                                                                 have qq76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq13 _ qq21) _ (Tropic.Mag.plus _ _ _ _ qq73 _ qq75)
                                                                 have qq77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq20 0 qq9 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 8 qq12 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                   (@And.left _ _ (@Params.gaps_d qq2))) qq11 _ qq76 (@Tropic.checked qq7 qq20 _ 19 rfl rfl)
                                                                 have qq79 := fun (qq1 : ¬Scale.Mod (Params.d qq2) qq5) => have qq32 := (fun (qq30 : Tropic.Good qq7 true true qq5) => have qq31 := (Tropic.Step.sign_zero qq7 qq5
                                                                   (@Params.ht_nonneg qq2 _) qq30 :); (Tropic.Step.cmp_z qq7 qq12 qq5 qq9 qq1 qq31 :) :); have qq34 := (fun (qq24 : ¬Tropic.Promo qq7 true qq5 (qq17 / qq15)) =>
                                                                   have qq25 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro qq7 qq20 7 _ 19 rfl rfl) qq24 :); have qq28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 19 7))) qq25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ qq5 _ _ _ qq26 qq27) :);
                                                                   have qq29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq20 _ qq5 _ (@Tropic.Lin.radd qq7 qq20 _ _ (@Tropic.spot_intro qq7 qq20 10 _ 19 rfl rfl) _ _
                                                                   (@Tropic.spot_intro qq7 qq20 7 _ 19 rfl rfl) qq5 _ (Tropic.spot_intro qq7 qq20 1 qq5 19 rfl rfl) (@Tropic.Op.subRow qq7 qq5 _))) _ qq28 :);
                                                                   (Tropic.Lin.finish qq7 qq20 true qq5 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro qq7 qq20 1 qq5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) qq29 0 (@Tropic.checked qq7 qq20 _ 19 rfl rfl) qq32 :) :);
                                                                   have qq35 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq34) :); have qq37 := (fun (qq23 : Tropic.Good qq7 false false qq14) =>
                                                                   Tropic.Step.cmp_link _ qq8 _ _ qq35 (Tropic.Step.cmp_z qq7 qq12 qq5 qq9 qq1) (@Tropic.Step.prod_left qq7 qq17 _ _ (@Tropic.Op.divRow qq7 qq17 qq15)
                                                                   (@Tropic.Step.prod_left qq7 qq14 qq16 qq17 rfl qq23)) :); have qq42 := (Tropic.Step.prod_nz qq7 qq14 (Tropic.Op.inv qq7 qq15) (qq14 / qq15)
                                                                   (Tropic.Op.divRow qq7 qq14 qq15) qq37 qq41 :); have qq43 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq7 qq20 2 qq14 19 rfl rfl) _ _
                                                                   (@Tropic.spot_intro qq7 qq20 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 4 _ 19 rfl rfl) (Tropic.Op.divRow qq7 qq14 qq15) qq42 :);
                                                                   have qq44 := (Tropic.Mag.ofUnit _ _ qq13 _ (Tropic.Mag.negUnit _ _ _ qq43) :); have qq45 := (Tropic.Mag.plus _ _ _ _ qq44 _ (@Tropic.Mag.weak qq7 qq20 qq13 qq12 _ _
                                                                   (@Tropic.spot_intro qq7 qq20 4 _ 19 rfl rfl) qq9 _ (Tropic.spot_intro qq7 qq20 0 qq9 19 rfl rfl) hq qq42 (@Tropic.Mag.leftMark qq7 qq13 qq12 _
                                                                   (@Tropic.Mag.rootMark qq7 qq13))) :); have qq48 := (fun (qq46 : Tropic.Good qq7 false false qq17) => Tropic.Step.cmp_link _ qq8 _ _ qq35
                                                                   (Tropic.Step.cmp_z qq7 qq12 qq5 qq9 qq1) (@Tropic.Step.prod_left qq7 qq17 _ _ (@Tropic.Op.divRow qq7 qq17 qq15) qq46) :); have qq49 := (Tropic.Mag.ofMul _ _ _ _
                                                                   (Tropic.spot_intro qq7 qq20 2 qq14 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 5 qq16 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 6 qq17 19 rfl rfl) rfl qq48 :);
                                                                   have qq50 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq13 _ qq49) _ (@Tropic.Mag.ofUnit qq7 qq20 qq13 _ (@Tropic.Mag.ofMul qq7 qq20 qq17 _
                                                                   (Tropic.spot_intro qq7 qq20 6 qq17 19 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 7 _ 19 rfl rfl)
                                                                   (@Tropic.Op.divRow qq7 qq17 qq15) (@Tropic.Step.cmp_link qq7 qq8 qq5 _ qq35 (Tropic.Step.cmp_z qq7 qq12 qq5 qq9 qq1)))) :); have qq69 := (Tropic.Mag.plus _ _ _ _ qq68 _
                                                                   (@Tropic.Mag.weak qq7 qq20 qq13 qq8 qq5 _ (Tropic.spot_intro qq7 qq20 1 qq5 19 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 7 _ 19 rfl rfl) qq35
                                                                   (Tropic.Step.cmp_z qq7 qq12 qq5 qq9 qq1) (@Tropic.Mag.twoMark qq7 qq13)) :); have qq70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq22 _ qq45) _
                                                                   (Tropic.Mag.plus _ _ _ _ qq50 _ qq69) :); have qq72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq20 0 qq9 19 rfl rfl) _ _
                                                                   (Tropic.spot_intro qq7 qq20 1 qq5 19 rfl rfl) qq1 qq11 _ qq70 qq71 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq72 qq77) :)
                                                                 exact Classical.byContradiction qq79)))
  · rw [((z.wrap_pour hs hp hq m).free_drip (z.free_Y₂_mass hs hp) (u.free_knot₂ hs hp)).dim,
      (u.free_knot hs hp m).dim]

end Sync
end OAI.NumberTheory.RankCircuits.Square
