-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heating.Maps
import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Pull
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heating.Vessel

/-!
Pull brief HX cuts to tower lattices. In the band (0, d), for d large,
membership is exactly read from any Near pin.
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC.Heating
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {H : HX G κ} [H.Rolls]
variable {X Y Z : H.Obj} {B : G.R} {D : Stage} {M : D.Motion}
variable {a b c d : ℝ}

namespace Vessel
open Tower Filter

variable (P : Vessel H B M) (h : Bar B X) (k : Bar B Y)
variable {U V : X.Sub}

structure Realizes (U : X.Sub) (d : ℝ) (L : (P.tower h).Lat) : Prop where
  le : L ≤ (P.tower h).tail 0
  mem {z x} : P.Near h 0 d z x → (z ∈ L ↔ x ∈ₕ U)
  sw : left X d ≤ U
  st : HasSt (U.leak (left X d)) (M.unit * (len L - len ((P.tower h).tail d)))

theorem realization (hd : 0 ≤ d) (hu : left X d ≤ U) :
    ∃ L, P.Realizes h U d L := by
  let T := P.tower h
  let e := T.tailIso 0 d
  let W := e.hom.comap (P.cut h 0 d U)
  have test (z : (T.tail 0).sg) x (hzx : P.Near h 0 d z x) :
      (T.tail 0).cls (T.tail d) z ∈ W ↔ x ∈ₕ U := by
    change e ((T.tail 0).cls _ z) ∈ P.cut h 0 d U ↔ _
    rw [show e _ = P.atBand h 0 d x from (T.tailIso_cls 0 d z).trans hzx.choose_spec]
    exact P.at_mem h (by rwa [sub_zero]) _
  have stable : Lat.Stable W := by
    intro s hs v hv
    obtain ⟨z, rfl⟩ := (T.tail 0).cls_surj (T.tail d) v
    obtain ⟨x, hx⟩ := P.near_of_mem h z.property d
    rw [Lat.shiftWin_cls]
    exact (test _ _ (hx.roll hs)).mpr (U.roll_mem _ ((test z x hx).mp hv))
  refine ⟨stable.pull, stable.pull_le, fun {z x} hx => ?_, hu, ?_⟩
  · exact (stable.val_mem_pull ⟨_, hx.mem⟩).trans (test _ x hx)
  have len_eq : len W = len (P.cut h 0 d U) :=
    (Stage.Obj.Hom.len_map_of_injective e.injective W).symm.trans
      (congrArg len (e.hom.map_comap_of_surjective e.surjective _))
  rw [stable.len_pull (T.tail_anti hd), add_sub_cancel_left,
    mul_div_cancel₀ _ M.pos.ne', len_eq]
  simpa using P.st_len h 0 d U

theorem Realizes.le_of_le {L K : (P.tower h).Lat}
    (hL : P.Realizes h U c L) (hK : P.Realizes h V d K) (hle : U ≤ V) : L ≤ K := by
  intro z hz
  obtain ⟨x, hx⟩ := P.near_of_mem h (hL.le hz) (max c d)
  exact (hK.mem (hx.cap (le_max_right ..))).mpr
    (hle ((hL.mem (hx.cap (le_max_left ..))).mp hz))

theorem realized (hu : Brief U) :
    ∃ L, ∀ᶠ d in atTop, P.Realizes h U d L := by
  have ev : ∀ᶠ d in atTop, ∃ L, P.Realizes h U d L := by
    obtain ⟨c, _, hc, le⟩ := hu
    filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop (sts c)] with d hd g
    have hcd : ¬ G.ofReal d ≤ₐ[2] c := ((has_sts hc).lt (HasSt.of_up _)).mp g
    exact P.realization h hd ((X.rollIm_anti (by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := Scale.ofReal G d
                                                  have q3 := @Scale.instIsStrictOrderedRingR G
                                                  let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                                  let q5 := q2 - c
                                                  let q6 := max q5 0
                                                  let q7 := Tropic.Step.zero q4
                                                  let q8 := Tropic.Op.sub q4 c q2
                                                  let q9 := Tropic.Op.sub q4 q6 q5
                                                  let q10 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 q7) fun h => q7) (Tropic.fork q4 2 (fun h => q6)
                                                                                     fun h => q8)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q2) fun h => c) (Tropic.fork q4 6 (fun h => q5) fun h => q9)) }
                                                  have q11 := Tropic.spot_intro q4 q10 0 (Tropic.Op.sub q4 q6 q7) 17 rfl rfl
                                                  have q12 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro q4 q10 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q6 17 rfl rfl) (Tropic.Op.subRow q4 q6 q7)
                                                  have q13 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                  have q14 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q4 q10 1 q7 17 rfl rfl) rfl
                                                  let q16 := Tropic.Step.two q4
                                                  have q17 := Tropic.Lin.radd q4 q10 q8 (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q4 q10 3 q8 17 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 17 4))
                                                    (Tropic.spot_intro q4 q10 4 q2 17 rfl rfl) c (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q4 q10 5 c 17 rfl rfl) (Tropic.Op.subRow q4 c q2)
                                                  have q18 := Tropic.Lin.rzNeg q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 17 5)))) q17
                                                  have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 6 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q10 5 c 17 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q2 17 rfl rfl)
                                                    (Tropic.Op.subRow q4 q2 c)
                                                  have q20 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q19)
                                                  have q21 := Tropic.Lin.rzPlus _ _ _ q20 _ (@Tropic.Lin.rzPlus q4 q10 _ (@Tropic.Lin.radd q4 q10 q9 _ (@Tropic.spot_intro q4 q10 7 q9 17 rfl rfl) q5 _
                                                    (Tropic.spot_intro q4 q10 6 q5 17 rfl rfl) q6 _ (Tropic.spot_intro q4 q10 2 q6 17 rfl rfl) (@Tropic.Op.subRow q4 q6 q5)) _ (Tropic.Lin.rzNeg _ _ _ q12))
                                                  have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q7)
                                                  have q23 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q10 1 q7 17 rfl rfl) q22
                                                  have q24 := Tropic.Lin.plus q4 q10 true q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
                                                    (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot
                                                    (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot
                                                    (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
                                                    (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))))) (Tropic.Lin.ofZero _ _ true q8 _ q21) (Tropic.Pack.spot (Nat.pow 17 1)) q23
                                                  have q26 := Tropic.Lin.ofGood _ _ true q8 false _ _ q11 (Tropic.Op.maxY q4 q5 q7)
                                                  let q40 := Tropic.Step.one q4
                                                  have q41 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  have q43 := fun (q39 : ¬Tropic.Cmp q4 q16 q40 q6) => @Iff.mp _ (¬¬Grow 2 1 q6) (Iff.refl (¬AlmostLE 2 q2 c)) hcd (@Iff.mpr _ _ (@Iff.refl _) q39)
                                                  have q46 := fun (q44 : Tropic.Good q4 false false q40) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q44)
                                                  have q47 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q46
                                                  have q49 := fun (q1 : ¬c ≤ q2) => have q30 := (fun (q29 : Tropic.Good q4 true true q8) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 c q2) q29) :); have q32 := (fun
                                                    (q15 : ¬Tropic.Cmp q4 q16 q8 q9) => have q25 := (Tropic.Lin.ofSmall q4 q10 true q8 true q9 (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.spot_intro q4 q10 7 q9 17 rfl rfl) q15 :);
                                                    have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q25 (Tropic.Pack.spot (Nat.pow 17 0)) q26 :); have q28 := (Tropic.Lin.plus q4 q10 true q8
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))))) (Tropic.Pack.spot (Nat.pow 17 1))) q24 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.spot
                                                    (Nat.pow 17 0))) q27 :); (Tropic.Lin.finish q4 q10 true q8 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q4 q10 3 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 17 2))))))) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.spot (Nat.pow 17 0)))) q28 0
                                                    (@Tropic.checked q4 q10 _ 17 rfl rfl) q30 :) :); have q35 := (fun (q33 : Tropic.Good q4 false false q8) => have q34 := (@Iff.mpr _ (Tropic.Good q4 true true q8) (Tropic.Op.leSub q4 c q2)
                                                    (Tropic.Step.of_zero _ _ true q33) :); (q1 q34 :) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q35 :);
                                                    have q37 := (Tropic.Lin.ofGood _ _ false q6 false _ _ q11 (Tropic.Op.maxComp q4 q5 q7 q36) :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 1)) q14 (Tropic.Pack.spot
                                                    (Nat.pow 17 0)) q37 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 17 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q38) 0 (@Tropic.checked q4 q10 _ 17 rfl rfl) q47 :)
                                                  exact Classical.byContradiction q49))).trans le)
  obtain ⟨_, L, r⟩ := ev.exists
  refine ⟨L, ?_⟩
  filter_upwards [ev] with d e
  obtain ⟨K, s⟩ := e
  rwa [le_antisymm (Realizes.le_of_le P h r s le_rfl) (Realizes.le_of_le P h s r le_rfl)]

open Classical in
def lat (U : X.Sub) : (P.tower h).Lat :=
  if hu : Brief U then (P.realized h hu).choose else 0

theorem spec (hu : Brief U) :
    ∀ᶠ d in atTop, P.Realizes h U d (P.lat h U) := by
  rw [lat, dif_pos hu]
  exact (P.realized h hu).choose_spec

theorem lat_top : P.lat h ⊤ = (P.tower h).tail 0 := by
  obtain ⟨d, r⟩ := (P.spec h brief_top).exists
  refine le_antisymm r.le (fun _ hz => ?_)
  obtain ⟨_, hx⟩ := P.near_of_mem h hz d
  exact (r.mem hx).mpr HX.Obj.Sub.mem_top

theorem lat_inf (hu : Brief U) (hv : Brief V) :
    P.lat h (U ⊓ V) = P.lat h U ⊓ P.lat h V := by
  obtain ⟨d, r, s, t⟩ :=
    ((P.spec h hu).and ((P.spec h hv).and (P.spec h (hu.inf hv)))).exists
  refine le_antisymm (le_inf
    (Realizes.le_of_le P h t r inf_le_left) (Realizes.le_of_le P h t s inf_le_right)) ?_
  rintro z ⟨hz, kz⟩
  obtain ⟨_, hx⟩ := P.near_of_mem h (r.le hz) d
  exact (t.mem hx).mpr (HX.Obj.Sub.mem_inf.mpr ⟨(r.mem hx).mp hz, (s.mem hx).mp kz⟩)

theorem lat_preimage (f : X ⟶ₕ Y) {W : Y.Sub} (hw : Brief W) (z) :
    z ∈ P.lat h (f.preimage W) ↔ z ∈ P.lat h ⊤ ∧ P.map h k f z ∈ P.lat k W := by
  obtain ⟨d, r, s⟩ := ((P.spec h (hw.preimage f)).and (P.spec k hw)).exists
  rw [P.lat_top]
  by_cases hz : z ∈ (P.tower h).tail 0
  · obtain ⟨_, hx⟩ := P.near_of_mem h hz d
    rw [r.mem hx, s.mem (P.near_map h k f hx), and_iff_right hz, HX.Hom.mem_preimage]

  · exact iff_of_false (fun g => hz (r.le g)) (fun g => hz g.1)

theorem lat_image (f : X ⟶ₕ Y) (hu : Brief U) {W : Y.Sub} (hw : Brief W) :
    (P.lat k (f.image U ⊔ W)).sg =
      (P.lat h U).sg.map (P.map h k f).toAdd ⊔ (P.lat k W).sg := by
  obtain ⟨d, r, s, t⟩ := ((P.spec h hu).and ((P.spec k hw).and
    (P.spec k (hw.mono (le_sup_right (a := f.image U)))))).exists
  apply le_antisymm
  · intro z hz
    obtain ⟨y, hy⟩ := P.near_of_mem k (t.le hz) d
    replace hz := (t.mem hy).mp hz
    obtain ⟨y, h1, v, hv, rfl⟩ := HX.Obj.Sub.mem_sup.mp hz
    obtain ⟨x, hx, rfl⟩ := HX.Hom.mem_image.mp h1
    obtain ⟨a, ha⟩ := P.near_pin h 0 d x
    refine AddSubgroup.mem_sup.mpr
      ⟨P.map h k f a, ⟨a, (r.mem ha).mpr hx, rfl⟩, _, ?_, add_sub_cancel ..⟩
    exact (s.mem (hy.sub (P.near_map h k f ha))).mpr (by simpa)
  · refine sup_le ?_ (Realizes.le_of_le P k s t le_sup_right)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, hx⟩ := P.near_of_mem h (r.le hz) d
    exact (t.mem (P.near_map h k f hx)).mpr
      ((show f.image U ≤ f.image U ⊔ W from le_sup_left)
        (f.mem_image_of_mem ((r.mem hx).mp hz)))

theorem lat_sup (hu : Brief U) (hv : Brief V) :
    P.lat h (U ⊔ V) = P.lat h U ⊔ P.lat h V := by
  have hi := P.lat_image h h (HX.Hom.id X) hu hv
  rw [P.map_id, show (HX.Hom.id X).image U = U by ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_rollIm, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]] at hi
  change _ = AddSubgroup.map (AddMonoidHom.id _) _ ⊔ _ at hi
  rw [AddSubgroup.map_id] at hi
  exact Lat.ext fun _ => SetLike.ext_iff.mp hi _

open St in
theorem lat_roll (s : ℝ) (hu : Brief U) (hs : 0 ≤ s) :
    P.lat h (U.roll (G.ofReal s)) = (P.lat h U).down s := by
  have hv : Brief (U.roll (G.ofReal s)) := hu.roll (by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        have q3 := fun (q1 : ¬Grow 2 (Scale.ofReal G s) 1) => q1 (@And.left _ _ (@estimates G s))
                                                        exact Classical.byContradiction q3))
  obtain ⟨d, r, t, le⟩ := ((P.spec h hu).and ((P.spec h hv).and
    ((P.lat h U).down s).lower_ev)).exists
  apply le_antisymm
  · intro z hz
    obtain ⟨x, hx⟩ := P.near_of_mem h (t.le hz) d
    obtain ⟨x, h1, rfl⟩ := HX.Obj.Sub.mem_roll.mp ((t.mem hx).mp hz)
    obtain ⟨y, hy⟩ := P.near_pin h 0 d x
    simpa using ((P.lat h U).down s).add_mem (le (hx.close (hy.roll hs)))
      (Lat.roll_mem_down.mpr ((r.mem hy).mpr h1))
  · intro z hz
    obtain ⟨z, rfl⟩ := ((P.tower h).roll s).surjective z
    rw [Lat.roll_mem_down] at hz
    obtain ⟨_, hx⟩ := P.near_of_mem h (r.le hz) d
    exact (t.mem (hx.roll hs)).mpr (U.roll_mem_roll _ ((r.mem hx).mp hz))

theorem measure (hm : M.unit = 1) (hu : Brief U) (hv : Brief V) :
    HasSt (U.leak V) (gap (P.lat h U) (P.lat h V)) := by
  obtain ⟨d, r, t⟩ := ((P.spec h hu).and (P.spec h (hu.inf hv))).exists
  have hr := r.st.sub t.st
  rw [HX.Obj.Sub.leak, HX.Obj.Sub.leak, inf_eq_right.mpr r.sw,
    inf_eq_right.mpr t.sw, hm, one_mul, one_mul,
    sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at hr
  rw [gap, ← P.lat_inf h hu hv]
  exact hr

include P in
public theorem has_heat (hm : M.unit = 1) :
    Nonempty (Heat H B (fun _ U V => U.leak V) M) := by
  exact ⟨{
    loc _ h := P.tower h
    lat := P.lat
    map := P.map
    map_id := P.map_id
    map_add := P.map_add
    map_comp := P.map_comp
    inf h := P.lat_inf h
    sup h := P.lat_sup h
    roll h := P.lat_roll h
    preimage h k f := P.lat_preimage h k f
    image h k f _ _ hu hv := P.lat_image h k f hu hv
    measure h := P.measure h hm
  }⟩

end OAI.NumberTheory.ShaFiniteness.RC.Heating.Vessel
