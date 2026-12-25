-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heat
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Defs

import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal
import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Has
import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Image
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heating.Lattice
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heating.Center

/-!
# Hot realization exists

Center long bars, recovering arbitrarily deep two-sided windows; then
upgrade (rescale, strictify and complete) by ultralimit along constant
sequences.

Guide (RC and RC.Heating):

* `Realize`: HX objects of bounded dimension, observed at standard-part
  precision, give a Stage. `ExistsCold` handles completeness when
  needed (cold case).
* `Heat`: to go from an HX free bar of depth B (unlimited)
  to a two-sided tower with windows at **real** endpoints a,b,
  with lattice arithmetic agreeing with that of Brief subobjects
  (those determined within bounded depth).
* `Window`, `Center`: build a `Vessel`, realizing each window group
  as the prefix of depth b−a at standard-part precision,
  with the expected formulas for rolling, trimming, cuts and leak.
  The tricky point is realizing a **motion** (so rolls are semilinear).
  Use HX windows around B/2+a to mark the group (via rolling into
  that window), but also allow B/2 to fluctuate by a time t ∈ ℝ.
  This family marks the group in a time-dependent Stage (`Stage.Drift`),
  using cuts and morphisms admissible at all t. A roll map from one
  window to another is then semilinear with respect to time shift:
  at matching physical locations, roll becomes identity on the window.
* `Bars`, `Maps`, `Lattice`: invoke the tower builder, put in
  HX maps and Brief subobjects using the windows. This gives the
  raw Heat (before the upgrade mentioned above), without requiring
  the hot Stage to be Full (complete strict cut rank lattices).
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage Tower Filter
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {H : HX G κ} [H.Rolls] {B : G.R}
variable {C D : Stage} {M : C.Motion} {N : D.Motion}

namespace Heating
open StagePortal.Swing TLink

variable {s : ScoreScale ℕ}
  {P : StagePortal s (fun _ => C) D} (S : P.Swing (fun _ => M) N)

include S in
theorem upgrade [D.Strict] (hc : Heat H B (fun _ U V => U.leak V) M)
    (m : M.unit = 1) (n : N.unit = 1)
    (g : G.R) (r : ℝ) (st : HasSt g r)
    (read : ∀ a, s.Reads (fun _ => a) (r*a)) :
    Nonempty (Heat H B (fun _ U V => g * U.leak V) N) := by
  have fits (T : Tower M) : s.FitsTower (fun _ => T) := (read _).bound
  choose loc link root using fun X h =>
    S.hasTowerRoot (fits (hc.loc X h)) (fun _ => hc.lat h ⊤)
  let lat {X} (h : Bar B X) U := (link X h).lat (fun _ => hc.lat h U)
  let map {X Y} (h : Bar B X) (k : Bar B Y) (f : X ⟶ₕ Y) :=
    (link X h).map (link Y k) (fun _ => hc.map h k f)
  have join {X} h U : (link X h).Join (fun _ => hc.lat h U) (lat h U) := by
    apply Bound.join
    rw [Bound, root]
    obtain ⟨a, ha⟩ := ((hc.lat h U).ev_le_down (hc.lat h ⊤)).exists
    obtain ⟨b, hb⟩ := ((hc.lat h ⊤).ev_down_le (hc.lat h U)).exists
    exact ⟨⟨a, .of_forall (fun _ => ha)⟩, ⟨b, .of_forall (fun _ => hb)⟩⟩
  have maps {X Y} h k (f : X ⟶ₕ Y) :
      (link X h).Maps (link Y k) (fun _ => hc.map h k f) (map h k f) := by
    apply Bounded.maps
    apply bounded_of_sends (join h (f.preimage ⊤)).bound (join k ⊤).bound
    exact .of_forall (fun _ z hz => ((hc.preimage h k f brief_top z).mp hz).2)
  exact ⟨{
    loc := loc
    lat := lat
    map := map
    map_id h := (maps h h _).eq (maps_id _) (.of_forall (fun _ => hc.map_id h))
    map_add h k f g :=
      (maps h k _).eq ((maps h k f).add (maps h k g))
        (.of_forall (fun _ => hc.map_add ..))
    map_comp h k l g f :=
      (maps h l _).eq ((maps k l g).comp (maps h k f))
        (.of_forall (fun _ => hc.map_comp ..))
    inf h U V hu hv := (join h _).eq ((join h U).inf (join h V))
      (.of_forall (fun _ => hc.inf h hu hv))
    sup h U V hu hv := (join h _).eq ((join h U).sup (join h V))
      (.of_forall (fun _ => hc.sup h hu hv))
    roll h U d hu hd := (join h _).eq ((join h U).down d)
      (.of_forall (fun _ => hc.roll h d hu hd))
    image h k f U V hu hv := (maps h k f).image_sup
      (join h U) (join k V) (join k _) (.of_forall (fun _ => hc.image h k f hu hv))
    preimage h k f V hv z := by
      rw [(join h _).eq ((join h ⊤).impose (join k V) (maps h k f))
        (.of_forall (fun _ => Lat.ext (hc.preimage h k f hv)))]
      exact Iff.rfl
    measure h U V hu hv := by
      have e := ((join h U).reads_gap (join h V)).unique (read _)
      rw [m, n, one_mul, one_mul] at e
      rw [e]
      exact st.mul (hc.measure h hu hv)
  }⟩

theorem scale (r : ℝ) (hr : 0 ≤ r) :
    ∃ s : ScoreScale ℕ, s.Free ∧ ∀ a, s.Reads (fun _ => a) (r*a) := by
  obtain ⟨u, _, pos, lim⟩ := exists_seq_strictAnti_tendsto r
  refine ⟨{ ScoreScale.seq (Ultrafilter.of atTop) with
            wt := u
            pos := fun i => hr.trans_lt (pos i) }, Ultrafilter.of_le _, fun a => ?_⟩
  unfold ScoreScale.Reads ScoreScale.total
  simpa [ScoreScale.seq] using
    (lim.mul_const a).mono_left (Ultrafilter.of_le _)

end Heating

set_option maxHeartbeats 4000000 in
/-- Realize long free bars of depth B as two-sided towers, reading
`g * leak` by standard part. -/
public theorem exists_heat [StagePortalTheory] (H : HX G κ) [H.Rolls]
    (X : H.Obj) (B g : G.R) (hB : 0 < B) (h : 1 ≺ B) (hg : 0 < g) (bg : g ≼ 1) :
    ∃ (D : Stage) (_ : D.Full) (_ : D.Bounded) (M : D.Motion),
      M.unit = 1 ∧ Nonempty (Heat H B (fun _ U V => g * U.leak V) M) := by
  have : Nonempty H.Obj := ⟨X⟩
  obtain ⟨C, Q, hQ⟩ := Cold.exists_cover H
  obtain ⟨v⟩ := Heating.vessel Q (B := B) ⟨hB, h⟩
  obtain ⟨hc⟩ := v.has_heat rfl
  have := hQ.bounded
  have : C.drift.Bounded := Drift.bounded
  obtain ⟨s, free, read⟩ := Heating.scale (sts g) (by (suffices q0 : AlmostLE 2 0 g from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          have q1 := @ShadowPart.Sharp.zero _ _ _ (@Scale.instIsStrictOrderedRingR G) _ True.intro
                                                          have q2 := @ShadowPart.Sharp.weaken _ _ _ (@Scale.instIsStrictOrderedRingR G) _ _ _ q1
                                                          have q3 := @has_sts _ _ _ (@Scale.instIsStrictOrderedRingR G) _ _ bg
                                                          have q4 := @HasSt.le _ _ _ (@Scale.instIsStrictOrderedRingR G) _ _ _ _ _ q2 q3
                                                          exact Eq.mpr (_root_.id (propext q4)) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                       have q3 := @Scale.instIsStrictOrderedRingR G
                                                                                                       let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                                                                                       let q5 := 0 - g
                                                                                                       let q6 := max q5 0
                                                                                                       let q7 := Tropic.Step.zero q4
                                                                                                       let q8 := Tropic.Op.sub q4 q6 q5
                                                                                                       let q9 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 q7) (Tropic.fork q4 1
                                                                                                                                         (fun h => q7) fun h => q6)) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4 (fun h => g) fun h =>
                                                                                                         q8)) }
                                                                                                       have q10 := Tropic.spot_intro q4 q9 0 (Tropic.Op.sub q4 q6 q7) 13 rfl rfl
                                                                                                       have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q4 q9 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q6 13 rfl rfl)
                                                                                                         (Tropic.Op.subRow q4 q6 q7)
                                                                                                       have q12 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                                                                       have q13 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q4 q9 1 q7 13 rfl rfl) rfl
                                                                                                       let q15 := Tropic.Step.two q4
                                                                                                       have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 q5 _
                                                                                                         (@Tropic.spot_intro q4 q9 3 q5 13 rfl rfl) g _ (Tropic.spot_intro q4 q9 4 g 13 rfl rfl) q7 _ (Tropic.spot_intro q4 q9 1 q7 13 rfl rfl)
                                                                                                         (@Tropic.Op.subRow q4 q7 g))) _ (@Tropic.Lin.rzPlus q4 q9 _ (@Tropic.Lin.radd q4 q9 q8 _
                                                                                                         (@Tropic.spot_intro q4 q9 5 q8 13 rfl rfl) q5 _ (@Tropic.spot_intro q4 q9 3 q5 13 rfl rfl) q6 _
                                                                                                         (Tropic.spot_intro q4 q9 2 q6 13 rfl rfl) (@Tropic.Op.subRow q4 q6 q5)) _ (Tropic.Lin.rzNeg _ _ _ q11))
                                                                                                       have q18 := Tropic.Lin.ofGood _ _ true g false _ _ q10 (Tropic.Op.maxY q4 q5 q7)
                                                                                                       have q21 := @Iff.mp (0 < g) (¬Tropic.Good q4 true true g) (Tropic.Op.ltNot q4 q7 g) hg
                                                                                                       have q23 := fun (q14 : ¬Tropic.Cmp q4 q15 g q8) => have q17 := (Tropic.Lin.ofSmall q4 q9 true g true q8 (Tropic.Pack.spot (Nat.pow 13 5))
                                                                                                         (Tropic.spot_intro q4 q9 5 q8 13 rfl rfl) q14 :); have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 13 5))) q17 (Tropic.Pack.spot (Nat.pow 13 0)) q18 :); have q20 := (Tropic.Lin.plus q4 q9 true g (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4)))
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                         (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 13 2))))))) (Tropic.Lin.ofZero _ _ true g _ q16) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0))) q19 :);
                                                                                                         (Tropic.Lin.finish q4 q9 true g true (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q4 q9 4 g 13 rfl rfl) (Tropic.Pack.plus
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot
                                                                                                            (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                            (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))
                                                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                                                            (Tropic.Pack.spot (Nat.pow 13 0)))) q20 0 (@Tropic.checked q4 q9 _ 13 rfl rfl) q21 :)
                                                                                                       have q26 := fun (q24 : Tropic.Good q4 false false g) => @Iff.mp (0 < g) (¬Tropic.Good q4 true true g) (Tropic.Op.ltNot q4 q7 g) hg
                                                                                                         (Tropic.Step.of_zero q4 g true q24)
                                                                                                       have q27 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q26
                                                                                                       have q28 := Tropic.Lin.ofGood _ _ false q6 false _ _ q10 (Tropic.Op.maxComp q4 q5 q7 q27)
                                                                                                       have q29 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) q13 (Tropic.Pack.spot (Nat.pow 13 0)) q28
                                                                                                       let q31 := Tropic.Step.one q4
                                                                                                       have q35 := fun (q1 : ¬AlmostLE 2 0 g) => have q32 := (fun (q30 : ¬Tropic.Cmp q4 q15 q31 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :);
                                                                                                         have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_link q4 q15 g q31 bg q26) :);
                                                                                                         (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q29) 0
                                                                                                            (@Tropic.checked q4 q9 _ 13 rfl rfl) q33 :)
                                                                                                       exact Classical.byContradiction q35))
  obtain ⟨D, P, N, bd, st, full, n, ⟨S⟩⟩ :=
    StagePortalTheory.motion s (fun _ => Drift.motion C) 1 one_pos
  exact ⟨D, full free, bd, N, n, Heating.upgrade S hc rfl n g _ (has_sts bg) read⟩

end OAI.NumberTheory.ShaFiniteness.RC
