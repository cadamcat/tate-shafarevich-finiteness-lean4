-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heating.Vessel
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Drift
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heating.Window

/-!
# Heating: center the windows

At each time t, identify the band on (a, b) with the window in the free
bar at the very deep interval (B/2+a+t, B/2+b+t), by rolling. The varying
marks with t define the stage with motion; comparing their time shifts
reduces to ordinary HX functoriality of trim maps between windows.

-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC.Heating
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {H : HX G κ} [H.Rolls]
variable {X Y Z : H.Obj} {B : G.R} {D : Stage} {M : D.Motion}
variable {a b c d : ℝ}

variable {P : Cold H D}

structure Stamp (P : Cold H D) (w : Window X) (d : ℝ) where
  mark : D.Mark (Band X d)
  l : P.Link w.cell ⟨_, mark⟩
  put (x) : l.pin (w.put x) = q X d x
  den : w.den = left X d

variable {w : Window X} {z : Window Y}

def stamp (P : Cold H D) (hx : Bar B X) (hw : w.den = left X d) : Stamp P w d := by
  let f := w.entrance (o := here)
  have ke : Realize.sg (left X d) = f.ker := by
    rw [← hw]
    exact SetLike.ext (fun x => (w.put_zero x).symm)
  let e : Band X d ≃+ w.cell.El here :=
    (QuotientAddGroup.quotientAddEquivOfEq ke).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f w.onto)
  have h : w.cell.dim ≼ 1 := by
    rw [w.cell_dim, hw]
    exact small_prefix hx d
  exact ⟨((P.obj _ h).transport e.symm).mark,
    ⟨h, (P.obj _ h).transportIso e.symm⟩, fun x => e.symm_apply_apply (q X d x), hw⟩

theorem Stamp.sg (S : Stamp P w d) (U) :
    bandCut X d U = (S.l.cut (w.push U)).sg := by
  ext y
  obtain ⟨y, rfl⟩ := S.l.pin.surjective y
  rw [bandCut, AddSubgroup.mem_map, Stage.Obj.Cut.mem_sg, S.l.mem_cut, w.mem_push]
  simp [← S.put]

theorem Stamp.reads (S : Stamp P w d) : Reads S.mark where
  adm U := by rw [S.sg]; exact (S.l.cut (w.push U)).adm
  weight U := by rw [S.sg, ← congrArg U.leak S.den, ← w.push_dim]; exact S.l.st_len (w.push U)
  lifts V hv := by
    obtain ⟨U, e⟩ := S.l.cut_surj ⟨V, hv⟩
    exact ⟨w.pull U, by rw [S.sg, w.push_pull, e]⟩

theorem Stamp.trim {r} (S : Stamp P w d) (T : Stamp P z r)
    (f : X ⟶ₕ Y) (ha : z.a ≤ w.a) (hb : z.b ≤ w.b) (hz : 0 ≤ z.a) :
    ∃ g, Stage.Obj.IsHom (C := D) ⟨_, S.mark⟩ ⟨_, T.mark⟩ g ∧
      ∀ x, g (q X d x) = q Y r ((f x).roll (w.a-z.a)) := by
  obtain ⟨g, h⟩ := w.trim z f ha hb hz
  refine ⟨_, (S.l.map T.l g).isHom, fun x => ?_⟩
  rw [← S.put, S.l.map_pin, h, T.put]

-- Descent through the common-stage construction.
def drifting (m : ℝ → D.Mark (Band X d)) (h : ∀ t, Reads (m t)) :
    D.drift.Mark (Band X d) :=
  ⟨m, fun V hv t s => by
    obtain ⟨U, rfl⟩ := (h t).lifts V (hv t)
    exact ((h t).weight U).unique ((h s).weight U)⟩

theorem reads_drifting (m : ℝ → D.Mark (Band X d)) (h : ∀ t, Reads (m t)) :
    Reads (drifting m h) where
  adm U t := (h t).adm U
  weight U := (h 0).weight U
  lifts V hv := (h 0).lifts V (hv 0)

variable (P) (hB : Deep B)

def center (B : G.R) (s : ℝ) := B / 2 + G.ofReal s
def mid (B : G.R) (X : H.Obj) (a b t : ℝ) : Window X :=
  ⟨center B (a+t), center B (b+t)⟩

theorem center_le (B : G.R) : Monotone (center B) :=
  fun _ _ h => add_le_add_right ((St.cast_le ..).mpr h) _

include hB in
open St in
set_option maxHeartbeats 4000000 in
theorem bounds (s) : 0 ≤ center B s ∧ center B s ≤ B := by
  unfold center
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := B / 2 + Scale.ofReal G s
   have q5 := @Scale.instIsStrictOrderedRingR G
   let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
   have q8 := fun (q4 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
   have q10 := Tropic.Op.flipMul q6 B (Tropic.Op.inv q6 2) (B / 2) (Tropic.Op.divRow q6 B 2)
   have q11 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
   let q12 : (Tropic.Basis q6) := { base := 21, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => B / 2) (Tropic.fork q6 1 (fun h => B) fun h => Scale.ofReal G s)) (Tropic.fork q6 3 (fun h => q3) (Tropic.fork q6 4 (fun h =>
     Tropic.Op.sub q6 q3 B) fun h => Tropic.Step.one q6)) }
   have q13 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q12 0 (B / 2) 21 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 B 21 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q10 q11)
   have q14 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 4 _ 21 rfl rfl) B _ (Tropic.spot_intro q6 q12 1 B 21 rfl rfl) q3 _ (@Tropic.spot_intro q6 q12 3 q3 21 rfl rfl)
     (@Tropic.Op.subRow q6 q3 B))) 2
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (Tropic.spot_intro q6 q12 0 (B / 2) 21 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 2 _ 21 rfl rfl) q3 _
     (@Tropic.spot_intro q6 q12 3 q3 21 rfl rfl) rfl) 2) _ q14
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q15
   have q17 := Tropic.spot_intro q6 q12 2 (Scale.ofReal G s) 21 rfl rfl
   have q22 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (Tropic.spot_intro q6 q12 0 (B / 2) 21 rfl rfl) _ _ q17 q3 _ (@Tropic.spot_intro q6 q12 3 q3 21 rfl rfl) rfl)) 2
   have q23 := Tropic.Lin.ofZero _ _ true B _ (Tropic.Lin.rzPlus _ _ _ q13 _ q22)
   have q25 := Tropic.spot_intro q6 q12 5 (Tropic.Step.one q6) 21 rfl rfl
   let q26 := Tropic.Step.two q6
   have q27 := @Iff.mp _ (¬Tropic.Cmp q6 q26 B (Tropic.Step.one q6)) (Iff.refl (¬Grow 2 B 1)) (Deep.large hB)
   have q31 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))) 21 rfl rfl
   have q33 := fun (q24 : Tropic.Promo q6 false B (Scale.ofReal G s)) => have q28 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q24) (Tropic.Step.cmp_z _ _ _ _ q27) :);
     have q29 := (Tropic.Mag.weak _ _ _ q26 _ _ q17 _ _ q25 (@And.left _ _ (@estimates G s)) q28 (Tropic.Mag.rootMark q6 q26) :); have q30 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q12 1 B 21 rfl rfl) _ _ q17
     (Tropic.Step.promo_cmp _ _ _ _ q24) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.rootMark q6 q26) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q6 q12 1 B 21 rfl rfl) q27 q8 _
     (Tropic.Mag.plus _ _ _ _ q29 _ q30) q31 :); (Tropic.Mag.finish _ _ q32 :)
   have q34 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q33) 2
   have q38 := @Iff.mp (0 < B) (¬Tropic.Good q6 true true B) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) B) (Deep.pos hB)
   have q40 := fun (q21 : ¬Tropic.Promo q6 true B q3) => have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q12 3 q3 21 rfl rfl) q21 :); have q36 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 3))) q35 2 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ q23 _ (Tropic.Lin.plus _ _ _ _ _ q34 _ q36) :);
     (Tropic.Lin.finish q6 q12 true B true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q6 q12 1 B 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 0)) 2)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 2)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) 2))) q37 0
        (@Tropic.checked q6 q12 _ 21 rfl rfl) q38 :)
   have q42 := fun (q20 : ¬Tropic.Good q6 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q40) (Tropic.Step.sign_cover _ _ q20)
   have q55 := fun (q1 : ¬(0 ≤ q3 ∧ q3 ≤ B)) => have q44 := (fun (q19 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 B)) => have q43 := (@And.intro (0 ≤ q3) _ (Classical.byContradiction q42) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 B)
     (@Tropic.Step.sign_cover q6 _ q19)) :); (q1 q43 :) :); have q45 := (Tropic.Lin.ofGood _ _ _ B _ _ _ (@Tropic.spot_intro q6 q12 4 _ 21 rfl rfl) (Classical.byContradiction q44) :); have q46 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 21 4)) q45 2 :); have q49 := (fun (q9 : ¬Tropic.Promo q6 true B (Scale.ofReal G s)) => have q18 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q9) 2 :);
     have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true B _ q16) _ (Tropic.Lin.plus _ _ _ _ _ q18 _ q46) :); (Tropic.Lin.finish q6 q12 true B true (Tropic.Pack.spot (Nat.pow 21 1)) (@Tropic.spot_intro q6 _ 1 B 21 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 1)))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 2))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 4)) 2))) q47 0 (@Tropic.checked q6 q12 _ 21 rfl rfl) q38 :) :); have q50 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49) :);
     have q51 := (Tropic.Step.cmp_link _ q26 _ _ q50 (Tropic.Step.cmp_z _ _ _ _ q27) :); have q52 := (Tropic.Mag.weak _ _ _ q26 _ _ q17 _ _ q25 (And.left (estimates G s)) q51 (Tropic.Mag.rootMark q6 q26) :);
     have q53 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q12 1 B 21 rfl rfl) _ _ q17 q50 (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.rootMark q6 q26) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _
     (Tropic.spot_intro q6 q12 1 B 21 rfl rfl) q27 q8 _ (Tropic.Mag.plus _ _ _ _ q52 _ q53) q31 :); (Tropic.Mag.finish _ _ q54 :)
   exact Classical.byContradiction q55)

theorem center_sub (B : G.R) (s t) :
    center B s - center B t = G.ofReal (s - t) := by
  rw [St.cast_sub]
  exact add_sub_add_left_eq_sub ..

include hB in
theorem middle_den (hx : Bar B X) (a b t : ℝ) : (mid B X a b t).den = left X (b-a) := by
  change (X.rollIm (center B (b+t))).back (center B (a+t)) = _
  rw [back_rollIm hx (bounds hB _).1 (bounds hB _).2, center_sub, add_sub_add_right_eq_sub, left]

def middle (hB : Deep B) (hx : Bar B X) (a b t : ℝ) : Stamp P (mid B X a b t) (b-a) :=
  stamp P hx (middle_den hB hx ..)

include P hB in
public theorem vessel : Nonempty (Vessel H B (Drift.motion D)) := by
  refine ⟨⟨hB, fun h a b => drifting _ (fun t => (middle P hB h a b t).reads),
    fun _ _ _ => reads_drifting .., ?_⟩⟩
  intro X Y h k f s a b c d ha hb
  have step (t) : ∃ g, Stage.Obj.IsHom (C := D)
      ⟨_, (middle P hB h a b (t+s)).mark⟩ ⟨_, (middle P hB k c d t).mark⟩ g ∧
      ∀ x, g (q X (b-a) x) = q Y (d-c) ((f x).roll (G.ofReal (a+s-c))) := by
    have e : (mid B X a b (t+s)).a - (mid B Y c d t).a = G.ofReal (a+s-c) := by
      rw [mid, mid, center_sub]
      congr 1
      abel
    rw [← e]
    apply Stamp.trim
    · exact center_le B (show c+t ≤ a+(t+s) by linarith)
    · exact center_le B (show d+t ≤ b+(t+s) by linarith)
    · exact (bounds hB _).1
  obtain ⟨g, _, e⟩ := step 0
  refine ⟨g, fun t => ?_, e⟩
  obtain ⟨g', hg', e'⟩ := step t
  have eq : g = g' := funext <| (q_surj X (b-a)).forall.mpr (fun x => (e x).trans (e' x).symm)
  exact eq.symm ▸ hg'

end OAI.NumberTheory.ShaFiniteness.RC.Heating
