-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Metric.Aff
public import OAI.NumberTheory.ShaAV.Seed.Trap.Graph

/-!
# Frames adapted to nonarchimedean absolute values

At each point we fix the representative with a maximal coordinate made 1.
Our choice of maximal coordinate depends only on the set of such coordinates.
Thus it is consistent on any ball of radius less than 1 (chordal), and in
particular frame distances agree with chordal distances.
-/

public section

noncomputable section
namespace SAV.Trap

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

variable (X : PV) (w : World) (x : X)

private def index : X.ι :=
  (X.exists_peak w x).choose

private lemma peak : X.Peak w x (index X w x) :=
  (X.exists_peak w x).choose_spec

private lemma index_eq {x y : X} (h : X.Peak w x = X.Peak w y) :
    index X w x = index X w y := by
  unfold index
  congr!

/-- Distinguished primitive representative. -/
def frame : X.ι → ℂ := X.aff x (index X w x)

lemma frame_sup : w.sup (frame X w x) = 1 :=
  (peak X w x).sup_aff

lemma frame_le (i : X.ι) : w.v (frame X w x i) ≤ 1 :=
  (peak X w x).aff_le i

lemma frame_rep : Represents X x (frame X w x) :=
  ⟨_, inv_ne_zero (peak X w x).ne, X.aff_eq_inv_smul ..⟩

lemma frame_mem {K : Amb} (h : X.Rat K x) (i : X.ι) : frame X w x i ∈ K :=
  div_mem (h _) (h _)

lemma frame_conj {g : ℂ ≃+* ℂ} (hg : X.Stable g) :
    Represents X (X.act g x) (g ∘ frame X w x) := by
  obtain ⟨c, hc, he⟩ := frame_rep X w x
  exact ⟨g c, (map_ne_zero g).mpr hc, funext fun i => by
    simp only [he, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, hg.coord_act]⟩

variable [Mist.Ultra w.v]

lemma chord_le_frame (y : X) {u : X.ι → ℂ} (hu : Represents X y u) :
    X.chord w x y ≤ w.sup (u - frame X w x) := by
  rw [w.sup_sub_comm, ← mul_one (X.chord ..), ← frame_sup X w x]
  obtain ⟨a, -, ha⟩ := frame_rep X w x
  obtain ⟨b, -, rfl⟩ := hu
  simpa only [ha, w.loss_ultra, one_mul] using X.chord_le_sub w x y a b

private lemma index_eq_near {x y : X} (h : X.chord w x y < 1) :
    index X w x = index X w y :=
  index_eq X w (funext fun _ => propext
    ⟨fun px => px.of_chord_lt_one h, fun py => py.of_chord_lt_one (by rwa [X.chord_comm])⟩)

lemma frame_dist (y : X) :
    w.sup (frame X w x - frame X w y) = X.chord w x y := by
  refine le_antisymm ?_ (by rw [w.sup_sub_comm]; exact chord_le_frame X w x y (frame_rep ..))
  rcases lt_or_ge (X.chord w x y) 1 with h | h
  · rw [frame, frame, ← index_eq_near X w h]
    exact (peak X w x).aff_sub_le ((peak X w x).of_chord_lt_one h)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := World.sup w (frame X w x - frame X w y)
     let q3 := PV.chord X w x y
     have q4 := Mist.Rule.eq_log _ (Tropic.Step.one Mist.kit) (frame_sup X w x)
     let q5 := World.sup w (frame X w x)
     let q6 := World.sup w (frame X w y)
     let q7 : ℝ := Tropic.Op.sup Mist.kit q5 q6
     let q8 := Real.log q7
     let q9 : ℝ := Tropic.Op.sub Mist.kit q8 (Real.log q6)
     let q10 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
     let q11 : (Tropic.Basis Mist.kit) := { base := 19, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h =>
                                              Real.log q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit q8 (Real.log q5)) fun h => q8))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => q9) (Tropic.fork Mist.kit 6
       (fun h => q10) fun h => Real.log q3)) (Tropic.fork Mist.kit 8 (fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
       (Real.log q2) q8))) }
     have q12 := Tropic.spot_intro Mist.kit q11 0 (Real.log q5) 19 rfl rfl
     have q13 := Tropic.spot_intro Mist.kit q11 1 (Real.log (Tropic.Step.one Mist.kit)) 19 rfl rfl
     have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q12 _ _ q13 q4)
     have q15 := Tropic.spot_intro Mist.kit q11 2 (Real.log q6) 19 rfl rfl
     have q16 := Mist.Rule.eq_log _ (Tropic.Step.one Mist.kit) (frame_sup X w y)
     have q17 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.req _ _ _ _ q15 _ _ q13 q16)
     have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 3 _ 19 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro Mist.kit q11 4 q8 19 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q5))
     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q11 5 q9 19 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro Mist.kit q11 4 q8 19 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q6))
     have q20 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q19)
     have q21 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)
     have q23 := Tropic.spot_intro Mist.kit q11 7 (Real.log q3) 19 rfl rfl
     have q24 := Tropic.spot_intro Mist.kit q11 8 (Real.log q2) 19 rfl rfl
     have q25 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
     have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q11 6 q10 19 rfl rfl) _ _ q23 _ _ q24 q25
     have q27 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q15 _ _ q13 q16)
     have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ q27
     have q29 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q3)
     have q30 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 9 _ 19 rfl rfl) _ _ q23 _ _ q13 q29
     have q31 := Tropic.spot_intro Mist.kit q11 10 (Tropic.Op.sub Mist.kit (Real.log q2) q8) 19 rfl rfl
     have q32 := Tropic.Lin.radd _ _ _ _ q31 _ _ (Tropic.spot_intro Mist.kit q11 4 q8 19 rfl rfl) _ _ q24 (Tropic.Op.subRow Mist.kit (Real.log q2) q8)
     have q33 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q32)
     have q34 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q33)
     have q35 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q3
     have q36 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q3)) q35 h
     have q37 := Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) q3 false q36 (Tropic.Step.pos_one Mist.kit)
     have q38 := Tropic.Lin.ofGood _ _ true q10 true _ _ (@Tropic.spot_intro _ q11 9 _ 19 rfl rfl) q37
     have q39 := Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q38
     have q44 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q7)) (Tropic.Op.leSub Mist.kit q2 q7) (@And.left _ _ (@World.sup_sub_ultra' w _ (@Finite.of_fintype _ _) qi1 _ _))
     have q54 := fun (q52 : Tropic.Good Mist.kit true true q3) => have q53 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q3 true q36 q52 :); (Tropic.Step.pos_one _ q53 :)
     have q65 := fun (q1 : ¬q2 ≤ q3) => have q43 := (fun (q41 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => have q42 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3))
       (Tropic.Op.leSub Mist.kit q2 q3) q41 :); (q1 q42 :) :); have q46 := (fun (q40 : Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_pn q2 q3 false q43 (PV.chord_nonneg X w x y) (Mist.Rule.bridge_nn q2 q7 true q44 q40) :);
       have q49 := (Mist.Rule.bridge_pn q2 q3 false q43 (PV.chord_nonneg X w x y) :); have q50 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q31 (Mist.Rule.bridge_lr q2 q7 false q44 q49) :); have q56 := (fun
       (q22 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q5)) => have q47 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q5 q6 q22) :); have q48 := (Tropic.Lin.ofGood _ _ true q10 true _ _
       (Tropic.spot_intro Mist.kit q11 5 q9 19 rfl rfl) (Mist.Rule.bridge_lr q7 q6 false q47 q46) :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q48 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 10))) q50 :); (Tropic.Lin.finish Mist.kit q11 true q10 true (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro Mist.kit q11 6 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q51) 0 (@Tropic.checked _ q11 _ 19 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q43 q54) :) :);
       have q57 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q56) :); have q58 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q8 (Real.log q5)) true q57 :); have q59 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
       (@Tropic.spot_intro _ q11 3 _ 19 rfl rfl) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q59 :); have q63 := (fun (q61 : Tropic.Good Mist.kit true true q9) =>
       Tropic.Lin.finish Mist.kit q11 true q10 true (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro Mist.kit q11 6 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (@Tropic.Lin.plus _ q11 _ q10 _ q39 _ (@Tropic.Lin.plus _ q11 _ q10 _ (@Tropic.Lin.ofGood _ q11 _ q10 _ q9 _ (Tropic.spot_intro Mist.kit q11 5 q9 19 rfl rfl) q61) _ q50)) 0
       (@Tropic.checked _ q11 _ 19 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q43 q54) :); (Tropic.Lin.finish Mist.kit q11 true q9 true (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.spot_intro _ _ 5 _ 19 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 19 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 2)))
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) q60 0
                                                                                            (@Tropic.checked _ q11 _ 19 rfl rfl) q63 :)
     exact Classical.byContradiction q65)

lemma tri {ι : Type*} [Finite ι] {δ : ℝ} {u v z : ι → ℂ}
    (h : w.sup (u - v) < δ) (k : w.sup (v - z) < δ) : w.sup (u - z) < δ := by
  rw [← sub_add_sub_cancel u v z]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := World.sup w (u - v + (v - z))
   let q3 := World.sup w (u - v)
   let q4 : ℝ := Tropic.Op.sub Mist.kit (Real.log δ) (Real.log q3)
   let q5 := World.sup w (v - z)
   let q6 : ℝ := Tropic.Op.sup Mist.kit q3 q5
   let q7 : ℝ := Tropic.Op.sub Mist.kit (Real.log δ) (Real.log q5)
   let q8 : (Tropic.Basis Mist.kit) := { base := 17, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log δ) (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                           (fun h => Real.log δ) (Tropic.fork Mist.kit 3 (fun h => q4) fun h => Real.log q3))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3))
     (Tropic.fork Mist.kit 6 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6))) (Tropic.fork Mist.kit 8 (fun h => q7) (Tropic.fork Mist.kit 9 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit
     (Real.log q6) (Real.log q5)))) }
   have q9 := Tropic.spot_intro Mist.kit q8 0 (Tropic.Op.sub Mist.kit (Real.log δ) (Real.log q2)) 17 rfl rfl
   have q10 := Tropic.spot_intro Mist.kit q8 1 (Real.log q2) 17 rfl rfl
   have q11 := Tropic.spot_intro Mist.kit q8 2 (Real.log δ) 17 rfl rfl
   have q12 := Tropic.Op.subRow Mist.kit (Real.log δ) (Real.log q2)
   have q13 := Tropic.spot_intro Mist.kit q8 4 (Real.log q3) 17 rfl rfl
   have q14 := Tropic.Op.subRow Mist.kit (Real.log δ) (Real.log q3)
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 3 q4 17 rfl rfl) _ _ q13 _ _ q11 q14
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q12) _ (Tropic.Lin.rzNeg _ _ _ q15)
   have q17 := Tropic.spot_intro Mist.kit q8 5 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)) 17 rfl rfl
   have q18 := Tropic.spot_intro Mist.kit q8 6 (Real.log q6) 17 rfl rfl
   have q19 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q3)
   have q20 := Tropic.spot_intro Mist.kit q8 7 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)) 17 rfl rfl
   have q21 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q6)
   have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q13 _ _ q18 q19) _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q18 _ _ q10 q21)
   have q23 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q22)
   have q29 := fun (q27 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit δ q5)) => have q28 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit δ q5)) (Tropic.Op.leSub Mist.kit δ q5) q27 :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q5 δ) k q28 :)
   have q30 := Mist.Rule.bridge_pn δ q5 false q29 (@World.sup_nonneg w _ qi2 (v - z))
   have q34 := Tropic.spot_intro Mist.kit q8 9 (Real.log q5) 17 rfl rfl
   have q35 := Tropic.Op.subRow Mist.kit (Real.log δ) (Real.log q5)
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 8 q7 17 rfl rfl) _ _ q34 _ _ q11 q35
   have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q12) _ (Tropic.Lin.rzNeg _ _ _ q36)
   have q38 := Tropic.spot_intro Mist.kit q8 10 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q5)) 17 rfl rfl
   have q39 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q5)
   have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q38 _ _ q34 _ _ q18 q39) _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q18 _ _ q10 q21)
   have q41 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q40)
   have q49 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.leSub Mist.kit q2 q6) (@And.left _ _ (@World.sup_add_ultra' w ι qi2 qi1 _ _))
   have q65 := fun (q63 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit δ q3)) => have q64 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit δ q3)) (Tropic.Op.leSub Mist.kit δ q3) q63 :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q3 δ) h q64 :)
   have q72 := fun (q1 : ¬q2 < δ) => have q25 := (fun (q24 : ¬Tropic.Op.le Mist.kit δ q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 δ) q24) :); have q26 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit δ q2))
     (Tropic.Op.leSub Mist.kit δ q2) (Classical.byContradiction q25) :); have q31 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q9 (Mist.Rule.bridge_lr δ q2 false q26 q30) :); have q32 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 0))) q31 :); have q42 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q9 (Mist.Rule.bridge_lr δ q2 false q26 q30) :); have q43 := (Tropic.Lin.plus _ _ _ _ _ q41 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 0))) q42 :); have q48 := (fun (q46 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_pn δ q5 false q29 (@World.sup_nonneg w _ qi2 (v - z)) (Mist.Rule.bridge_nn δ q2 true q26 q46) :);
     have q50 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q20 (Mist.Rule.bridge_lr q2 q6 false q49 q48) :); have q58 := (fun (q33 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q6 q3)) => have q44 := (Mist.Rule.bridge_eq _ _
     (Tropic.Op.maxComp Mist.kit q3 q5 q33) :); have q45 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q5)) true q44 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 10))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q38 q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q50 :); have q53 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q3 q5 q33) :); have q56 := (fun
     (q52 : Tropic.Good Mist.kit true true q5) => have q54 := (Mist.Rule.bridge_nn q2 q6 true q49 (Mist.Rule.bridge_nn q6 q5 true q53 q52) :); (Mist.Rule.bridge_pn δ q5 false q29 (@World.sup_nonneg w _ qi2 (v - z))
     (Mist.Rule.bridge_nn δ q2 true q26 q54) :) :); (Tropic.Lin.finish Mist.kit q8 true q7 true (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro Mist.kit q8 8 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot
     (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q51) 0
     (@Tropic.checked _ q8 _ 17 rfl rfl) (Mist.Rule.bridge_s δ q5 false q29 q56) :) :); have q59 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q58) :); have q60 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q6)
     (Real.log q3)) true q59 :); have q61 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q20 (Mist.Rule.bridge_lr q2 q6 false q49 q48) :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))
     (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q17 q60) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q61 :); have q67 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q58) :); have q70 := (fun
     (q66 : Tropic.Good Mist.kit true true q3) => have q68 := (Mist.Rule.bridge_nn q2 q6 true q49 (Mist.Rule.bridge_nn q6 q3 true q67 q66) :); (Mist.Rule.bridge_pn δ q5 false q29 (@World.sup_nonneg w _ qi2 (v - z))
     (Mist.Rule.bridge_nn δ q2 true q26 q68) :) :); (Tropic.Lin.finish Mist.kit q8 true q4 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro _ _ 3 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))
                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))))
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))
                                                       (Tropic.Lin.plus _ _ _ _ _ q32 _ q62) 0 (@Tropic.checked _ q8 _ 17 rfl rfl) (Mist.Rule.bridge_s δ q3 false q65 q70) :)
   exact Classical.byContradiction q72)

lemma frame_transfer {y : X} {φ : ℂ → ℂ} {r : ℝ} {u : X.ι → ℂ} (hr : r ≤ 1)
    (one : φ 1 = 1) (h : w.sup (φ ∘ frame X w x - frame X w x) < 1)
    (hu : Represents X y u) (ha : w.sup (φ ∘ frame X w x - u) < r) :
    w.sup (φ ∘ frame X w x - frame X w y) < r := by
  have near := (chord_le_frame X w x y hu).trans_lt
    (tri w (by rw [w.sup_sub_comm]; exact ha.trans_le hr) h)
  refine tri w ha ?_
  let i := index X w y
  have φi : (φ ∘ frame X w x) i = 1 := by
    rw [show i = _ from (index_eq_near X w near).symm, Function.comp_apply]
    exact (congrArg φ (div_self (peak X w x).ne)).trans one
  have eq : u - frame X w y = (u i - 1) • frame X w y := by
    rw [sub_smul, one_smul]
    obtain ⟨c, -, rfl⟩ := hu
    rw [Pi.smul_apply, smul_eq_mul, frame, X.aff_eq_inv_smul, smul_smul,
      mul_inv_cancel_right₀ (peak X w y).ne]
  rw [eq, w.sup_smul, frame_sup, mul_one, ← φi]
  rw [w.sup_sub_comm] at ha
  exact (w.le_sup (u - φ ∘ frame X w x) i).trans_lt ha

end SAV.Trap
