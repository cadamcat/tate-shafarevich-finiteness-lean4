-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Metric.Input
public import OAI.NumberTheory.ShaAV.Metric.Aff
import OAI.NumberTheory.ShaAV.Metric.Mixed

/-!
# First-order estimates at good places

The group law is given by integral polynomials. On a chordal ball about
the identity the affine displacement is additive up to quadratic error:
to see this, estimate the mixed difference over the rectangle formed
by 0,x in the first argument and 0,y in the second.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.AV.MetricInput

variable {X : AV} [X.Standard] {w : World} [Mist.Ultra w.v]
  (h : X.MetricInput w 1)
include h

omit [Mist.Ultra w.v] in
lemma size_zero : X.size w 0 = 1 := by
  have e := h.dupBounds 0
  rw [mulRatio, X.normer_zero, smul_zero, show (2 : ℤ).natAbs ^ 2 = 4 from rfl] at e
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := PV.size X.toPV w 0
   let q3 := Real.log q2
   let q4 := Tropic.Step.one Mist.kit
   let q5 := Tropic.Op.sub Mist.kit q3 (Real.log q4)
   let q6 := Tropic.Op.inv Mist.kit q4
   let q7 := DFunLike.coe (World.v w) 1
   let q8 := Tropic.Op.add Mist.kit (Real.log q7) q3
   let q9 := Tropic.Op.mul Mist.kit q7 q2
   let q10 := Real.log q9
   let q11 := Tropic.Op.sub Mist.kit q8 q10
   let q12 := Tropic.Op.pow Mist.kit q2 4
   let q13 := Tropic.Op.inv Mist.kit q12
   let q14 := Tropic.Op.add Mist.kit q10 (Real.log q13)
   let q15 := Tropic.Op.div Mist.kit q9 q12
   let q16 := Real.log q15
   let q17 := Tropic.Op.sub Mist.kit q14 q16
   let q18 : (Tropic.Basis Mist.kit) := { base := 45, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q3) fun h =>
                                            Tropic.Op.sub Mist.kit (Real.log q4) q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 6 (fun h => Real.log q7)
                                            fun h => q8))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q11) fun h => q10) (Tropic.fork Mist.kit 10 (fun h => Real.log q12) fun h => Real.log q13))
     (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q14) fun h => q17) (Tropic.fork Mist.kit 14 (fun h => q16) fun h => Tropic.Op.sub Mist.kit (Real.log q6) q16))) }
   have q19 := Tropic.spot_intro Mist.kit q18 1 (Real.log q4) 45 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 0 q5 45 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro Mist.kit q18 2 q3 45 rfl rfl) (Tropic.Op.subRow Mist.kit q3 (Real.log q4))
   have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q18 3 _ 45 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 2 q3 45 rfl rfl) _ _ q19 (Tropic.Op.subRow Mist.kit (Real.log q4) q3)
   have q22 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
   have q23 := Mist.Rule.bridge_lr q4 q2 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q4 q2) (@PV.one_le_size _ w _)) (Tropic.Step.pos_one Mist.kit)
   have q24 := Tropic.Lin.ofGood _ _ true q5 true _ _ (@Tropic.spot_intro _ q18 3 _ 45 rfl rfl) q23
   have q25 := Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) q24
   let q27 := Tropic.Op.sub Mist.kit q2 q4
   have q30 := Tropic.spot_intro Mist.kit q18 6 (Real.log q7) 45 rfl rfl
   have q31 := Tropic.Lin.radd _ _ _ _ q30 _ _ (Tropic.spot_intro Mist.kit q18 2 q3 45 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 7 q8 45 rfl rfl) rfl
   have q32 := Tropic.Lin.radd Mist.kit q18 q11 (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.spot_intro Mist.kit q18 8 q11 45 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.spot_intro Mist.kit q18 9 q10 45 rfl rfl) q8 (Tropic.Pack.spot
     (Nat.pow 45 7)) (Tropic.spot_intro Mist.kit q18 7 q8 45 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
   have q33 := Tropic.Lin.rzNeg Mist.kit q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7)))) q32
   have q34 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ q18 10 _ 45 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 2 q3 45 rfl rfl) _ _ (Mist.Rule.log_pow q2 4)
   have q35 := Tropic.Lin.rzPlus _ _ _ q31 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34)
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q18 _ (@Tropic.Lin.rzTimes _ q18 _ (@Tropic.Lin.rzNeg _ q18 _ q20) 3) _ (@Tropic.Lin.radd _ q18 _ _ (@Tropic.spot_intro _ q18 4 _ 45 rfl rfl) _ _ q19 _ _
     (@Tropic.spot_intro _ q18 5 _ 45 rfl rfl) (@Mist.Rule.log_inv q4))) _ q35
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q18 _ (@Tropic.Lin.radd _ q18 _ _ (@Tropic.spot_intro _ q18 11 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ q18 10 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ q18 5 _ 45 rfl rfl)
     (@Mist.Rule.log_inv q12))) _ (@Tropic.Lin.radd _ q18 q10 _ (Tropic.spot_intro Mist.kit q18 9 q10 45 rfl rfl) _ _ (@Tropic.spot_intro _ q18 11 _ 45 rfl rfl) q14 _ (@Tropic.spot_intro _ q18 12 q14 45 rfl rfl) rfl)
   have q38 := Mist.Rule.eq_log _ q4 (@Mist.Abs.one ℂ Complex.instField (World.v w))
   have q39 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q30 _ _ q19 q38)
   have q40 := Tropic.spot_intro Mist.kit q18 4 (Real.log q6) 45 rfl rfl
   have q41 := Tropic.spot_intro Mist.kit q18 15 (Tropic.Op.sub Mist.kit (Real.log q6) q16) 45 rfl rfl
   have q42 := Tropic.Lin.radd _ _ _ _ q41 _ _ (Tropic.spot_intro Mist.kit q18 14 q16 45 rfl rfl) _ _ q40 (Tropic.Op.subRow Mist.kit (Real.log q6) q16)
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q18 _ (@Tropic.Lin.radd _ q18 q17 _ (@Tropic.spot_intro _ q18 13 q17 45 rfl rfl) q16 _ (@Tropic.spot_intro _ q18 14 q16 45 rfl rfl) q14 _
     (@Tropic.spot_intro _ q18 12 q14 45 rfl rfl) (@Tropic.Op.subRow _ q14 q16))) _ (Tropic.Lin.rzPlus _ _ _ q42 _ q39)
   have q44 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q43)
   have q45 := Tropic.Step.of_zero Mist.kit (Real.log q4) false Real.log_one
   have q46 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q44) (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q19 q45)
   have q48 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q6) true true
   have q51 := fun (q49 : ¬Tropic.Good Mist.kit true false q2) => Mist.Rule.bridge_np q4 q2 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q4 q2) (@PV.one_le_size _ w _)) q49 (@Iff.mp _ _ (@Mist.Rule.eq_sign q7 q4 _
     (@Mist.Abs.one ℂ Complex.instField (World.v w))) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)))
   have q53 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q13) true false
   have q54 := Iff.mpr q53 (Tropic.Step.pow_even Mist.kit q2 q12 2 rfl)
   have q57 := fun (q47 : Tropic.Good Mist.kit false false q7) => have q52 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Tropic.Step.of_zero Mist.kit q7 true q47) (Classical.byContradiction q51) :); have q55 := (Tropic.Step.prod_sign _ _ _ _
     (Tropic.Op.divRow Mist.kit q9 q12) true _ q52 q54 :); have q56 := (Mist.Rule.bridge_nn q6 q15 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q15) (@And.left _ _ e)) q55 :); (Tropic.Step.pos_one _ (Iff.mp q48 q56) :)
   have q59 := Tropic.Step.prod_sign _ q7 _ q9 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q51)
   have q60 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q13) true true
   have q64 := fun (q58 : Tropic.Good Mist.kit false false q2) => have q61 := (@Iff.mpr (Tropic.Good Mist.kit false false q12) (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q12 3 rfl) q58 :);
     have q62 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow Mist.kit q9 q12) false _ q59 (Iff.mpr q60 (Tropic.Step.of_zero _ _ true q61)) :); have q63 := (Mist.Rule.bridge_nn q6 q15 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q15)
     (@And.left _ _ e)) q62 :); (Tropic.Step.pos_one _ (Iff.mp q48 q63) :)
   have q65 := Tropic.Step.prod_nz Mist.kit q7 q2 q9 rfl q57 q64
   have q66 := Tropic.Step.of_zero Mist.kit q11 false (Mist.Rule.log_mul _ _ _ rfl q65)
   have q67 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro Mist.kit q18 8 q11 45 rfl rfl) q66
   have q72 := fun (q68 : Tropic.Good Mist.kit false false q13) => have q69 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Step.inv_good _ q12 q13 (@Eq.refl ℝ q13) _ _) q68) :); have q70 := (Tropic.Step.prod_sign _ _ _ _
     (Tropic.Op.divRow Mist.kit q9 q12) false _ q59 (Iff.mpr q60 q69) :); have q71 := (Mist.Rule.bridge_nn q6 q15 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q15) (@And.left _ _ e)) q70 :); (Tropic.Step.pos_one _ (Iff.mp q48 q71) :)
   have q73 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow Mist.kit q9 q12) q65 q72
   have q74 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q9 q12) q73
   have q75 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro Mist.kit q18 13 q17 45 rfl rfl) (Tropic.Step.of_zero Mist.kit q17 false q74)
   have q77 := fun (q76 : Tropic.Good Mist.kit true true q6) => Tropic.Step.pos_one _ (@Iff.mp _ _ q48 q76)
   have q78 := Mist.Rule.bridge_lr q6 q15 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q15) (@And.left _ _ e)) q77
   have q79 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 13)) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q41 q78)
   have q80 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 8)) q67 _ q79
   have q82 := fun (q29 : ¬Tropic.Good Mist.kit true true q5) => Tropic.Lin.finish Mist.kit q18 true q5 true (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.spot_intro Mist.kit q18 0 q5 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 2))))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8))
     (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 2)) 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15))
     (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))))))))
     (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))))
     (Tropic.Lin.plus _ _ _ _ _ q46 _ q80) 2 (@Tropic.checked _ q18 _ 45 rfl rfl) q29
   have q84 := fun (q28 : ¬Tropic.Good Mist.kit true true q27) => Mist.Rule.bridge_s _ _ false q28 (Tropic.Step.pos_one Mist.kit) (Classical.byContradiction q82)
   have q93 := fun (q88 : Tropic.Good Mist.kit true true q2) => have q89 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q51) q88 :); have q90 := (@Iff.mpr (Tropic.Good Mist.kit false false q12)
     (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q12 3 rfl) q89 :); have q91 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow Mist.kit q9 q12) false _ q59 (Iff.mpr q60
     (Tropic.Step.of_zero _ _ true q90)) :); have q92 := (Mist.Rule.bridge_nn q6 q15 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q15) (@And.left _ _ e)) q91 :); (Tropic.Step.pos_one _ (Iff.mp q48 q92) :)
   have q95 := fun (q1 : ¬q2 = 1) => have q87 := (fun (q26 : Tropic.Good Mist.kit true false q27) => have q85 := (Tropic.Step.sign_zero _ _ q26 (Classical.byContradiction q84) :); have q86 := (@Iff.mpr (q2 = 1)
     (Tropic.Good Mist.kit false false q27) (Tropic.Op.eqSub Mist.kit q2 q4) q85 :); (q1 q86 :) :);
     (Tropic.Lin.finish Mist.kit q18 true q5 false (Tropic.Pack.spot (Nat.pow 45 0)) (@Tropic.spot_intro _ _ 0 _ 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0))
        (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 45 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))) q25 0 (@Tropic.checked _ q18 _ 45 rfl rfl) (Mist.Rule.bridge_sr q2 q4 false q87 q93) :)
   exact Classical.byContradiction q95)

private abbrev i (X : AV) := X.lead 0

omit [Mist.Ultra w.v] in
private lemma peak_zero : X.Peak w 0 (i X) := by
  simp [PV.Peak, i, h.size_zero]

private lemma peak {x : X} (hx : X.chord w x 0 < 1) : X.Peak w x (i X) :=
  h.peak_zero.of_chord_lt_one (by rwa [X.chord_comm])

omit [X.Standard] in
lemma chord_nsmul_zero_le (n : ℕ) (x : X) :
    X.chord w (n • x) 0 ≤ X.chord w x 0 := by
  simpa [h.gap_eq] using X.gap_nsmul w n x 0

open Mixed

variable {r : ℝ}

private lemma small (hr : r < 1) (x : Bool × Bool → X)
    (hx : ∀ p, X.chord w (x p) 0 ≤ r)
    (hx0 : x (false,false) = 0) (k : X.ι) :
    Small w r (fun p => X.aff (x p) (i X) k) where
  base p := (h.peak ((hx p).trans_lt hr)).aff_le k
  close p := by
    rw [hx0]
    have he := (h.peak ((hx p).trans_lt hr)).aff_sub_eq h.peak_zero
    exact (w.le_sup (X.aff (x p) (i X) - X.aff 0 (i X)) k).trans (he.le.trans (hx p))

/-- Mixed estimates are preserved by addition. -/
private lemma flat_add (hr : r < 1) (x y : Bool × Bool → X)
    (hx : ∀ p, X.chord w (x p) 0 ≤ r) (hy : ∀ p, X.chord w (y p) 0 ≤ r)
    (hx0 : x (false,false) = 0) (hy0 : y (false,false) = 0)
    (fx : ∀ k, Flat w r (fun p => X.aff (x p) (i X) k))
    (fy : ∀ k, Flat w r (fun p => X.aff (y p) (i X) k)) (k : X.ι) :
    Flat w r (fun p => X.aff (x p + y p) (i X) k) := by
  have hr0 : 0 ≤ r := (X.chord_nonneg ..).trans (hx (false,false))
  have hs (p) : X.chord w (x p + y p) 0 ≤ r := by
    have e := h.add (x p) (y p) 0 0
    rw [add_zero, one_mul] at e
    exact e.trans (max_le (hx p) (hy p))
  let c p := (X.coord (x p) (i X))⁻¹ * (X.coord (y p) (i X))⁻¹
  let z p := c p • (X.prod X).coord (x p, y p)
  have hz (j) : Flat w r (fun p => z p j) := by
    obtain ⟨⟨j,l⟩, rfl⟩ := toLex.surjective j
    have e : (fun p => z p (toLex (j,l))) =
        (fun p => X.aff (x p) (i X) j) * (fun p => X.aff (y p) (i X) l) := by
      funext p
      change c p * (X.coord (x p) j * X.coord (y p) l) = X.aff _ _ _ * X.aff _ _ _
      unfold c PV.aff; ring
    rw [e]; exact (fx j).mul (fy l)
  let g (j : X.ι) : Quad := fun p => (X.addPoly j (i X)).eval (z p)
  have fg j : Flat w r (g j) := flat_eval hr0 _ (h.addPoly j (i X)) z hz
  have eg j p : g j p =
      c p ^ 2 * (X.para (x p) (y p) *
        X.coord (x p + y p) j * X.coord (x p - y p) (i X)) := by
    dsimp only [g, z]
    rw [(X.addPoly_homogeneous ..).eval_smul, X.addPoly_eval]
  have hu : w.v (g (i X) (false,false)) = 1 := by simp [eg, c, i, hx0, hy0]
  refine (h.small hr (fun p => x p + y p) hs (by simp [hx0, hy0]) k).cancel
    (fg (i X)) hu ?_
  have e : (fun p => X.aff (x p + y p) (i X) k) * g (i X) = g k := by
    funext p
    have hn := (h.peak ((hs p).trans_lt hr)).ne
    rw [Pi.mul_apply, eg, eg, PV.aff]
    field_simp
  rw [e]
  exact fg k

private abbrev disp (X : AV) (x : X) := X.aff x (i X) - X.aff 0 (i X)

private lemma disp_norm {x : X} (hx : X.chord w x 0 < 1) :
    w.sup (disp X x) = X.chord w x 0 :=
  (h.peak hx).aff_sub_eq h.peak_zero

private lemma disp_add (hr : r < 1) {x y : X}
    (hx : X.chord w x 0 ≤ r) (hy : X.chord w y 0 ≤ r) :
    w.sup (disp X (x+y) - (disp X x + disp X y)) ≤ r ^ 2 := by
  refine w.sup_le (sq_nonneg _) fun k => ?_
  let u (p : Bool × Bool) := if p.1 then x else 0
  let v (p : Bool × Bool) := if p.2 then y else 0
  have hr0 : 0 ≤ r := (X.chord_nonneg ..).trans hx
  have hu (p) : X.chord w (u p) 0 ≤ r := by unfold u; split; exact hx; simpa
  have hv (p) : X.chord w (v p) 0 ≤ r := by unfold v; split; exact hy; simpa
  have fu (l) : Flat w r (fun p => X.aff (u p) (i X) l) :=
    ⟨h.small hr u hu rfl l, by simpa [diff,u] using sq_nonneg r⟩
  have fv (l) : Flat w r (fun p => X.aff (v p) (i X) l) := by
    refine ⟨h.small hr v hv rfl l, ?_⟩
    simpa [diff,v] using sq_nonneg r
  refine le_trans ?_ (h.flat_add hr u v hu hv rfl rfl fu fv k).mixed
  apply le_of_eq
  congr 1
  simp [disp, diff, u, v]
  ring

private lemma disp_nsmul (n : ℕ) {x : X} (hx : X.chord w x 0 < 1) :
    w.sup (disp X (n • x) - (n:ℂ) • disp X x) ≤ X.chord w x 0 ^ 2 := by
  induction n with
  | zero => simpa [disp] using sq_nonneg (X.chord w x 0)
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_smul, one_smul,
      show ∀ a b c d : X.ι → ℂ, a - (b+c) = (a-(d+c)) + (d-b) by intros; abel]
    exact (w.sup_add_ultra ..).trans
      (max_le (h.disp_add hx (h.chord_nsmul_zero_le n x) le_rfl) ih)

lemma chord_nsmul_zero (n : ℕ) (hn : w.v n = 1) {x : X} (hx : X.chord w x 0 < 1) :
    X.chord w (n • x) 0 = X.chord w x 0 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := PV.chord X.toPV w (n • x) 0
   let q3 := PV.chord X.toPV w x 0
   let q4 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
   let q5 := World.sup w (disp X x)
   let q6 := World.sup w (disp X (n • x))
   let q7 := DFunLike.coe (World.v w) (Nat.cast n)
   let q8 := HSMul.hSMul (α := ℂ) (Nat.cast n) (disp X x)
   let q9 := World.sup w (disp X (n • x) - q8)
   let q10 := Tropic.Op.sup Mist.kit q9 q6
   let q11 := World.sup w q8
   let q12 := Tropic.Op.mul Mist.kit q7 q5
   let q13 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q5)) (Real.log q12)
   let q14 := Tropic.Op.sup Mist.kit q9 q11
   let q15 := Tropic.Op.pow Mist.kit q3 2
   let q16 := Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q3)
   let q17 : (Tropic.Basis Mist.kit) := { base := 33, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                            (Tropic.fork Mist.kit 3 (fun h => Real.log q5) fun h => Real.log q6))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log q7) (Tropic.fork Mist.kit 6 (fun h => Real.log
                                            (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q6))) (Tropic.fork Mist.kit 8 (fun h => Real.log q10) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
                                            (Real.log q11) (Real.log q10)) fun h => Real.log q11)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q5))
     (Tropic.fork Mist.kit 12 (fun h => q13) fun h => Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q11)) (Tropic.fork Mist.kit 15 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit
     (Real.log q6) (Real.log q14)))) (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (fun h => Real.log q15) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q15)) fun h => Real.log q9))
     (Tropic.fork Mist.kit 20 (fun h => q16) (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q9))))) }
   have q18 := Tropic.spot_intro Mist.kit q17 1 (Real.log q3) 33 rfl rfl
   have q19 := Tropic.spot_intro Mist.kit q17 2 (Real.log q2) 33 rfl rfl
   have q20 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 0 q4 33 rfl rfl) _ _ q18 _ _ q19 q20
   have q22 := Tropic.spot_intro Mist.kit q17 3 (Real.log q5) 33 rfl rfl
   have q23 := Mist.Rule.eq_log _ _ (@disp_norm _ qi1 _ qi2 h _ hx)
   have q24 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.req _ _ _ _ q22 _ _ q18 q23)
   have q25 := LE.le.trans_lt (@chord_nsmul_zero_le _ _ qi2 h n x) hx
   have q26 := Mist.Rule.eq_log _ _ (@disp_norm _ qi1 _ qi2 h _ q25)
   have q27 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q17 4 _ 33 rfl rfl) _ _ q19 q26
   have q28 := Tropic.spot_intro Mist.kit q17 5 (Real.log q7) 33 rfl rfl
   have q29 := Tropic.spot_intro Mist.kit q17 6 (Real.log (Tropic.Step.one Mist.kit)) 33 rfl rfl
   have q30 := Tropic.Lin.req _ _ _ _ q28 _ _ q29 (Mist.Rule.eq_log _ (Tropic.Step.one Mist.kit) hn)
   have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ q30
   have q32 := @World.sup_smul w _ (@Finite.of_fintype X.ι X.fin) (Nat.cast n) (disp X x)
   have q33 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q17 10 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 13 _ 33 rfl rfl) (Mist.Rule.eq_log _ _ q32)
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q17 q13 _ (@Tropic.spot_intro _ q17 12 q13 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 13 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 11 _ 33 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q33
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q17 _ (@Tropic.Lin.radd _ q17 _ _ q28 _ _ q22 _ _ (@Tropic.spot_intro _ q17 11 _ 33 rfl rfl) rfl)) _ q34
   have q36 := Tropic.spot_intro Mist.kit q17 7 (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q6)) 33 rfl rfl
   have q37 := Tropic.spot_intro Mist.kit q17 4 (Real.log q6) 33 rfl rfl
   have q38 := Tropic.spot_intro Mist.kit q17 8 (Real.log q10) 33 rfl rfl
   have q39 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q6)
   have q40 := Tropic.spot_intro Mist.kit q17 9 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q10)) 33 rfl rfl
   have q41 := Tropic.spot_intro Mist.kit q17 10 (Real.log q11) 33 rfl rfl
   have q42 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q10)
   have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q36 _ _ q37 _ _ q38 q39) _ (Tropic.Lin.radd _ _ _ _ q40 _ _ q38 _ _ q41 q42)
   have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q31) _ (Tropic.Lin.rzPlus _ _ _ q43 _ q35)
   have q45 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
   have q46 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q44) (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q29 q45)
   have q48 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ q17 _ _ (@Tropic.spot_intro _ q17 17 _ 33 rfl rfl) _ _ q18 1 2 (@Mist.Rule.log_pow q3 2))
   have q49 := Tropic.spot_intro Mist.kit q17 18 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q15)) 33 rfl rfl
   have q50 := Tropic.spot_intro Mist.kit q17 17 (Real.log q15) 33 rfl rfl
   have q51 := Tropic.spot_intro Mist.kit q17 19 (Real.log q9) 33 rfl rfl
   have q52 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q15)
   have q53 := Tropic.Lin.rzPlus _ _ _ q48 _ (Tropic.Lin.radd _ _ _ _ q49 _ _ q50 _ _ q51 q52)
   have q54 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q3)
   have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 20 q16 33 rfl rfl) _ _ q18 _ _ q29 q54
   have q56 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzNeg _ _ _ q55)
   have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.req _ _ _ _ q22 _ _ q18 q23) _ q56
   have q58 := Tropic.spot_intro Mist.kit q17 22 (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q9)) 33 rfl rfl
   have q59 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q9)
   have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q58 _ _ q51 _ _ q38 q59) _ (Tropic.Lin.radd _ _ _ _ q40 _ _ q38 _ _ q41 q42)
   have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q53 _ q57) _ (Tropic.Lin.rzPlus _ _ _ q60 _ q35)
   have q65 := Tropic.Op.ltNot Mist.kit q3 (Tropic.Step.one Mist.kit)
   have q66 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q3
   have q68 := fun (q64 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q3)) => have q67 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q3)) q66 q64 :);
     (@Iff.mp (q3 < 1) _ q65 hx q67 :)
   have q69 := Mist.Rule.eq_sign _ _ false (@disp_norm _ qi1 _ qi2 h _ hx)
   have q70 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (disp X x)
   have q71 := @Iff.mp (Tropic.Good Mist.kit true false q5) (Tropic.Good Mist.kit true false q3) q69 q70
   have q72 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) true hn
   have q75 := fun (q63 : Tropic.Good Mist.kit false false q7) => have q73 := (@Iff.mp (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) q72 (Tropic.Step.of_zero Mist.kit q7 true q63) :);
     (Mist.Rule.bridge_pn (Tropic.Step.one Mist.kit) q3 false q68 q71 q73 :)
   let q78 := Tropic.Op.sub Mist.kit q2 q3
   have q80 := Tropic.spot_intro Mist.kit q17 21 (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q9)) 33 rfl rfl
   have q81 := Tropic.spot_intro Mist.kit q17 15 (Real.log q14) 33 rfl rfl
   have q82 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log q9)
   have q83 := Tropic.spot_intro Mist.kit q17 14 (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q11)) 33 rfl rfl
   have q84 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log q11)
   have q85 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q83 _ _ q41 _ _ q81 q84)
   have q86 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q80 _ _ q51 _ _ q81 q82) _ q85
   have q87 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q53 _ q57) _ (Tropic.Lin.rzPlus _ _ _ q86 _ q35)
   have q89 := Mist.Rule.eq_sign _ _ true (@disp_norm _ qi1 _ qi2 h _ q25)
   have q90 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q14)) (Tropic.Op.leSub Mist.kit q6 q14) (@And.left _ _ (@And.right _ _ (@World.sup_sub_ultra' w _ (@Finite.of_fintype X.ι X.fin) qi2 _ q8)))
   have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q17 _ (@Tropic.Lin.radd _ q17 q13 _ (@Tropic.spot_intro _ q17 12 q13 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 13 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 11 _ 33 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.rzNeg _ q17 _ q33)
   have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q17 _ _ q28 _ _ q22 _ _ (@Tropic.spot_intro _ q17 11 _ 33 rfl rfl) rfl) _ q92
   have q94 := Tropic.spot_intro Mist.kit q17 16 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q14)) 33 rfl rfl
   have q95 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q14)
   have q96 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q83 _ _ q41 _ _ q81 q84) _ (Tropic.Lin.radd _ _ _ _ q94 _ _ q81 _ _ q37 q95)
   have q97 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q17 _ (@Tropic.Lin.rzPlus _ q17 _ (@Tropic.Lin.rzNeg _ q17 _ q21) _ (@Tropic.Lin.rzNeg _ q17 _ (Tropic.Lin.req _ _ _ _ q22 _ _ q18 q23))) _ (@Tropic.Lin.rzPlus _ q17 _ q27 _
     (@Tropic.Lin.rzNeg _ q17 _ q30))) _ (Tropic.Lin.rzPlus _ _ _ q96 _ q93)
   have q98 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
   have q99 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q97) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q29 q98)
   have q119 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Nat.cast n)
   have q120 := Mist.Rule.eq_sign _ _ true (@disp_norm _ qi1 _ qi2 h _ hx)
   have q166 := fun (q79 : ¬Tropic.Good Mist.kit true true q78) => have q104 := (fun (q102 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q2 q3 false q79 q71 (@Iff.mp _ _ q89 q102) :);
     have q105 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q94 (Mist.Rule.bridge_lr q6 q14 false q90 q104) :); have q128 := (fun (q91 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q14 q9)) =>
     have q100 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q9 q11 q91) :); have q101 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q11)) true q100 :);
     have q109 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q9 q11 q91) :); have q112 := (fun (q106 : Tropic.Good Mist.kit false false q5) => have q107 := (Tropic.Step.prod_sign _ q7 _ q12 rfl false _ (@And.left _ _
     (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q5 true q106) :); have q108 := (@Iff.mpr (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q12) (Mist.Rule.eq_sign _ _ true q32) q107 :);
     have q110 := (Mist.Rule.bridge_nn q6 q14 true q90 (Mist.Rule.bridge_nn q14 q11 true q109 q108) :); have q111 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q2) q89 q110 :);
     (Mist.Rule.bridge_pn q2 q3 false q79 q71 q111 :) :); have q113 := (Tropic.Step.prod_nz Mist.kit q7 q5 q12 rfl q75 q112 :); have q114 := (Tropic.Step.of_zero Mist.kit q13 false (Mist.Rule.log_mul _ _ _ rfl q113) :);
     have q115 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro Mist.kit q17 12 q13 33 rfl rfl) q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) q105 (Tropic.Pack.spot
     (Nat.pow 33 12)) q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q83 q101) _ q116 :); have q126 := (fun
     (q118 : Tropic.Good Mist.kit true true q3) => have q121 := (@Iff.mpr (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true q3) q120 q118 :); have q122 := (Tropic.Step.prod_sign Mist.kit q7 q5 q12
     (@Eq.refl ℝ q12) false true (And.left q119) q121 :); have q123 := (@Iff.mpr (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q12) (Mist.Rule.eq_sign _ _ true q32) q122 :);
     have q124 := (Mist.Rule.bridge_nn q6 q14 true q90 (Mist.Rule.bridge_nn q14 q11 true q109 q123) :); have q125 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q2) q89 q124 :);
     (Mist.Rule.bridge_pn q2 q3 false q79 q71 q125 :) :); (Tropic.Lin.finish Mist.kit q17 true q4 true (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro Mist.kit q17 0 q4 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14))
     (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 16))) (Tropic.Pack.spot (Nat.pow 33 12))))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q117) 0 (@Tropic.checked _ q17 _ 33 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q79 q126) :) :);
     have q129 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q128) :); have q132 := (fun (q88 : Tropic.Good Mist.kit true true q9) => have q130 := (Mist.Rule.bridge_nn q6 q14 true q90
     (Mist.Rule.bridge_nn q14 q9 true q129 q88) :); have q131 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q2) q89 q130 :); (Mist.Rule.bridge_pn q2 q3 false q79 q71 q131 :) :);
     have q133 := (Mist.Rule.bridge_lr q9 q15 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q9 q15) (@disp_nsmul X qi1 w qi2 h n x hx)) q132 :); have q134 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q87) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Lin.ofGood _ _ true q16 true _ _ q49 q133) :); have q142 := (fun (q136 : Tropic.Good Mist.kit false false q5) => have q137 := (@Iff.mp (Tropic.Good Mist.kit true true q5)
     (Tropic.Good Mist.kit true true q3) q120 (Tropic.Step.of_zero Mist.kit q5 true q136) :); have q138 := (@Iff.mpr (Tropic.Good Mist.kit false false q15) (Tropic.Good Mist.kit false false q3)
     (Tropic.Step.pow_zero_link Mist.kit q3 q15 1 rfl) (Tropic.Step.sign_zero _ _ q71 q137) :); have q139 := (Mist.Rule.bridge_nn q9 q15 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q9 q15) (@disp_nsmul X qi1 w qi2 h n x hx))
     (Tropic.Step.of_zero _ _ true q138) :); have q140 := (Mist.Rule.bridge_nn q6 q14 true q90 (Mist.Rule.bridge_nn q14 q9 true q129 q139) :); have q141 := (@Iff.mp (Tropic.Good Mist.kit true true q6)
     (Tropic.Good Mist.kit true true q2) q89 q140 :); (Mist.Rule.bridge_pn q2 q3 false q79 q71 q141 :) :); have q143 := (Tropic.Step.prod_nz Mist.kit q7 q5 q12 rfl q75 q142 :); have q144 := (Tropic.Step.of_zero Mist.kit q13 false
     (Mist.Rule.log_mul _ _ _ rfl q143) :); have q145 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro Mist.kit q17 12 q13 33 rfl rfl) q144 :); have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 16))) q105 (Tropic.Pack.spot (Nat.pow 33 12)) q145 :); have q154 := (fun (q149 : Tropic.Good Mist.kit true true q3) => have q150 := (@Iff.mpr (Tropic.Good Mist.kit false false q15) (Tropic.Good Mist.kit false false q3)
     (Tropic.Step.pow_zero_link Mist.kit q3 q15 1 rfl) (Tropic.Step.sign_zero _ _ q71 q149) :); have q151 := (Mist.Rule.bridge_nn q9 q15 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q9 q15) (@disp_nsmul X qi1 w qi2 h n x hx))
     (Tropic.Step.of_zero _ _ true q150) :); have q152 := (Mist.Rule.bridge_nn q6 q14 true q90 (Mist.Rule.bridge_nn q14 q9 true q129 q151) :); have q153 := (@Iff.mp (Tropic.Good Mist.kit true true q6)
     (Tropic.Good Mist.kit true true q2) q89 q152 :); (Mist.Rule.bridge_pn q2 q3 false q79 q71 q153 :) :); have q156 := (fun (q135 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q11))) =>
     have q147 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q83 (@Tropic.Step.sign_cover _ _ q135) :); have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) q147 _ q146 :);
     (Tropic.Lin.finish Mist.kit q17 true q4 true (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro Mist.kit q17 0 q4 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 13))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))
     (Tropic.Pack.spot (Nat.pow 33 12))))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q148) 0 (@Tropic.checked _ q17 _ 33 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q79 q154) :) :); have q157 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q83
     (Classical.byContradiction q156) :); have q158 := (Tropic.Step.of_zero Mist.kit q13 true (Mist.Rule.log_mul _ _ _ rfl q143) :); have q159 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro Mist.kit q17 12 q13 33 rfl rfl) q158 :);
     have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 14)) q157 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) q159 :); have q161 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q128) :);
     have q162 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q9)) true q161 :); have q163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21)))
     (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q80 q162) _ q160 :); have q164 := (Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) q3 false q68 q154 :);
     (Tropic.Lin.finish Mist.kit q17 true q16 true (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.spot_intro Mist.kit q17 20 q16 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.Pack.spot
        (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 21)) (Tropic.Pack.spot (Nat.pow 33 19)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 33 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21))) (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 33 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q163) 0 (@Tropic.checked _ q17 _ 33 rfl rfl) q164 :)
   have q171 := Mist.Rule.eq_sign _ _ false (@disp_norm _ qi1 _ qi2 h _ q25)
   have q172 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (disp X (n • x))
   have q173 := @Iff.mp (Tropic.Good Mist.kit true false q6) (Tropic.Good Mist.kit true false q2) q171 q172
   have q175 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q10)) (Tropic.Op.leSub Mist.kit q11 q10) (@And.right _ _ (@And.right _ _ (@World.sup_sub_ultra' w _ (@Finite.of_fintype X.ι X.fin) qi2 _ q8)))
   have q178 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) q8
   have q179 := @Iff.mp (Tropic.Good Mist.kit true false q11) (Tropic.Good Mist.kit true false q12) (Mist.Rule.eq_sign _ _ false q32) q178
   have q214 := fun (q1 : ¬q2 = q3) => have q169 := (fun (q77 : Tropic.Good Mist.kit true false q78) => have q167 := (Tropic.Step.sign_zero _ _ q77 (Classical.byContradiction q166) :); have q168 := (@Iff.mpr _
     (Tropic.Good Mist.kit false false q78) (Tropic.Op.eqSub Mist.kit q2 q3) q167 :); (q1 q168 :) :); have q174 := (fun (q76 : Tropic.Good Mist.kit false false q5) => have q170 := (@Iff.mp (Tropic.Good Mist.kit true true q5)
     (Tropic.Good Mist.kit true true q3) q120 (Tropic.Step.of_zero Mist.kit q5 true q76) :); (Mist.Rule.bridge_pn q2 q3 true q169 q170 q173 :) :); have q187 := (fun (q184 : Tropic.Good Mist.kit true true q11) =>
     have q185 := (Tropic.Step.sign_zero _ _ q179 (@Iff.mp _ _ (Mist.Rule.eq_sign _ _ true q32) q184) :); (Tropic.Step.prod_nz Mist.kit q7 q5 q12 (@Eq.refl ℝ q12) q75 q174 q185 :) :);
     have q188 := (Tropic.Lin.ofGood _ _ true q16 true _ _ q40 (Mist.Rule.bridge_lr q11 q10 false q175 q187) :); have q189 := (Tropic.Step.prod_nz Mist.kit q7 q5 q12 rfl q75 q174 :); have q190 := (Tropic.Step.of_zero Mist.kit q13 true
     (Mist.Rule.log_mul _ _ _ rfl q189) :); have q191 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro Mist.kit q17 12 q13 33 rfl rfl) q190 :); have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 9))) q188 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) q191 :); have q196 := (fun (q195 : Tropic.Good Mist.kit true true q3) => Mist.Rule.bridge_pn q2 q3 true q169 q195 q173 :); have q197 := (Mist.Rule.bridge_s
     (Tropic.Step.one Mist.kit) q3 false q68 q196 :); have q199 := (fun (q47 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q10 q9)) => have q181 := (fun (q62 : Tropic.Good Mist.kit true true q9) =>
     have q176 := (Mist.Rule.bridge_nn q10 q9 true (Tropic.Step.of_zero _ _ true q47) q62 :); have q177 := (@Iff.mp (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q12) (Mist.Rule.eq_sign _ _ true q32)
     (Mist.Rule.bridge_nn q11 q10 true q175 q176) :); (Tropic.Step.prod_nz Mist.kit q7 q5 q12 (@Eq.refl ℝ q12) q75 q174 (Tropic.Step.sign_zero _ _ q179 q177) :) :); have q182 := (Mist.Rule.bridge_lr q9 q15 false (@Iff.mp _ _
     (@Tropic.Op.leSub _ q9 q15) (@disp_nsmul X qi1 w qi2 h n x hx)) q181 :); have q183 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q61) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 18)))
     (Tropic.Lin.ofGood _ _ true q16 true _ _ q49 q182) :); have q193 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q9)) true (Mist.Rule.bridge_eq _ _ q47) :); have q194 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 22))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q58 q193) _ q192 :); (Tropic.Lin.finish Mist.kit q17 true q16 true (Tropic.Pack.spot (Nat.pow 33 20))
     (Tropic.spot_intro Mist.kit q17 20 q16 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 17)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 22)) (Tropic.Pack.spot (Nat.pow 33 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot
     (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 18)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))))) (Tropic.Lin.plus _ _ _ _ _ q183 _ q194) 0
     (@Tropic.checked _ q17 _ 33 rfl rfl) q197 :) :); have q200 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q9 q6 q199) :); have q201 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q10)
     (Real.log q6)) true q200 :); have q202 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro Mist.kit q17 12 q13 33 rfl rfl) q190 :); have q203 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q40
     (Mist.Rule.bridge_lr q11 q10 false q175 q187) :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q203 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) q202 :);
     have q205 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q36 q201) _ q204 :); have q207 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q9 q6 q199) :);
     have q212 := (fun (q206 : Tropic.Good Mist.kit true true q2) => have q208 := (@Iff.mpr (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q2) q89 q206 :); have q209 := (Mist.Rule.bridge_nn q11 q10 true q175
     (Mist.Rule.bridge_nn q10 q6 true q207 q208) :); have q210 := (@Iff.mp (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q12) (Mist.Rule.eq_sign _ _ true q32) q209 :); (Tropic.Step.prod_nz Mist.kit q7 q5 q12
     (@Eq.refl ℝ q12) q75 q174 (Tropic.Step.sign_zero _ _ q179 q210) :) :); (Tropic.Lin.finish Mist.kit q17 true q4 false (Tropic.Pack.spot (Nat.pow 33 0)) (@Tropic.spot_intro _ _ 0 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1)))
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus
                                                                               (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))))))) (Tropic.Pack.spot
                                                                               (Nat.pow 33 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q205) 0 (@Tropic.checked _ q17 _ 33 rfl rfl)
                                                                               (Mist.Rule.bridge_sr q2 q3 false q169 q212) :)
   exact Classical.byContradiction q214)

lemma chord_nsmul_zero_contraction (n : ℕ) {x : X} (hx : X.chord w x 0 < 1) :
    X.chord w (n • x) 0 ≤ max (w.v n) (X.chord w x 0) * X.chord w x 0 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := PV.chord X.toPV w (n • x) 0
   let q3 := DFunLike.coe (World.v w) (Nat.cast n)
   let q4 := PV.chord X.toPV w x 0
   let q5 := Tropic.Op.sup Mist.kit q3 q4
   let q6 := Tropic.Op.mul Mist.kit q5 q4
   let q7 := Real.log q6
   let q8 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q4)) q7
   let q9 := Tropic.Op.sub Mist.kit (Real.log q2) q7
   let q10 := Tropic.Op.pow Mist.kit q4 2
   let q11 := World.sup w (disp X (n • x) - HSMul.hSMul (α := ℂ) (Nat.cast n) (disp X x))
   let q12 := World.sup w (disp X (n • x))
   let q13 := World.sup w (HSMul.hSMul (α := ℂ) (Nat.cast n) (disp X x))
   let q14 := Tropic.Op.sup Mist.kit q11 q13
   let q15 := World.sup w (disp X x)
   let q16 := Tropic.Op.mul Mist.kit q3 q15
   let q17 : (Tropic.Basis Mist.kit) := { base := 37, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q4)) fun h => Real.log q4)
                                            (Tropic.fork Mist.kit 2 (fun h => Real.log q5) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q4)) fun h => q8))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5
                                            (fun h => q7) (Tropic.fork Mist.kit 6 (fun h => q9) fun h => Real.log q2)) (Tropic.fork Mist.kit 8 (fun h => Real.log q10) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log q11)
                                            (Real.log q10)) fun h => Real.log q11)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 11 (fun h => Real.log q12) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q11)) fun h => Real.log q14)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q14)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q5) (Real.log q3)) fun h => Real.log q3))) (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (fun h => Real.log q15) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q13)) fun h =>
     Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q15)) (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q15)) (Real.log q16))
     fun h => Real.log q16)))) }
   have q18 := Tropic.spot_intro Mist.kit q17 0 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q4)) 37 rfl rfl
   have q19 := Tropic.spot_intro Mist.kit q17 1 (Real.log q4) 37 rfl rfl
   have q20 := Tropic.spot_intro Mist.kit q17 2 (Real.log q5) 37 rfl rfl
   have q21 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q4)
   have q22 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q21)
   have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q17 _ _ q20 _ _ q19 _ _ (@Tropic.spot_intro _ q17 3 _ 37 rfl rfl) rfl)
   have q24 := Tropic.spot_intro Mist.kit q17 3 (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q4)) 37 rfl rfl
   have q25 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q4)) q7
   have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 4 q8 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 5 q7 37 rfl rfl) _ _ q24 q25
   have q27 := Tropic.spot_intro Mist.kit q17 7 (Real.log q2) 37 rfl rfl
   have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 6 q9 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 5 q7 37 rfl rfl) _ _ q27 (Tropic.Op.subRow Mist.kit (Real.log q2) q7)
   have q29 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzNeg _ _ _ q28)
   have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23) _ q29
   have q31 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ q17 _ _ (@Tropic.spot_intro _ q17 8 _ 37 rfl rfl) _ _ q19 1 2 (@Mist.Rule.log_pow q4 2))
   have q32 := Tropic.spot_intro Mist.kit q17 9 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q10)) 37 rfl rfl
   have q33 := Tropic.spot_intro Mist.kit q17 8 (Real.log q10) 37 rfl rfl
   have q34 := Tropic.spot_intro Mist.kit q17 10 (Real.log q11) 37 rfl rfl
   have q35 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q10)
   have q36 := Tropic.Lin.rzPlus _ _ _ q31 _ (Tropic.Lin.radd _ _ _ _ q32 _ _ q33 _ _ q34 q35)
   have q37 := LE.le.trans_lt (@chord_nsmul_zero_le _ _ qi2 h n x) hx
   have q38 := Mist.Rule.eq_log _ _ (@disp_norm _ qi1 _ qi2 h _ q37)
   have q39 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q17 11 _ 37 rfl rfl) _ _ q27 q38
   have q40 := Tropic.spot_intro Mist.kit q17 12 (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q11)) 37 rfl rfl
   have q41 := Tropic.spot_intro Mist.kit q17 13 (Real.log q14) 37 rfl rfl
   have q42 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log q11)
   have q43 := Tropic.spot_intro Mist.kit q17 14 (Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q14)) 37 rfl rfl
   have q44 := Tropic.spot_intro Mist.kit q17 11 (Real.log q12) 37 rfl rfl
   have q45 := Tropic.Op.subRow Mist.kit (Real.log q12) (Real.log q14)
   have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q40 _ _ q34 _ _ q41 q42) _ (Tropic.Lin.radd _ _ _ _ q43 _ _ q41 _ _ q44 q45)
   have q47 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q46)
   have q48 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q47)
   have q52 := Mist.Rule.bridge_nn q5 q4 false (Tropic.Op.maxY Mist.kit q3 q4) (@Iff.mp _ _ (@Mist.Rule.eq_sign q15 q4 _ (@disp_norm X qi1 w qi2 h x hx)) (@World.sup_nonneg w _ (@Finite.of_fintype _ _) _))
   have q53 := Mist.Rule.eq_sign _ _ false (@disp_norm _ qi1 _ qi2 h _ hx)
   have q54 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (disp X x)
   have q55 := @Iff.mp (Tropic.Good Mist.kit true false q15) (Tropic.Good Mist.kit true false q4) q53 q54
   have q56 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q6) false _ q52 q55
   have q57 := Mist.Rule.eq_sign _ _ true (@disp_norm _ qi1 _ qi2 h _ q37)
   have q58 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q14)) (Tropic.Op.leSub Mist.kit q12 q14) (@And.left _ _ (@And.right _ _ (@World.sup_sub_ultra' w _ (@Finite.of_fintype X.ι X.fin) qi2 _ _)))
   have q60 := Tropic.spot_intro Mist.kit q17 16 (Real.log q3) 37 rfl rfl
   have q61 := Tropic.spot_intro Mist.kit q17 15 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)) 37 rfl rfl
   have q62 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q3)
   have q63 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q61 _ _ q60 _ _ q20 q62)
   have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ (@Tropic.Lin.rzNeg _ q17 _ (@Tropic.Lin.req _ q17 _ _ (@Tropic.spot_intro _ q17 17 _ 37 rfl rfl) _ _ q19 (@Mist.Rule.eq_log q15 q4 (@disp_norm _ qi1 _ qi2 h _ hx))))
   have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q63 _ q23) _ (Tropic.Lin.rzPlus _ _ _ q26 _ q64)
   have q66 := Tropic.spot_intro Mist.kit q17 18 (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q13)) 37 rfl rfl
   have q67 := Tropic.spot_intro Mist.kit q17 19 (Real.log q13) 37 rfl rfl
   have q68 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log q13)
   have q69 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q66 _ _ q67 _ _ q41 q68) _ (Tropic.Lin.radd _ _ _ _ q43 _ _ q41 _ _ q44 q45)
   have q70 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q17 _ _ q67 _ _ (@Tropic.spot_intro _ q17 22 _ 37 rfl rfl) (@Mist.Rule.eq_log q13 q16 (@World.sup_smul w _ (@Finite.of_fintype X.ι X.fin) _ _)))
   have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q17 _ (@Tropic.Lin.radd _ q17 _ _ (@Tropic.spot_intro _ q17 21 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ q17 22 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ q17 20 _ 37 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q70
   have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q17 _ _ q60 _ _ (@Tropic.spot_intro _ q17 17 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ q17 20 _ 37 rfl rfl) rfl) _ q71
   have q73 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q39 _ q69) _ q72
   have q74 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q65 _ q73)
   have q77 := @World.sup_smul w _ (@Finite.of_fintype X.ι X.fin) (Nat.cast n) (disp X x)
   have q86 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Nat.cast n)
   have q87 := Mist.Rule.eq_sign _ _ true (@disp_norm _ qi1 _ qi2 h _ hx)
   have q167 := fun (q1 : ¬q2 ≤ max q3 q4 * q4) => have q51 := (fun (q50 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q6) q50) :); have q108 := (fun
     (q106 : Tropic.Good Mist.kit true true q12) => Mist.Rule.bridge_pn q2 q6 false q51 q56 (@Iff.mp _ _ q57 q106) :); have q109 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q43 (Mist.Rule.bridge_lr q12 q14 false q58 q108) :);
     have q134 := (fun (q59 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q14 q11)) => have q76 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q11 q13 q59) :); have q82 := (fun
     (q75 : Tropic.Good Mist.kit true true q3) => have q78 := (Tropic.Step.prod_sign Mist.kit q3 q15 q16 (@Eq.refl ℝ q16) true false q75 q54 :); have q79 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q16)
     (Mist.Rule.eq_sign _ _ true q77) q78 :); have q80 := (Mist.Rule.bridge_nn q12 q14 true q58 (Mist.Rule.bridge_nn q14 q13 true q76 q79) :); have q81 := (@Iff.mp (Tropic.Good Mist.kit true true q12)
     (Tropic.Good Mist.kit true true q2) q57 q80 :); (Mist.Rule.bridge_pn q2 q6 false q51 q56 q81 :) :); have q83 := (Mist.Rule.bridge_l q5 q3 false (Tropic.Op.maxX Mist.kit q3 q4) q82 :); have q93 := (fun
     (q85 : Tropic.Good Mist.kit true true q4) => have q88 := (@Iff.mpr (Tropic.Good Mist.kit true true q15) (Tropic.Good Mist.kit true true q4) q87 q85 :); have q89 := (Tropic.Step.prod_sign Mist.kit q3 q15 q16 (@Eq.refl ℝ q16) false true
     (And.left q86) q88 :); have q90 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true q77) q89 :); have q91 := (Mist.Rule.bridge_nn q12 q14 true q58
     (Mist.Rule.bridge_nn q14 q13 true q76 q90) :); have q92 := (@Iff.mp (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q2) q57 q91 :); (Mist.Rule.bridge_pn q2 q6 false q51 q56 q92 :) :); have q95 := (fun
     (q84 : Tropic.Good Mist.kit false false q5) => Mist.Rule.bridge_np q5 q4 false (Tropic.Op.maxY Mist.kit q3 q4) q93 (Tropic.Step.of_zero _ _ true q84) :); have q102 := (fun (q96 : Tropic.Good Mist.kit false false q4) =>
     have q97 := (@Iff.mpr (Tropic.Good Mist.kit true true q15) (Tropic.Good Mist.kit true true q4) q87 (Tropic.Step.of_zero Mist.kit q4 true q96) :); have q98 := (Tropic.Step.prod_sign Mist.kit q3 q15 q16 (@Eq.refl ℝ q16) false true
     (And.left q86) q97 :); have q99 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true q77) q98 :); have q100 := (Mist.Rule.bridge_nn q12 q14 true q58
     (Mist.Rule.bridge_nn q14 q13 true q76 q99) :); have q101 := (@Iff.mp (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q2) q57 q100 :); (Mist.Rule.bridge_pn q2 q6 false q51 q56 q101 :) :);
     have q103 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q95 q102) :); have q104 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q17 4 q8 37 rfl rfl) (Tropic.Step.of_zero Mist.kit q8 true q103) :);
     have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q61 q83) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) q104 :); have q115 := (fun
     (q110 : Tropic.Good Mist.kit false false q3) => have q111 := (Tropic.Step.prod_sign Mist.kit q3 q15 q16 (@Eq.refl ℝ q16) true false (Tropic.Step.of_zero Mist.kit q3 true q110) q54 :); have q112 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true q77) q111 :); have q113 := (Mist.Rule.bridge_nn q12 q14 true q58 (Mist.Rule.bridge_nn q14 q13 true q76 q112) :);
     have q114 := (@Iff.mp (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q2) q57 q113 :); (Mist.Rule.bridge_pn q2 q6 false q51 q56 q114 :) :); have q121 := (fun (q116 : Tropic.Good Mist.kit false false q15) =>
     have q117 := (Tropic.Step.prod_sign Mist.kit q3 q15 q16 (@Eq.refl ℝ q16) false true (And.left q86) (Tropic.Step.of_zero Mist.kit q15 true q116) :); have q118 := (@Iff.mpr (Tropic.Good Mist.kit true true q13)
     (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true q77) q117 :); have q119 := (Mist.Rule.bridge_nn q12 q14 true q58 (Mist.Rule.bridge_nn q14 q13 true q76 q118) :); have q120 := (@Iff.mp
     (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q2) q57 q119 :); (Mist.Rule.bridge_pn q2 q6 false q51 q56 q120 :) :); have q122 := (Tropic.Step.prod_nz Mist.kit q3 q15 q16 rfl q115 q121 :);
     have q123 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q15)) (Real.log q16)) false (Mist.Rule.log_mul _ _ _ rfl q122) :); have q124 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
     (@Tropic.spot_intro _ q17 21 _ 37 rfl rfl) q123 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) q109 (Tropic.Pack.spot (Nat.pow 37 21)) q124 :); have q126 := (Mist.Rule.bridge_eq _ _
     (Tropic.Op.maxComp Mist.kit q11 q13 q59) :); have q127 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q13)) true q126 :); have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 18))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q66 q127) _ q125 :); have q129 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q74 _ q105) _ q128 :); have q132 := (fun (q130 : Tropic.Good Mist.kit true true q6) =>
     Tropic.Step.prod_nz _ _ _ _ rfl q95 q102 (Tropic.Step.sign_zero _ _ q56 q130) :); (Tropic.Lin.finish Mist.kit q17 true q9 true (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.spot_intro Mist.kit q17 6 q9 37 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 6)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18))
     (Tropic.Pack.spot (Nat.pow 37 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 22))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.spot (Nat.pow 37 21))))) q129 0 (@Tropic.checked _ q17 _ 37 rfl rfl)
     (Mist.Rule.bridge_s q2 q6 false q51 q132) :) :); have q135 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q134) :); have q140 := (fun (q49 : Tropic.Good Mist.kit true true q4) => have q136 := (@Iff.mpr
     (Tropic.Good Mist.kit false false q10) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q10 1 rfl) (Tropic.Step.sign_zero _ _ q55 q49) :); have q137 := (Mist.Rule.bridge_nn q11 q10 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q11 q10) (@disp_nsmul X qi1 w qi2 h n x hx)) (Tropic.Step.of_zero _ _ true q136) :); have q138 := (Mist.Rule.bridge_nn q12 q14 true q58 (Mist.Rule.bridge_nn q14 q11 true q135 q137) :); have q139 := (@Iff.mp
     (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q2) q57 q138 :); (Mist.Rule.bridge_pn q2 q6 false q51 q56 q139 :) :); have q141 := (Mist.Rule.bridge_l q5 q4 false (Tropic.Op.maxY Mist.kit q3 q4) q140 :);
     have q144 := (fun (q142 : Tropic.Good Mist.kit false false q5) => Mist.Rule.bridge_np q5 q4 false (Tropic.Op.maxY Mist.kit q3 q4) q140 (Tropic.Step.of_zero _ _ true q142) :); have q150 := (fun
     (q145 : Tropic.Good Mist.kit false false q4) => have q146 := (Tropic.Step.of_zero _ _ true (@Iff.mpr _ _ (Tropic.Step.pow_zero_link Mist.kit q4 q10 1 rfl) q145) :); have q147 := (Mist.Rule.bridge_nn q11 q10 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q11 q10) (@disp_nsmul X qi1 w qi2 h n x hx)) q146 :); have q148 := (Mist.Rule.bridge_nn q12 q14 true q58 (Mist.Rule.bridge_nn q14 q11 true q135 q147) :); have q149 := (@Iff.mp (Tropic.Good Mist.kit true true q12)
     (Tropic.Good Mist.kit true true q2) q57 q148 :); (Mist.Rule.bridge_pn q2 q6 false q51 q56 q149 :) :); have q151 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q144 q150) :);
     have q152 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q17 4 q8 37 rfl rfl) (Tropic.Step.of_zero Mist.kit q8 true q151) :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 0))
     (Tropic.Lin.ofGood _ _ true q9 false _ _ q18 q141) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) q152 :); have q156 := (fun (q154 : Tropic.Good Mist.kit true true q11) => Mist.Rule.bridge_pn q2 q6 false q51 q56 (@Iff.mp _ _ q57
     (@Mist.Rule.bridge_nn q12 q14 _ q58 (@Mist.Rule.bridge_nn q14 q11 _ q135 q154))) :); have q157 := (Mist.Rule.bridge_lr q11 q10 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q11 q10) (@disp_nsmul X qi1 w qi2 h n x hx)) q156 :);
     have q158 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q134) :); have q159 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q11)) true q158 :); have q160 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q40 q159) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) q109 :); have q161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 9))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q32 q157) _ q160 :); have q162 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q48 _ q153) _ q161 :); have q165 := (fun (q163 : Tropic.Good Mist.kit true true q6) =>
     Tropic.Step.prod_nz _ _ _ _ rfl q144 q150 (Tropic.Step.sign_zero _ _ q56 q163) :); (Tropic.Lin.finish Mist.kit q17 true q9 true (Tropic.Pack.spot (Nat.pow 37 6)) (@Tropic.spot_intro _ _ 6 _ 37 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))))))
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.spot
                                                                                           (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 2))))
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 37 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))))
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 37 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 13)))
                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 37 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))))) q162 0 (@Tropic.checked _ q17 _ 37 rfl rfl)
                                                                                           (Mist.Rule.bridge_s q2 q6 false q51 q165) :)
   exact Classical.byContradiction q167)

end SAV.AV.MetricInput
