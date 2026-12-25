-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Green.World
public import OAI.NumberTheory.ShaFiniteness.Green.Defined
public import OAI.NumberTheory.RankCircuits.EC.Ratio
public import OAI.NumberTheory.RankCircuits.EC.Metric

/-!
# Multiplicative local Green function

Conventions at the origin, parallelogram defect, and base change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

open Real

variable (E : Geo) (w : World)

@[simp] lemma green_zero : green E w 0 = 1 := if_pos rfl

lemma green_of_ne {P} (h : P ≠ 0) : green E w P = E.delta w P := if_neg h

@[simp] lemma green_neg (P) : green E w (-P) = green E w P := by
  rcases eq_or_ne P 0 with rfl|h
  · rw [neg_zero]
  rw [green_of_ne E w (neg_ne_zero.mpr h), green_of_ne E w h, E.delta_neg]

lemma green_pos (P) : 0 < green E w P := by
  rcases eq_or_ne P 0 with rfl|h
  · simp
  · rw [green_of_ne E w h]; exact E.delta_pos w h

lemma green_le (P) : green E w P ≤ E.slack w := by
  rcases eq_or_ne P 0 with rfl|h
  · rw [green_zero]; exact E.one_le_slack _
  · rw [green_of_ne E w h]; exact E.delta_le ..

lemma v_lead (x) :
    w.v (E.T.lead x) = green E w (pr x) * exp (E.logN w (pr x)) := by
  rcases eq_or_ne (pr x) 0 with h|h
  · rw [E.T.lead_of_period h, w.v_eps h, h]; simp
  · rw [E.T.lead_of_ne h, E.metric, green_of_ne E w h]

def chordLift (x y) :=
  E.T.lead (x+y) * E.T.lead (x-y) / (E.T.lead x ^ 2 * E.T.lead y ^ 2)

/-- Parallelogram defect for green, in the leading-coefficient chart. -/
def chord (P Q : Pt) : ℂ := chordLift E P.up Q.up

@[simp] lemma chord_ne (P Q) : chord E P Q ≠ 0 := by simp [chord,chordLift]

private lemma chordMatch (g : AutC) (x y : E.Match g) :
    g (chordLift E (E.first x) (E.first y)) = chordLift E (E.second x) (E.second y) := by
  unfold chordLift
  simp only [← map_add, ← map_sub, map_div₀, map_mul, map_pow, E.lead_ratio]
  rw [mul_mul_mul_comm, E.ratio_parallelogram]
  (apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.prove
   case hx => (with_reducible repeat' first | exact _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.one 1 | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.mul | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.div | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.inv | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.nat_pow | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.int_pow | exact _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.atom _)
   case hy => (with_reducible repeat' first | exact _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.one 1 | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.mul | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.div | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.inv | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.nat_pow | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.int_pow | exact _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.atom _)
   · intro; ring1
   simp [div_eq_zero_iff, pow_eq_zero_iff', _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.int_pow_eq_zero,
     or_and_right, or_assoc, or_left_comm, or_comm])

lemma chord_pr (x y) :
    chord E (pr x) (pr y) =
      E.T.lead (x+y) * E.T.lead (x-y) / (E.T.lead x ^ 2 * E.T.lead y ^ 2) :=
  chordMatch E 1 ⟨((pr x).up,x),(E.auto_one _).trans (pr_up _)⟩
    ⟨((pr y).up,y),(E.auto_one _).trans (pr_up _)⟩

lemma map_chord (g : AutC) (P Q) :
    g (chord E P Q) = chord E (E.auto g P) (E.auto g Q) := by
  refine chordMatch E g ⟨(P.up,(E.auto g P).up),?_⟩ ⟨(Q.up,(E.auto g Q).up),?_⟩ <;>
    change E.auto g (pr _) = pr _ <;> simp

lemma chord_mem {K : Amb} {P Q} (hp : P ∈ Defined E K) (hq : Q ∈ Defined E K) :
    chord E P Q ∈ K :=
  mem_iff_fixed.mpr fun g hg => by rw [map_chord,hp g hg,hq g hg]

set_option maxHeartbeats 4000000 in
lemma green_chord (P Q) :
    green E w (P+Q) * green E w (P-Q) =
    w.v (chord E P Q) * green E w P ^ 2 * green E w Q ^ 2 := by
  obtain ⟨x,rfl⟩ := pr_surjective P
  obtain ⟨y,rfl⟩ := pr_surjective Q
  simp only [chord_pr, map_div₀, map_mul, map_pow, v_lead, map_add, map_sub]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe pr x
   let q3 := DFunLike.coe pr y
   let q4 := q2 + q3
   let q5 := green E w q4
   let q6 := green E w (q2 - q3)
   let q7 := rexp (E.logN w q4)
   let q8 := rexp (E.logN w (q2 - q3))
   let q9 := green E w q2
   let q10 := rexp (E.logN w q2)
   let q11 := green E w q3
   let q12 := rexp (E.logN w q3)
   let q13 := log q5
   let q14 := log q6
   let q15 : ℝ := Tropic.Op.add Mist.kit q13 q14
   let q16 : ℝ := Tropic.Op.mul Mist.kit q5 q6
   let q17 := log q16
   let q18 : ℝ := Tropic.Op.sub Mist.kit q15 q17
   let q19 : ℝ := Tropic.Op.mul Mist.kit q5 q7
   let q20 := log q19
   let q21 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13 (log q7)) q20
   let q22 : ℝ := Tropic.Op.mul Mist.kit q6 q8
   let q23 := log q22
   let q24 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q14 (log q8)) q23
   let q25 : ℝ := Tropic.Op.mul Mist.kit q19 q22
   let q26 := log q25
   let q27 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q20 q23) q26
   let q28 : ℝ := Tropic.Op.mul Mist.kit q9 q10
   let q29 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q9) (log q10)) (log q28)
   let q30 : ℝ := Tropic.Op.pow Mist.kit q28 2
   let q31 : ℝ := Tropic.Op.mul Mist.kit q11 q12
   let q32 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q11) (log q12)) (log q31)
   let q33 : ℝ := Tropic.Op.pow Mist.kit q31 2
   let q34 : ℝ := Tropic.Op.mul Mist.kit q30 q33
   let q35 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q30) (log q33)) (log q34)
   let q36 : ℝ := Tropic.Op.inv Mist.kit q34
   let q37 : ℝ := Tropic.Step.zero Mist.kit
   let q38 : ℝ := Tropic.Op.add Mist.kit q26 (log q36)
   let q39 : ℝ := Tropic.Op.div Mist.kit q25 q34
   let q40 := log q39
   let q41 : ℝ := Tropic.Op.sub Mist.kit q38 q40
   let q42 : ℝ := Tropic.Op.pow Mist.kit q9 2
   let q43 : ℝ := Tropic.Op.add Mist.kit q40 (log q42)
   let q44 : ℝ := Tropic.Op.mul Mist.kit q39 q42
   let q45 := log q44
   let q46 : ℝ := Tropic.Op.sub Mist.kit q43 q45
   let q47 : ℝ := Tropic.Op.pow Mist.kit q11 2
   let q48 : ℝ := Tropic.Op.add Mist.kit q45 (log q47)
   let q49 : ℝ := Tropic.Op.mul Mist.kit q44 q47
   let q50 := log q49
   let q51 : ℝ := Tropic.Op.sub Mist.kit q48 q50
   let q52 : ℝ := Tropic.Op.sub Mist.kit q17 q50
   let q53 : (Tropic.Basis Mist.kit) := { base := 131, env := Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q13) (Tropic.fork Mist.kit 1 (fun h => q14)
                                            fun h => q15)) (Tropic.fork Mist.kit 3 (fun h => q18) (Tropic.fork Mist.kit 4 (fun h => q17) fun h => log q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => E.logN w q4)
                                            (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q13 (log q7)) fun h => q21)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q20) fun h => log q8) (Tropic.fork Mist.kit 11
                                            (fun h => E.logN w (q2 - q3)) fun h => Tropic.Op.add Mist.kit q14 (log q8))))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13 (fun h => q24) (Tropic.fork Mist.kit 14
                                            (fun h => q23) fun h => Tropic.Op.add Mist.kit q20 q23)) (Tropic.fork Mist.kit 16 (fun h => q27) (Tropic.fork Mist.kit 17 (fun h => q26) fun h => log q10))) (Tropic.fork Mist.kit 21
                                            (Tropic.fork Mist.kit 19 (fun h => E.logN w q2) (Tropic.fork Mist.kit 20 (fun h => log q9) fun h => Tropic.Op.add Mist.kit (log q9) (log q10))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22
                                            (fun h => q29) fun h => log q28) (Tropic.fork Mist.kit 24 (fun h => log q30) fun h => log q12))))) (Tropic.fork Mist.kit 38 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 28
     (Tropic.fork Mist.kit 26 (fun h => E.logN w q3) (Tropic.fork Mist.kit 27 (fun h => log q11) fun h => Tropic.Op.add Mist.kit (log q11) (log q12))) (Tropic.fork Mist.kit 29 (fun h => q32) (Tropic.fork Mist.kit 30 (fun h => log q31)
     fun h => log q33))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.add Mist.kit (log q30) (log q33)) (Tropic.fork Mist.kit 33 (fun h => q35) fun h => log q34)) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
     (fun h => log q36) fun h => q37) (Tropic.fork Mist.kit 37 (fun h => q38) fun h => q41)))) (Tropic.fork Mist.kit 44 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 39 (fun h => q40) (Tropic.fork Mist.kit 40 (fun h => log q42) fun h =>
     q43)) (Tropic.fork Mist.kit 42 (fun h => q46) (Tropic.fork Mist.kit 43 (fun h => q45) fun h => log q47))) (Tropic.fork Mist.kit 47 (Tropic.fork Mist.kit 45 (fun h => q48) (Tropic.fork Mist.kit 46 (fun h => q51) fun h => q50))
     (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q52) fun h => Tropic.Op.add Mist.kit (E.logN w q4) (E.logN w (q2 - q3))) (Tropic.fork Mist.kit 50 (fun h => Tropic.Op.add Mist.kit (E.logN w q2) (E.logN w q3)) fun h =>
     Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) (Tropic.Op.add Mist.kit (E.logN w q2) (E.logN w q3))))))) }
   have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q53 0 q13 131 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 1 q14 131 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 2 q15 131 rfl rfl) (@Eq.refl ℝ q15)
   have q55 := Tropic.Lin.radd Mist.kit q53 q18 (Tropic.Pack.spot (Nat.pow 131 3)) (Tropic.spot_intro Mist.kit q53 3 q18 131 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 131 4)) (Tropic.spot_intro Mist.kit q53 4 q17 131 rfl rfl) q15
     (Tropic.Pack.spot (Nat.pow 131 2)) (Tropic.spot_intro Mist.kit q53 2 q15 131 rfl rfl) (Tropic.Op.subRow Mist.kit q15 q17)
   have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q54) _ q55
   have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.req _ q53 _ _ (@Tropic.spot_intro _ q53 5 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 6 _ 131 rfl rfl) (@log_exp _))) _ (@Tropic.Lin.radd _ q53 q13 _
     (Tropic.spot_intro Mist.kit q53 0 q13 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 5 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 7 _ 131 rfl rfl) rfl)
   have q58 := Tropic.spot_intro Mist.kit q53 7 (Tropic.Op.add Mist.kit q13 (log q7)) 131 rfl rfl
   have q59 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q13 (log q7)) q20
   have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q53 8 q21 131 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 9 q20 131 rfl rfl) _ _ q58 q59
   have q61 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q53 _ _ (@Tropic.spot_intro _ q53 10 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 11 _ 131 rfl rfl) (@log_exp _))
   have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q60) _ q61
   have q63 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q53 1 q14 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 10 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 12 _ 131 rfl rfl) rfl
   have q64 := Tropic.spot_intro Mist.kit q53 13 q24 131 rfl rfl
   have q65 := Tropic.spot_intro Mist.kit q53 14 q23 131 rfl rfl
   have q66 := Tropic.spot_intro Mist.kit q53 12 (Tropic.Op.add Mist.kit q14 (log q8)) 131 rfl rfl
   have q67 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q14 (log q8)) q23
   have q68 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q64 _ _ q65 _ _ q66 q67)
   have q69 := Tropic.Lin.rzPlus _ _ _ q62 _ (Tropic.Lin.rzPlus _ _ _ q63 _ q68)
   have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q56 _ q57) _ q69
   have q71 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q53 9 q20 131 rfl rfl) _ _ q65 _ _ (@Tropic.spot_intro _ q53 15 _ 131 rfl rfl) rfl
   have q72 := Tropic.spot_intro Mist.kit q53 16 q27 131 rfl rfl
   have q73 := Tropic.spot_intro Mist.kit q53 17 q26 131 rfl rfl
   have q74 := Tropic.spot_intro Mist.kit q53 15 (Tropic.Op.add Mist.kit q20 q23) 131 rfl rfl
   have q75 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q20 q23) q26
   have q76 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q72 _ _ q73 _ _ q74 q75)
   have q77 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.radd _ q53 _ _ (@Tropic.spot_intro _ q53 20 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 18 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q53 21 _ 131 rfl rfl) rfl)) 2
   have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q53 _ (@Tropic.Lin.req _ q53 _ _ (@Tropic.spot_intro _ q53 18 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 19 _ 131 rfl rfl) (@log_exp _)) 2) _ q77
   have q79 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q71 _ q76) _ q78
   have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q53 _ (@Tropic.Lin.radd _ q53 q29 _ (@Tropic.spot_intro _ q53 22 q29 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 23 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 21 _ 131 rfl rfl)
     (@Tropic.Op.subRow _ _ _)) 2) _ (@Tropic.Lin.rscale _ q53 _ _ (@Tropic.spot_intro _ q53 24 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 23 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q28 2))
   have q81 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.radd _ q53 _ _ (@Tropic.spot_intro _ q53 27 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 25 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q53 28 _ 131 rfl rfl) rfl)) 2
   have q82 := Tropic.Lin.rzPlus _ _ _ q81 _ (@Tropic.Lin.rzTimes _ q53 _ (@Tropic.Lin.radd _ q53 q32 _ (@Tropic.spot_intro _ q53 29 q32 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 30 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q53 28 _ 131 rfl rfl) (@Tropic.Op.subRow _ _ _)) 2)
   have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q53 _ (@Tropic.Lin.req _ q53 _ _ (@Tropic.spot_intro _ q53 25 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 26 _ 131 rfl rfl) (@log_exp _)) 2) _ q82
   have q84 := Tropic.Lin.rzPlus _ _ _ q79 _ (Tropic.Lin.rzPlus _ _ _ q80 _ q83)
   have q85 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ q53 _ _ (@Tropic.spot_intro _ q53 31 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 30 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q31 2)) _ (@Tropic.Lin.rzNeg _ q53 _
     (@Tropic.Lin.radd _ q53 _ _ (@Tropic.spot_intro _ q53 24 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 31 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 32 _ 131 rfl rfl) rfl))
   have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q53 q35 _ (@Tropic.spot_intro _ q53 33 q35 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 34 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 32 _ 131 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
     (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.radd _ q53 _ _ (@Tropic.spot_intro _ q53 35 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 34 _ 131 rfl rfl) q37 _ (@Tropic.spot_intro _ q53 36 q37 131 rfl rfl) (@Mist.Rule.log_inv q34)))
   have q87 := Tropic.spot_intro Mist.kit q53 37 q38 131 rfl rfl
   have q88 := Tropic.Lin.radd _ _ _ _ q73 _ _ (@Tropic.spot_intro _ q53 35 _ 131 rfl rfl) _ _ q87 rfl
   have q89 := Tropic.spot_intro Mist.kit q53 38 q41 131 rfl rfl
   have q90 := Tropic.spot_intro Mist.kit q53 39 q40 131 rfl rfl
   have q91 := Tropic.Lin.radd Mist.kit q53 q41 (Tropic.Pack.spot (Nat.pow 131 38)) q89 q40 (Tropic.Pack.spot (Nat.pow 131 39)) q90 q38 (Tropic.Pack.spot (Nat.pow 131 37)) q87 (Tropic.Op.subRow Mist.kit q38 q40)
   have q92 := Tropic.Lin.rzNeg Mist.kit q53 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 38)) (Tropic.Pack.spot (Nat.pow 131 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 37)))) q91
   have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.rscale _ q53 _ _ (@Tropic.spot_intro _ q53 40 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 20 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q9 2))) _
     (@Tropic.Lin.radd _ q53 q40 _ q90 _ _ (@Tropic.spot_intro _ q53 40 _ 131 rfl rfl) q43 _ (@Tropic.spot_intro _ q53 41 q43 131 rfl rfl) rfl)
   have q94 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q88 _ q92) _ q93
   have q95 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q85 _ q86) _ q94
   have q96 := Tropic.spot_intro Mist.kit q53 42 q46 131 rfl rfl
   have q97 := Tropic.spot_intro Mist.kit q53 43 q45 131 rfl rfl
   have q98 := Tropic.spot_intro Mist.kit q53 41 q43 131 rfl rfl
   have q99 := Tropic.Lin.radd Mist.kit q53 q46 (Tropic.Pack.spot (Nat.pow 131 42)) q96 q45 (Tropic.Pack.spot (Nat.pow 131 43)) q97 q43 (Tropic.Pack.spot (Nat.pow 131 41)) q98 (Tropic.Op.subRow Mist.kit q43 q45)
   have q100 := Tropic.Lin.rzNeg Mist.kit q53 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 42)) (Tropic.Pack.spot (Nat.pow 131 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 41)))) q99
   have q101 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ q53 _ _ (@Tropic.spot_intro _ q53 44 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 27 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q11 2))
   have q102 := Tropic.spot_intro Mist.kit q53 45 q48 131 rfl rfl
   have q103 := Tropic.Lin.radd _ _ _ _ q97 _ _ (@Tropic.spot_intro _ q53 44 _ 131 rfl rfl) _ _ q102 rfl
   have q104 := Tropic.spot_intro Mist.kit q53 46 q51 131 rfl rfl
   have q105 := Tropic.spot_intro Mist.kit q53 47 q50 131 rfl rfl
   have q106 := Tropic.Lin.radd Mist.kit q53 q51 (Tropic.Pack.spot (Nat.pow 131 46)) q104 q50 (Tropic.Pack.spot (Nat.pow 131 47)) q105 q48 (Tropic.Pack.spot (Nat.pow 131 45)) q102 (Tropic.Op.subRow Mist.kit q48 q50)
   have q107 := Tropic.Lin.rzNeg Mist.kit q53 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 46)) (Tropic.Pack.spot (Nat.pow 131 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 45)))) q106
   have q108 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q100 _ q101) _ (Tropic.Lin.rzPlus _ _ _ q103 _ q107)
   have q109 := Tropic.spot_intro Mist.kit q53 48 q52 131 rfl rfl
   have q110 := Tropic.Lin.radd _ _ _ _ q109 _ _ q105 _ _ (Tropic.spot_intro Mist.kit q53 4 q17 131 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q50)
   have q111 := Tropic.Lin.rzPlus _ _ _ q110 _ (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.radd _ q53 _ _ (@Tropic.spot_intro _ q53 6 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 11 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q53 49 _ 131 rfl rfl) rfl))
   have q112 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.rscale _ q53 _ _ (@Tropic.spot_intro _ q53 51 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 50 _ 131 rfl rfl) 1 2 (@Mist.Rule.scaleLeft _ _ 2 rfl))) _
     (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.req _ q53 _ _ (@Tropic.spot_intro _ q53 49 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 51 _ 131 rfl rfl) (@Geo.quadratic E w q2 q3)))
   have q113 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q53 _ (@Tropic.Lin.radd _ q53 _ _ (@Tropic.spot_intro _ q53 19 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 26 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q53 50 _ 131 rfl rfl) rfl) 2) _ q112
   have q114 := Tropic.Lin.rzPlus _ _ _ q108 _ (Tropic.Lin.rzPlus _ _ _ q111 _ q113)
   have q115 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q70 _ q84) _ (Tropic.Lin.rzPlus _ _ _ q95 _ q114)
   have q116 := Tropic.spot_intro Mist.kit q53 36 q37 131 rfl rfl
   have q117 := Tropic.Step.of_zero Mist.kit q37 true (@Eq.refl ℝ q37)
   have q120 := fun (q118 : Tropic.Good Mist.kit false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good Mist.kit true true q5) (Tropic.Op.ltNot Mist.kit q37 q5) (green_pos E w q4) (Tropic.Step.of_zero Mist.kit q5 true q118)
   have q123 := fun (q121 : Tropic.Good Mist.kit false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) (Tropic.Op.ltNot Mist.kit q37 q6) (green_pos E w (q2 - q3)) (Tropic.Step.of_zero Mist.kit q6 true q121)
   have q124 := Tropic.Step.prod_nz Mist.kit q5 q6 q16 rfl q120 q123
   have q125 := Tropic.Step.of_zero Mist.kit q18 true (Mist.Rule.log_mul _ _ _ rfl q124)
   have q126 := Tropic.Lin.ofGood _ _ _ q52 _ _ _ (Tropic.spot_intro Mist.kit q53 3 q18 131 rfl rfl) q125
   have q127 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 36))) (Tropic.Lin.ofGood _ _ _ q52 _ _ _ q116 q117) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 3))) q126
   have q128 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q52 _ q115) _ q127
   have q131 := fun (q129 : Tropic.Good Mist.kit false false q7) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q7 true q129)
   have q132 := Tropic.Step.prod_nz Mist.kit q5 q7 q19 rfl q120 q131
   have q133 := Tropic.Step.of_zero Mist.kit q21 false (Mist.Rule.log_mul _ _ _ rfl q132)
   have q134 := Tropic.Lin.ofGood _ _ _ q52 _ _ _ (Tropic.spot_intro Mist.kit q53 8 q21 131 rfl rfl) q133
   have q137 := fun (q135 : Tropic.Good Mist.kit false false q8) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q8 true q135)
   have q138 := Tropic.Step.prod_nz Mist.kit q6 q8 q22 rfl q123 q137
   have q139 := Tropic.Step.of_zero Mist.kit q24 false (Mist.Rule.log_mul _ _ _ rfl q138)
   have q140 := Tropic.Step.prod_nz Mist.kit q19 q22 q25 (@Eq.refl ℝ q25) q132 q138
   have q141 := Tropic.Step.of_zero Mist.kit q27 false (Mist.Rule.log_mul _ _ _ rfl q140)
   have q142 := Tropic.Lin.ofGood Mist.kit q53 true q52 false q27 (Tropic.Pack.spot (Nat.pow 131 16)) q72 q141
   have q143 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 131 13)) (Tropic.Lin.ofGood _ _ _ q52 _ _ _ q64 q139) (Tropic.Pack.spot (Nat.pow 131 16)) q142
   have q144 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 131 8)) q134 _ q143
   have q145 := Tropic.spot_intro Mist.kit q53 22 q29 131 rfl rfl
   have q148 := fun (q146 : Tropic.Good Mist.kit false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good Mist.kit true true q9) (Tropic.Op.ltNot Mist.kit q37 q9) (green_pos E w q2) (Tropic.Step.of_zero Mist.kit q9 true q146)
   have q151 := fun (q149 : Tropic.Good Mist.kit false false q10) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q10 true q149)
   have q152 := Tropic.Step.prod_nz Mist.kit q9 q10 q28 rfl q148 q151
   have q153 := Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q152)
   have q154 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 22))) (Tropic.Lin.ofGood _ _ _ q52 _ _ _ q145 q153) 2
   have q155 := Tropic.spot_intro Mist.kit q53 29 q32 131 rfl rfl
   have q158 := fun (q156 : Tropic.Good Mist.kit false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good Mist.kit true true q11) (Tropic.Op.ltNot Mist.kit q37 q11) (green_pos E w q3) (Tropic.Step.of_zero Mist.kit q11 true q156)
   have q161 := fun (q159 : Tropic.Good Mist.kit false false q12) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q12 true q159)
   have q162 := Tropic.Step.prod_nz Mist.kit q11 q12 q31 rfl q158 q161
   have q163 := Tropic.Step.of_zero Mist.kit q32 true (Mist.Rule.log_mul _ _ _ rfl q162)
   have q164 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 29))) (Tropic.Lin.ofGood _ _ _ q52 _ _ _ q155 q163) 2
   have q165 := Tropic.spot_intro Mist.kit q53 33 q35 131 rfl rfl
   have q167 := Tropic.Step.pow_zero_link Mist.kit q28 q30 1 (@Eq.refl ℝ q30)
   have q170 := fun (q166 : Tropic.Good Mist.kit false false q30) => have q168 := (@Iff.mp (Tropic.Good Mist.kit false false q30) (Tropic.Good Mist.kit false false q28) q167 q166 :);
     (Tropic.Step.prod_nz Mist.kit q9 q10 q28 (@Eq.refl ℝ q28) q148 q151 q168 :)
   have q172 := Tropic.Step.pow_zero_link Mist.kit q31 q33 1 (@Eq.refl ℝ q33)
   have q175 := fun (q171 : Tropic.Good Mist.kit false false q33) => have q173 := (@Iff.mp (Tropic.Good Mist.kit false false q33) (Tropic.Good Mist.kit false false q31) q172 q171 :);
     (Tropic.Step.prod_nz Mist.kit q11 q12 q31 (@Eq.refl ℝ q31) q158 q161 q173 :)
   have q176 := Tropic.Step.prod_nz Mist.kit q30 q33 q34 (@Eq.refl ℝ q34) q170 q175
   have q177 := Tropic.Step.of_zero Mist.kit q35 true (Mist.Rule.log_mul _ _ _ rfl q176)
   have q178 := Tropic.Lin.plus _ _ _ _ _ q164 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 33))) (Tropic.Lin.ofGood _ _ _ q52 _ _ _ q165 q177)
   have q180 := Tropic.Step.inv_good Mist.kit q34 q36 (@Eq.refl ℝ q36) false false
   have q182 := fun (q179 : Tropic.Good Mist.kit false false q36) => Tropic.Step.prod_nz Mist.kit q30 q33 q34 (@Eq.refl ℝ q34) q170 q175 (Iff.mp q180 q179)
   have q183 := Tropic.Step.prod_nz Mist.kit q25 q36 q39 (Tropic.Op.divRow Mist.kit q25 q34) q140 q182
   have q184 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q25 q34) q183
   have q185 := Tropic.Lin.ofGood _ _ _ q52 _ _ _ q89 (Tropic.Step.of_zero Mist.kit q41 false q184)
   have q189 := fun (q186 : Tropic.Good Mist.kit false false q42) => have q187 := (@Iff.mp (Tropic.Good Mist.kit false false q42) (Tropic.Good Mist.kit false false q9) (Tropic.Step.pow_zero_link Mist.kit q9 q42 1 rfl) q186 :);
     (@Iff.mp (0 < q9) (¬Tropic.Good Mist.kit true true q9) (Tropic.Op.ltNot Mist.kit q37 q9) (green_pos E w q2) (Tropic.Step.of_zero Mist.kit q9 true q187) :)
   have q190 := Tropic.Step.prod_nz Mist.kit q39 q42 q44 (@Eq.refl ℝ q44) q183 q189
   have q191 := Tropic.Step.of_zero Mist.kit q46 false (Mist.Rule.log_mul _ _ _ rfl q190)
   have q195 := fun (q192 : Tropic.Good Mist.kit false false q47) => have q193 := (@Iff.mp (Tropic.Good Mist.kit false false q47) (Tropic.Good Mist.kit false false q11) (Tropic.Step.pow_zero_link Mist.kit q11 q47 1 rfl) q192 :);
     (@Iff.mp (0 < q11) (¬Tropic.Good Mist.kit true true q11) (Tropic.Op.ltNot Mist.kit q37 q11) (green_pos E w q3) (Tropic.Step.of_zero Mist.kit q11 true q193) :)
   have q196 := Tropic.Step.prod_nz Mist.kit q44 q47 q49 (@Eq.refl ℝ q49) q190 q195
   have q197 := Tropic.Step.of_zero Mist.kit q51 false (Mist.Rule.log_mul _ _ _ rfl q196)
   have q198 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 131 42)) (Tropic.Lin.ofGood _ _ _ q52 _ _ _ q96 q191) (Tropic.Pack.spot (Nat.pow 131 46)) (Tropic.Lin.ofGood _ _ _ q52 _ _ _ q104 q197)
   have q199 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 131 38)) q185 _ q198
   have q200 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q154 _ q178) _ q199
   have q201 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q128 _ q144) _ q200
   let q203 : ℝ := Tropic.Op.sub Mist.kit q16 q49
   have q208 := fun (q206 : ¬Tropic.Good Mist.kit true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good Mist.kit true true q5) (Tropic.Op.ltNot Mist.kit q37 q5) (green_pos E w q4) (Tropic.Step.sign_cover _ _ q206)
   have q211 := fun (q209 : ¬Tropic.Good Mist.kit true false q7) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q209)
   have q212 := Tropic.Step.prod_sign _ _ _ q19 rfl _ _ (Classical.byContradiction q208) (Classical.byContradiction q211)
   have q215 := fun (q213 : ¬Tropic.Good Mist.kit true false q6) => @Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) (Tropic.Op.ltNot Mist.kit q37 q6) (green_pos E w (q2 - q3)) (Tropic.Step.sign_cover _ _ q213)
   have q218 := fun (q216 : ¬Tropic.Good Mist.kit true false q8) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q216)
   have q219 := Tropic.Step.prod_sign _ _ _ q22 rfl _ _ (Classical.byContradiction q215) (Classical.byContradiction q218)
   have q220 := Tropic.Step.prod_sign _ _ _ _ rfl false false q212 q219
   have q221 := Tropic.Step.inv_good Mist.kit q34 q36 (@Eq.refl ℝ q36) true false
   have q222 := Tropic.Step.prod_sign _ _ _ _ rfl false false (Tropic.Step.pow_even Mist.kit q28 q30 1 rfl) (Tropic.Step.pow_even Mist.kit q31 q33 1 rfl)
   have q223 := Tropic.Step.prod_sign _ _ _ q39 (Tropic.Op.divRow Mist.kit q25 q34) false _ q220 (Iff.mpr q221 q222)
   have q224 := Tropic.Step.prod_sign _ _ _ _ rfl false false q223 (Tropic.Step.pow_even Mist.kit q9 q42 1 rfl)
   have q225 := Tropic.Step.prod_sign _ _ _ _ rfl false false q224 (Tropic.Step.pow_even Mist.kit q11 q47 1 rfl)
   have q227 := fun (q205 : Tropic.Good Mist.kit true true q49) => Tropic.Step.prod_nz Mist.kit q44 q47 q49 (@Eq.refl ℝ q49) q190 q195 (Tropic.Step.sign_zero _ _ q225 q205)
   have q229 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q53 _ _ (@Tropic.spot_intro _ q53 5 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 6 _ 131 rfl rfl) (@log_exp _)) _ (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.radd _ q53 q13 _
     (Tropic.spot_intro Mist.kit q53 0 q13 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 5 _ 131 rfl rfl) _ _ q58 rfl))
   have q230 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q53 _ q54 _ (@Tropic.Lin.rzNeg _ q53 _ q55)) _ q229
   have q231 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q53 _ q60 _ (@Tropic.Lin.req _ q53 _ _ (@Tropic.spot_intro _ q53 10 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 11 _ 131 rfl rfl) (@log_exp _))) _ (@Tropic.Lin.rzPlus _ q53 _
     (@Tropic.Lin.rzNeg _ q53 _ q63) _ (Tropic.Lin.radd _ _ _ _ q64 _ _ q65 _ _ q66 q67))
   have q232 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.req _ q53 _ _ (@Tropic.spot_intro _ q53 18 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 19 _ 131 rfl rfl) (@log_exp _))) 2
   have q233 := Tropic.Lin.rzPlus _ _ _ q232 _ (@Tropic.Lin.rzTimes _ q53 _ (@Tropic.Lin.radd _ q53 _ _ (@Tropic.spot_intro _ q53 20 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 18 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q53 21 _ 131 rfl rfl) rfl) 2)
   have q234 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q53 _ (@Tropic.Lin.rzNeg _ q53 _ q71) _ (Tropic.Lin.radd _ _ _ _ q72 _ _ q73 _ _ q74 q75)) _ q233
   have q235 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.radd _ q53 q29 _ q145 _ _ (@Tropic.spot_intro _ q53 23 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 21 _ 131 rfl rfl) (@Tropic.Op.subRow _ _ _))) 2
   have q236 := Tropic.Lin.rzPlus _ _ _ q235 _ (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.rscale _ q53 _ _ (@Tropic.spot_intro _ q53 24 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 23 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q28 2)))
   have q237 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.req _ q53 _ _ (@Tropic.spot_intro _ q53 25 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 26 _ 131 rfl rfl) (@log_exp _))) 2
   have q238 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.radd _ q53 q32 _ q155 _ _ (@Tropic.spot_intro _ q53 30 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 28 _ 131 rfl rfl) (@Tropic.Op.subRow _ _ _))) 2
   have q239 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q53 _ (@Tropic.Lin.radd _ q53 _ _ (@Tropic.spot_intro _ q53 27 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 25 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q53 28 _ 131 rfl rfl) rfl) 2) _ q238
   have q240 := Tropic.Lin.rzPlus _ _ _ q236 _ (Tropic.Lin.rzPlus _ _ _ q237 _ q239)
   have q241 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q230 _ q231) _ (Tropic.Lin.rzPlus _ _ _ q234 _ q240)
   have q242 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.rscale _ q53 _ _ (@Tropic.spot_intro _ q53 31 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 30 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q31 2))) _
     (@Tropic.Lin.radd _ q53 _ _ (@Tropic.spot_intro _ q53 24 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 31 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 32 _ 131 rfl rfl) rfl)
   have q243 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.radd _ q53 q35 _ q165 _ _ (@Tropic.spot_intro _ q53 34 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 32 _ 131 rfl rfl) (@Tropic.Op.subRow _ _ _))) _
     (@Tropic.Lin.radd _ q53 _ _ (@Tropic.spot_intro _ q53 35 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 34 _ 131 rfl rfl) q37 _ q116 (@Mist.Rule.log_inv q34))
   have q244 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ q53 _ _ (@Tropic.spot_intro _ q53 40 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 20 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q9 2)) _ (@Tropic.Lin.rzNeg _ q53 _
     (@Tropic.Lin.radd _ q53 q40 _ q90 _ _ (@Tropic.spot_intro _ q53 40 _ 131 rfl rfl) q43 _ q98 rfl))
   have q245 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q53 _ (@Tropic.Lin.rzNeg _ q53 _ q88) _ q91) _ q244
   have q246 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q242 _ q243) _ q245
   have q247 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q53 _ q99 _ (@Tropic.Lin.rscale _ q53 _ _ (@Tropic.spot_intro _ q53 44 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 27 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q11 2))) _
     (@Tropic.Lin.rzPlus _ q53 _ (@Tropic.Lin.rzNeg _ q53 _ q103) _ q106)
   have q248 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q53 _ (@Tropic.Lin.radd _ q53 _ _ (@Tropic.spot_intro _ q53 19 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 26 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q53 50 _ 131 rfl rfl) rfl)) 2
   have q249 := Tropic.Lin.rzPlus _ _ _ q248 _ (@Tropic.Lin.rzPlus _ q53 _ (@Tropic.Lin.rscale _ q53 _ _ (@Tropic.spot_intro _ q53 51 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 50 _ 131 rfl rfl) 1 2 (@Mist.Rule.scaleLeft _ _ 2 rfl)) _
     (@Tropic.Lin.req _ q53 _ _ (@Tropic.spot_intro _ q53 49 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 51 _ 131 rfl rfl) (@Geo.quadratic E w q2 q3)))
   have q250 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q53 _ (@Tropic.Lin.rzNeg _ q53 _ q110) _ (@Tropic.Lin.radd _ q53 _ _ (@Tropic.spot_intro _ q53 6 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q53 11 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q53 49 _ 131 rfl rfl) rfl)) _ q249
   have q251 := Tropic.Lin.rzPlus _ _ _ q246 _ (Tropic.Lin.rzPlus _ _ _ q247 _ q250)
   have q252 := Tropic.Lin.ofZero _ _ true q52 _ (Tropic.Lin.rzPlus _ _ _ q241 _ q251)
   have q253 := Tropic.Step.of_zero Mist.kit q37 false (@Eq.refl ℝ q37)
   have q254 := Tropic.Step.of_zero Mist.kit q18 false (Mist.Rule.log_mul _ _ _ rfl q124)
   have q255 := Tropic.Lin.ofGood Mist.kit q53 true q52 false q18 (Tropic.Pack.spot (Nat.pow 131 3)) (Tropic.spot_intro Mist.kit q53 3 q18 131 rfl rfl) q254
   have q256 := Tropic.Lin.plus Mist.kit q53 true q52 (Tropic.Pack.spot (Nat.pow 131 36)) (Tropic.Lin.ofGood _ _ _ q52 _ _ _ q116 q253) (Tropic.Pack.spot (Nat.pow 131 3)) q255
   have q257 := Tropic.Step.of_zero Mist.kit q21 true (Mist.Rule.log_mul _ _ _ rfl q132)
   have q258 := Tropic.Lin.ofGood Mist.kit q53 true q52 true q21 (Tropic.Pack.spot (Nat.pow 131 8)) (Tropic.spot_intro Mist.kit q53 8 q21 131 rfl rfl) q257
   have q259 := Tropic.Step.of_zero Mist.kit q24 true (Mist.Rule.log_mul _ _ _ rfl q138)
   have q260 := Tropic.Lin.ofGood Mist.kit q53 true q52 true q24 (Tropic.Pack.spot (Nat.pow 131 13)) q64 q259
   have q261 := Tropic.Step.of_zero Mist.kit q27 true (Mist.Rule.log_mul _ _ _ rfl q140)
   have q262 := Tropic.Lin.ofGood Mist.kit q53 true q52 true q27 (Tropic.Pack.spot (Nat.pow 131 16)) q72 q261
   have q263 := Tropic.Lin.plus Mist.kit q53 true q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 13))) q260 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 16))) q262
   have q264 := Tropic.Lin.plus Mist.kit q53 true q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 8))) q258 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 131 16)))) q263
   have q265 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q252 _ q256) _ q264
   have q266 := Tropic.Step.of_zero Mist.kit q29 false (Mist.Rule.log_mul _ _ _ rfl q152)
   have q267 := Tropic.Lin.ofGood Mist.kit q53 true q52 false q29 (Tropic.Pack.spot (Nat.pow 131 22)) q145 q266
   have q268 := Tropic.Lin.times Mist.kit q53 true q52 (Tropic.Pack.spot (Nat.pow 131 22)) q267 2
   have q269 := Tropic.Step.of_zero Mist.kit q32 false (Mist.Rule.log_mul _ _ _ rfl q162)
   have q270 := Tropic.Lin.ofGood Mist.kit q53 true q52 false q32 (Tropic.Pack.spot (Nat.pow 131 29)) q155 q269
   have q271 := Tropic.Lin.times Mist.kit q53 true q52 (Tropic.Pack.spot (Nat.pow 131 29)) q270 2
   have q272 := Tropic.Step.of_zero Mist.kit q35 false (Mist.Rule.log_mul _ _ _ rfl q176)
   have q273 := Tropic.Lin.ofGood Mist.kit q53 true q52 false q35 (Tropic.Pack.spot (Nat.pow 131 33)) q165 q272
   have q274 := Tropic.Lin.plus Mist.kit q53 true q52 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 29)) 2) q271 (Tropic.Pack.spot (Nat.pow 131 33)) q273
   have q275 := Tropic.Lin.ofGood Mist.kit q53 true q52 true q41 (Tropic.Pack.spot (Nat.pow 131 38)) q89 (Tropic.Step.of_zero Mist.kit q41 true q184)
   have q276 := Tropic.Step.of_zero Mist.kit q46 true (Mist.Rule.log_mul _ _ _ rfl q190)
   have q277 := Tropic.Lin.ofGood Mist.kit q53 true q52 true q46 (Tropic.Pack.spot (Nat.pow 131 42)) q96 q276
   have q278 := Tropic.Step.of_zero Mist.kit q51 true (Mist.Rule.log_mul _ _ _ rfl q196)
   have q279 := Tropic.Lin.ofGood Mist.kit q53 true q52 true q51 (Tropic.Pack.spot (Nat.pow 131 46)) q104 q278
   have q280 := Tropic.Lin.plus Mist.kit q53 true q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 42))) q277 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 46))) q279
   have q281 := Tropic.Lin.plus Mist.kit q53 true q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 38))) q275 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 42))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 131 46)))) q280
   have q282 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q268 _ q274) _ q281
   have q284 := fun (q228 : ¬Tropic.Good Mist.kit true true q52) => Tropic.Lin.finish Mist.kit q53 true q52 true (Tropic.Pack.spot (Nat.pow 131 48)) q109 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 0)) (Tropic.Pack.spot (Nat.pow 131 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 2))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 3)) (Tropic.Pack.spot (Nat.pow 131 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 131 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 0)) (Tropic.Pack.spot (Nat.pow 131 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 131 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 8)) (Tropic.Pack.spot (Nat.pow 131 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 7))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 1)) (Tropic.Pack.spot
     (Nat.pow 131 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 13)) (Tropic.Pack.spot (Nat.pow 131 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 131 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 9)) (Tropic.Pack.spot (Nat.pow 131 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 131 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 16)) (Tropic.Pack.spot (Nat.pow 131 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 15))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 19))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 131 20)) (Tropic.Pack.spot (Nat.pow 131 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 21)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 131 22)) (Tropic.Pack.spot (Nat.pow 131 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 21))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 24)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 23)) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 25)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 131 26))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 27)) (Tropic.Pack.spot (Nat.pow 131 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 28)))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 29)) (Tropic.Pack.spot (Nat.pow 131 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 28))))) 2)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 30)) 2))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 24)) (Tropic.Pack.spot (Nat.pow 131 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 33)) (Tropic.Pack.spot (Nat.pow 131 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 35))
     (Tropic.Pack.spot (Nat.pow 131 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 36)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 17))
     (Tropic.Pack.spot (Nat.pow 131 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 37))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 38)) (Tropic.Pack.spot (Nat.pow 131 39))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 131 37))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 40)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 20)) 2))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 39)) (Tropic.Pack.spot (Nat.pow 131 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 41)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 42)) (Tropic.Pack.spot (Nat.pow 131 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 41)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 131 44)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 27)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 43)) (Tropic.Pack.spot
     (Nat.pow 131 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 45))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 46)) (Tropic.Pack.spot (Nat.pow 131 47))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 131 45)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 48)) (Tropic.Pack.spot (Nat.pow 131 47))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 131 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 6)) (Tropic.Pack.spot (Nat.pow 131 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 49))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 19)) (Tropic.Pack.spot (Nat.pow 131 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 50))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 51)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 50)) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 49)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 131 51)))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 36)) (Tropic.Pack.spot (Nat.pow 131 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 8))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 131 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 22)) 2) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 131 29)) 2) (Tropic.Pack.spot (Nat.pow 131 33)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 38))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 42)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 46))))))) (Tropic.Lin.plus _ _ _ _ _ q265 _ q282) 0 (@Tropic.checked _ q53 _ 131 rfl rfl) q228
   have q286 := fun (q204 : ¬Tropic.Good Mist.kit true true q203) => Mist.Rule.bridge_s _ _ false q204 q227 (Classical.byContradiction q284)
   have q291 := Tropic.Step.prod_sign _ _ _ q16 rfl _ _ (Classical.byContradiction q208) (Classical.byContradiction q215)
   have q293 := fun (q290 : Tropic.Good Mist.kit true true q16) => Tropic.Step.prod_nz Mist.kit q5 q6 q16 rfl q120 q123 (Tropic.Step.sign_zero _ _ q291 q290)
   have q295 := fun (q1 : (¬q5 * q6 = q5 * q7 * (green E w (q2 - q3) * q8) / ((q9 * q10) ^ 2 * (q11 * q12) ^ 2) * q9 ^ 2 * q11 ^ 2 :)) => have q289 := (fun (q202 : Tropic.Good Mist.kit true false q203) =>
     have q287 := (Tropic.Step.sign_zero _ _ q202 (Classical.byContradiction q286) :); have q288 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q203) (Tropic.Op.eqSub Mist.kit q16 q49) q287 :); (q1 q288 :) :);
     (Tropic.Lin.finish Mist.kit q53 true q52 false (Tropic.Pack.spot (Nat.pow 131 48)) (@Tropic.spot_intro _ _ 48 _ 131 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 0)) (Tropic.Pack.spot (Nat.pow 131 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 2)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 3)) (Tropic.Pack.spot (Nat.pow 131 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 131 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 0)) (Tropic.Pack.spot (Nat.pow 131 5))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 131 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 8)) (Tropic.Pack.spot (Nat.pow 131 9))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 131 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 131 1)) (Tropic.Pack.spot (Nat.pow 131 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 13))
        (Tropic.Pack.spot (Nat.pow 131 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 12)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 9))
        (Tropic.Pack.spot (Nat.pow 131 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 16)) (Tropic.Pack.spot (Nat.pow 131 17)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 15)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 19)))) 2) (Tropic.Pack.times
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 20)) (Tropic.Pack.spot (Nat.pow 131 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 21))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 22)) (Tropic.Pack.spot (Nat.pow 131 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 21)))) 2) (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 131 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 23)) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 25)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 131 26)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 27)) (Tropic.Pack.spot (Nat.pow 131 25))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 131 28))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 29)) (Tropic.Pack.spot (Nat.pow 131 30))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 131 28)))) 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 131 30)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 24)) (Tropic.Pack.spot (Nat.pow 131 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 32)))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 33)) (Tropic.Pack.spot (Nat.pow 131 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 32)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 131 35)) (Tropic.Pack.spot (Nat.pow 131 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 36))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 131 17)) (Tropic.Pack.spot (Nat.pow 131 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 37)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 38)) (Tropic.Pack.spot
        (Nat.pow 131 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 37)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 40)) 1) (Tropic.Pack.swap (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 131 20)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 39)) (Tropic.Pack.spot (Nat.pow 131 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 41))))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 42)) (Tropic.Pack.spot (Nat.pow 131 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 41)))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 44)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 27)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 131 43)) (Tropic.Pack.spot (Nat.pow 131 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 45)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 46))
        (Tropic.Pack.spot (Nat.pow 131 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 45))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 48)) (Tropic.Pack.spot
        (Nat.pow 131 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 6)) (Tropic.Pack.spot (Nat.pow 131 11))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 131 49)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 19)) (Tropic.Pack.spot (Nat.pow 131 26))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 131 50)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 51)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 50)) 2)))) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 49)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 51))))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 36))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 131 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 8)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 13)) (Tropic.Pack.spot (Nat.pow 131 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 22))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 29))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 33))))) (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 131 38)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 42)) (Tropic.Pack.spot (Nat.pow 131 46)))))) q201 0 (@Tropic.checked _ q53 _ 131 rfl rfl) (Mist.Rule.bridge_sr q16 q49 false q289 q293) :)
   exact Classical.byContradiction q295)

lemma log_green_chord (P Q) :
    log (green E w (P+Q)) + log (green E w (P-Q)) =
    log (w.v (chord E P Q)) + 2 * (log (green E w P) + log (green E w Q)) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := green E w (P + Q)
   let q3 := green E w (P - Q)
   let q4 := log q2 + log q3
   let q5 := log (DFunLike.coe (World.v w) (chord E P Q))
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q7 := green E w P
   let q8 := green E w Q
   let q9 := q5 + 2 * (log q7 + log q8)
   let q10 := Tropic.Op.add Mist.kit (log q2) (log q3)
   let q11 := Tropic.Op.mul Mist.kit q2 q3
   let q12 := Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) (chord E P Q)) (Tropic.Op.pow Mist.kit q7 2)
   let q13 := log q12
   let q14 := Tropic.Op.mul Mist.kit q12 (Tropic.Op.pow Mist.kit q8 2)
   let q15 := Tropic.Op.sub Mist.kit q10 (Tropic.Op.add Mist.kit q5 (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) (Tropic.Op.add Mist.kit (log q7) (log q8))))
   let q16 : (Tropic.Basis Mist.kit) := { base := 49, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log q2) fun h => log q3) (Tropic.fork Mist.kit 2 (fun h => q10)
                                            (Tropic.fork Mist.kit 3 (fun h => log q7) fun h => log q8))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit (log q7) (log q8)) fun h => q5)
                                            (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) (Tropic.Op.add Mist.kit (log q7) (log q8))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit q5
                                            (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) (Tropic.Op.add Mist.kit (log q7) (log q8)))) fun h => Tropic.Op.sub Mist.kit q10 (log q11))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
     (Tropic.fork Mist.kit 10 (fun h => log q11) fun h => log (Tropic.Op.pow Mist.kit q7 2)) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit q5 (log (Tropic.Op.pow Mist.kit q7 2))) (Tropic.fork Mist.kit 13 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (log (Tropic.Op.pow Mist.kit q7 2))) q13) fun h => q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => log (Tropic.Op.pow Mist.kit q8 2)) fun h =>
     Tropic.Op.add Mist.kit q13 (log (Tropic.Op.pow Mist.kit q8 2))) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13 (log (Tropic.Op.pow Mist.kit q8 2))) (log q14)) (Tropic.fork Mist.kit 18 (fun h =>
     log q14) fun h => q15)))) }
   have q17 := Tropic.spot_intro Mist.kit q16 3 (log q7) 49 rfl rfl
   have q18 := Tropic.spot_intro Mist.kit q16 4 (log q8) 49 rfl rfl
   have q19 := Tropic.spot_intro Mist.kit q16 5 (Tropic.Op.add Mist.kit (log q7) (log q8)) 49 rfl rfl
   have q20 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (log q7) (log q8))
   have q21 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q20) 2
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 6 q5 49 rfl rfl) _ _ (@Tropic.spot_intro _ q16 7 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ q16 8 _ 49 rfl rfl) rfl
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 49 rfl rfl) rfl)) _
     (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
   have q24 := Tropic.spot_intro Mist.kit q16 0 (log q2) 49 rfl rfl
   have q25 := Tropic.spot_intro Mist.kit q16 1 (log q3) 49 rfl rfl
   have q26 := Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ (Tropic.spot_intro Mist.kit q16 2 q10 49 rfl rfl) rfl
   have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.radd _ q16 _ _ (@Tropic.spot_intro _ q16 9 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ q16 10 _ 49 rfl rfl) q10 _
     (Tropic.spot_intro Mist.kit q16 2 q10 49 rfl rfl) (@Tropic.Op.subRow _ q10 _)))
   have q28 := Tropic.spot_intro Mist.kit q16 11 (log (Tropic.Op.pow Mist.kit q7 2)) 49 rfl rfl
   have q29 := Tropic.Lin.rscale _ _ _ _ q28 _ _ q17 _ _ (Mist.Rule.log_pow q7 2)
   have q30 := Tropic.Lin.rzPlus _ _ _ q29 _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.radd _ q16 q5 _ (Tropic.spot_intro Mist.kit q16 6 q5 49 rfl rfl) _ _ q28 _ _ (@Tropic.spot_intro _ q16 12 _ 49 rfl rfl) rfl))
   have q31 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q30)
   have q32 := Tropic.spot_intro Mist.kit q16 15 (log (Tropic.Op.pow Mist.kit q8 2)) 49 rfl rfl
   have q33 := Tropic.Lin.rscale _ _ _ _ q32 _ _ q18 _ _ (Mist.Rule.log_pow q8 2)
   have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.radd _ q16 q13 _ (@Tropic.spot_intro _ q16 14 q13 49 rfl rfl) _ _ q32 _ _ (@Tropic.spot_intro _ q16 16 _ 49 rfl rfl) rfl))
   have q35 := Tropic.spot_intro Mist.kit q16 13 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (log (Tropic.Op.pow Mist.kit q7 2))) q13) 49 rfl rfl
   have q36 := Tropic.spot_intro Mist.kit q16 12 (Tropic.Op.add Mist.kit q5 (log (Tropic.Op.pow Mist.kit q7 2))) 49 rfl rfl
   have q37 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q5 (log (Tropic.Op.pow Mist.kit q7 2))) q13
   have q38 := Tropic.Lin.radd _ _ _ _ q35 _ _ (Tropic.spot_intro Mist.kit q16 14 q13 49 rfl rfl) _ _ q36 q37
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q16 _ _ (@Tropic.spot_intro _ q16 17 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ q16 18 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ q16 16 _ 49 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
     (@Tropic.Lin.req _ q16 _ _ (@Tropic.spot_intro _ q16 10 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ q16 18 _ 49 rfl rfl) (@Mist.Rule.eq_log q11 q14 (@green_chord E w P Q)))
   have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.rscale _ q16 _ _ (@Tropic.spot_intro _ q16 7 _ 49 rfl rfl) _ _ q19 1 2 (@Mist.Rule.scaleLeft _ _ 2 rfl))) _ (@Tropic.Lin.radd _ q16 q15 _
     (@Tropic.spot_intro _ q16 19 q15 49 rfl rfl) _ _ (@Tropic.spot_intro _ q16 8 _ 49 rfl rfl) q10 _ (Tropic.spot_intro Mist.kit q16 2 q10 49 rfl rfl) (@Tropic.Op.subRow _ q10 _))
   have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q38 _ q34) _ (Tropic.Lin.rzPlus _ _ _ q39 _ q40)
   have q42 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q41)
   have q44 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
   have q46 := fun (q43 : Tropic.Good Mist.kit false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q44 (green_pos E w (P + Q)) (Tropic.Step.of_zero Mist.kit q2 true q43)
   have q48 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q3
   have q50 := fun (q47 : Tropic.Good Mist.kit false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q48 (green_pos E w (P - Q)) (Tropic.Step.of_zero Mist.kit q3 true q47)
   have q51 := Tropic.Step.prod_nz Mist.kit q2 q3 q11 rfl q46 q50
   have q52 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q10 (log q11)) false (Mist.Rule.log_mul _ _ _ rfl q51)
   have q53 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro _ q16 9 _ 49 rfl rfl) q52
   have q54 := Tropic.Lin.plus _ _ _ _ _ q42 (Tropic.Pack.spot (Nat.pow 49 9)) q53
   have q58 := fun (q56 : ¬Tropic.Good Mist.kit true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q44 (green_pos E w (P + Q)) (Tropic.Step.sign_cover _ _ q56)
   have q61 := fun (q59 : ¬Tropic.Good Mist.kit true false q3) => @Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q48 (green_pos E w (P - Q)) (Tropic.Step.sign_cover _ _ q59)
   have q62 := Tropic.Step.prod_sign _ _ _ q11 rfl _ _ (Classical.byContradiction q58) (Classical.byContradiction q61)
   have q66 := fun (q55 : Tropic.Good Mist.kit false false q12) => have q63 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl ℝ q14) q55 :); have q64 := (@Iff.mpr (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q14)
     (Mist.Rule.eq_sign _ _ true (green_chord E w P Q)) (Tropic.Step.of_zero _ _ true q63) :); (Tropic.Step.prod_nz Mist.kit q2 q3 q11 (@Eq.refl ℝ q11) q46 q50 (Tropic.Step.sign_zero _ _ q62 q64) :)
   have q67 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (log (Tropic.Op.pow Mist.kit q7 2))) q13) true (Mist.Rule.log_mul _ _ _ rfl q66)
   have q71 := fun (q68 : Tropic.Good Mist.kit false false q14) => have q69 := (@Iff.mpr (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true (green_chord E w P Q))
     (Tropic.Step.of_zero _ _ true q68) :); (Tropic.Step.prod_nz Mist.kit q2 q3 q11 (@Eq.refl ℝ q11) q46 q50 (Tropic.Step.sign_zero _ _ q62 q69) :)
   have q72 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13 (log (Tropic.Op.pow Mist.kit q8 2))) (log q14)) true (Mist.Rule.log_mul _ _ _ rfl q71)
   have q73 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro _ q16 17 _ 49 rfl rfl) q72
   have q74 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q35 q67) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17))) q73
   have q77 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzPlus _ q16 _ (@Tropic.Lin.rzTimes _ q16 _ (@Tropic.Lin.rzNeg _ q16 _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q20)) 2) _ (@Tropic.Lin.rzNeg _ q16 _ q22))
   have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q16 _ (@Tropic.Lin.rzNeg _ q16 _ q26) _ (@Tropic.Lin.radd _ q16 _ _ (@Tropic.spot_intro _ q16 9 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ q16 10 _ 49 rfl rfl) q10 _
     (Tropic.spot_intro Mist.kit q16 2 q10 49 rfl rfl) (@Tropic.Op.subRow _ q10 _))) _ (@Tropic.Lin.rzPlus _ q16 _ (@Tropic.Lin.rzNeg _ q16 _ q29) _ (@Tropic.Lin.radd _ q16 q5 _
     (Tropic.spot_intro Mist.kit q16 6 q5 49 rfl rfl) _ _ q28 _ _ q36 rfl))
   have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q16 _ q38) _ (@Tropic.Lin.rzPlus _ q16 _ (@Tropic.Lin.rzNeg _ q16 _ q33) _ (@Tropic.Lin.radd _ q16 q13 _ (Tropic.spot_intro Mist.kit q16 14 q13 49 rfl rfl) _ _ q32 _ _
     (@Tropic.spot_intro _ q16 16 _ 49 rfl rfl) rfl))
   have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.radd _ q16 _ _ (@Tropic.spot_intro _ q16 17 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ q16 18 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ q16 16 _ 49 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.req _ q16 _ _ (@Tropic.spot_intro _ q16 10 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ q16 18 _ 49 rfl rfl) (@Mist.Rule.eq_log q11 q14 (green_chord E w P Q))))
   have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ q16 _ _ (@Tropic.spot_intro _ q16 7 _ 49 rfl rfl) _ _ q19 1 2 (@Mist.Rule.scaleLeft _ _ 2 rfl)) _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.radd _ q16 q15 _
     (Tropic.spot_intro Mist.kit q16 19 q15 49 rfl rfl) _ _ (@Tropic.spot_intro _ q16 8 _ 49 rfl rfl) q10 _ (Tropic.spot_intro Mist.kit q16 2 q10 49 rfl rfl) (@Tropic.Op.subRow _ q10 _)))
   have q82 := Tropic.Lin.rzPlus _ _ _ q79 _ (Tropic.Lin.rzPlus _ _ _ q80 _ q81)
   have q83 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q77 _ q78) _ q82
   have q84 := Tropic.spot_intro Mist.kit q16 9 (Tropic.Op.sub Mist.kit q10 (log q11)) 49 rfl rfl
   have q85 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q10 (log q11)) true (Mist.Rule.log_mul _ _ _ rfl q51)
   have q86 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q83) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q84 q85)
   have q87 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (log (Tropic.Op.pow Mist.kit q7 2))) q13) false (Mist.Rule.log_mul _ _ _ rfl q66)
   have q88 := Tropic.spot_intro Mist.kit q16 17 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13 (log (Tropic.Op.pow Mist.kit q8 2))) (log q14)) 49 rfl rfl
   have q89 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13 (log (Tropic.Op.pow Mist.kit q8 2))) (log q14)) false (Mist.Rule.log_mul _ _ _ rfl q71)
   have q90 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q35 q87) (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q88 q89)
   have q92 := fun (q76 : ¬Tropic.Good Mist.kit true true q15) => Tropic.Lin.finish Mist.kit q16 true q15 true (Tropic.Pack.spot (Nat.pow 49 19)) (Tropic.spot_intro Mist.kit q16 19 q15 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 5))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 9)) (Tropic.Pack.spot (Nat.pow 49 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 49 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot
     (Nat.pow 49 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 18)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 5)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 19))
     (Tropic.Pack.spot (Nat.pow 49 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot
     (Nat.pow 49 17)))) (Tropic.Lin.plus _ _ _ _ _ q86 _ q90) 0 (@Tropic.checked _ q16 _ 49 rfl rfl) q76
   have q97 := fun (q1 : ¬q4 = q9) => have q95 := (fun (q75 : Tropic.Good Mist.kit true false q15) => have q93 := (Tropic.Step.sign_zero _ _ q75 (Classical.byContradiction q92) :); have q94 := (@Iff.mpr (q4 = q9)
     (Tropic.Good Mist.kit false false q15) (@Tropic.Op.eqSub _ q10 _) q93 :); (q1 q94 :) :); (Tropic.Lin.finish Mist.kit q16 true q15 false (Tropic.Pack.spot (Nat.pow 49 19)) (@Tropic.spot_intro _ _ 19 _ 49 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                 (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 49 5)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.spot (Nat.pow 49 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0))
                                                                                                 (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 49 9)) (Tropic.Pack.spot (Nat.pow 49 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))))) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                 (Nat.pow 49 3)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot
                                                                                                 (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12))))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 49 4)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14))
                                                                                                 (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 49 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18)))))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 7)) 1) (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 19))
                                                                                                 (Tropic.Pack.spot (Nat.pow 49 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))))))) (Tropic.Pack.spot (Nat.pow 49 9)))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17)))))
                                                                                                 (Tropic.Lin.plus _ _ _ _ _ q54 _ q74) 0 (@Tropic.checked _ q16 _ 49 rfl rfl) q95 :)
   exact Classical.byContradiction q97)

lemma green_xy (P) :
    let z := green E w P ^ 2 * max 1 (w.v (E.T.x P))
    z ≤ E.slack w ∧ 1 ≤ E.slack w * z := by
  rcases eq_or_ne P 0 with rfl|h
  · simpa using E.one_le_slack w
  · rw [green_of_ne E w h]; exact E.delta_x w h

lemma nonpos_of_quadratic {A : Type*} [AddCommGroup A] {f : A → ℝ}
    (hq : Quadratic f) {c : ℝ} (h : ∀ x, f x ≤ c) (x : A) : f x ≤ 0 := by
  by_contra! e
  obtain ⟨n,hn⟩ := exists_nat_gt (c / f x)
  have hn2 : (n:ℝ) ≤ n^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  exact ((div_lt_iff₀ e).mp (hn.trans_le hn2)).not_ge
    (by rw [← hq.nsmul]; exact h _)

variable {E w}

lemma green_transport {w' : World} {g : AutC} {K : Amb}
    (h : ∀ x ∈ K, w'.v (g x) = w.v x) {P} (hp : P ∈ Defined E K) :
    green E w' (E.auto g P) = green E w P := by
  let f (x : Defined E K) := log (green E w' (E.auto g x)) - log (green E w x)
  have hq : Quadratic f := by
    intro x y
    have ht := log_green_chord E w' (E.auto g x) (E.auto g y)
    rw [← map_chord,h _ (chord_mem E x.property y.property)] at ht
    simp only [f, AddSubgroup.coe_add, AddSubgroupClass.coe_sub, map_add, map_sub]
    linarith [log_green_chord E w x y]
  let c := log (E.slack w') + log (E.slack w)
  have bd (x : Defined E K) : f x ≤ c ∧ - f x ≤ c := by
    have ht := green_xy E w' (E.auto g x)
    rw [E.auto_x,h _ (mem_defined.mp x.property).1] at ht
    dsimp [f,c]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := green E w' (DFunLike.coe (E.auto g) x.val)
     let q3 := log q2
     let q4 := green E w x.val
     let q5 := log q4
     let q6 := q3 - q5
     let q7 := Geo.slack E w'
     let q8 := log q7
     let q9 := Geo.slack E w
     let q10 := log q9
     let q11 := Tropic.Op.add Mist.kit q8 q10
     let q12 := Tropic.Op.pow Mist.kit q2 2
     let q13 := Tropic.Step.one Mist.kit
     let q14 := DFunLike.coe (World.v w) (Theta.x E.T x.val)
     let q15 := Tropic.Op.sup Mist.kit q13 q14
     let q16 := log q15
     let q17 := Tropic.Op.add Mist.kit (log q12) q16
     let q18 := Tropic.Op.mul Mist.kit q12 q15
     let q19 := log q18
     let q20 := Tropic.Op.sub Mist.kit q17 q19
     let q21 := Tropic.Op.mul Mist.kit q7 q18
     let q22 := log q21
     let q23 := Tropic.Op.pow Mist.kit q4 2
     let q24 := Tropic.Op.add Mist.kit (log q23) q16
     let q25 := Tropic.Op.mul Mist.kit q23 q15
     let q26 := log q25
     let q27 := Tropic.Op.sub Mist.kit q24 q26
     let q28 := Tropic.Op.mul Mist.kit q9 q25
     let q29 := log q28
     let q30 := Tropic.Op.sub Mist.kit q3 q5
     let q31 := Tropic.Op.sub Mist.kit q30 q11
     let q32 := Tropic.Op.sub Mist.kit (Tropic.Op.neg Mist.kit q30) q11
     let q33 : (Tropic.Basis Mist.kit) := { base := 155, env := Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q8) (Tropic.fork Mist.kit 1 (fun h => q10) fun h => q11))
                                              (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => log q12) fun h => q3) (Tropic.fork Mist.kit 5 (fun h => q16) fun h => q17))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8
                                              (Tropic.fork Mist.kit 7 (fun h => q20) fun h => q19) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit q19 q8) fun h => Tropic.Op.add Mist.kit q8 q19)) (Tropic.fork Mist.kit 12
                                              (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 q19) q22) fun h => q22) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (log q13) q22) fun h =>
                                              log q13)))) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => log q23) fun h => q5) (Tropic.fork Mist.kit 17 (fun h => q24) fun h =>
       q27)) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.add Mist.kit q10 q26) (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q10 q26) q29) fun h => q29)))
       (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (log q13) q29) fun h => Tropic.Op.sub Mist.kit (log q13) q10) (Tropic.fork Mist.kit 25 (fun h => q30) fun h => q31))
       (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit q26 q10) fun h => Tropic.Op.neg Mist.kit q30) (Tropic.fork Mist.kit 29 (fun h => Tropic.Step.zero Mist.kit) fun h => q32)))) }
     have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 0 q8 155 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 1 q10 155 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 2 q11 155 rfl rfl) (@Eq.refl ℝ q11)
     have q35 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q34) 4
     have q36 := Tropic.Lin.rzPlus _ _ _ q35 _ (@Tropic.Lin.rzTimes _ q33 _ (@Tropic.Lin.rscale _ q33 _ _ (@Tropic.spot_intro _ q33 3 _ 155 rfl rfl) q3 _ (@Tropic.spot_intro _ q33 4 q3 155 rfl rfl) 1 2 (@Mist.Rule.log_pow q2 2)) 2)
     have q37 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 3 _ 155 rfl rfl) q16 _ (@Tropic.spot_intro _ q33 5 q16 155 rfl rfl) q17 _
       (@Tropic.spot_intro _ q33 6 q17 155 rfl rfl) rfl)) 2
     have q38 := Tropic.Lin.radd Mist.kit q33 q20 (Tropic.Pack.spot (Nat.pow 155 7)) (Tropic.spot_intro Mist.kit q33 7 q20 155 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 155 8)) (Tropic.spot_intro Mist.kit q33 8 q19 155 rfl rfl) q17
       (Tropic.Pack.spot (Nat.pow 155 6)) (Tropic.spot_intro Mist.kit q33 6 q17 155 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q19)
     have q39 := Tropic.Lin.rzTimes Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 7)) (Tropic.Pack.spot (Nat.pow 155 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 6)))) q38 2
     have q40 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q39)
     have q41 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q33 9 _ 155 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 0 q8 155 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 8 q19 155 rfl rfl) (Tropic.Op.subRow Mist.kit q19 q8)
     have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 0 q8 155 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 8 q19 155 rfl rfl) _ _ (@Tropic.spot_intro _ q33 10 _ 155 rfl rfl) rfl
     have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q41 3) _ q42
     have q44 := Tropic.spot_intro Mist.kit q33 12 q22 155 rfl rfl
     have q45 := Tropic.spot_intro Mist.kit q33 11 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 q19) q22) 155 rfl rfl
     have q46 := Tropic.spot_intro Mist.kit q33 10 (Tropic.Op.add Mist.kit q8 q19) 155 rfl rfl
     have q47 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q8 q19) q22
     have q48 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q45 _ _ q44 _ _ q46 q47)
     have q49 := Tropic.spot_intro Mist.kit q33 14 (log q13) 155 rfl rfl
     have q50 := Tropic.spot_intro Mist.kit q33 13 (Tropic.Op.sub Mist.kit (log q13) q22) 155 rfl rfl
     have q51 := Tropic.Lin.radd _ _ _ _ q50 _ _ q44 _ _ q49 (Tropic.Op.subRow Mist.kit (log q13) q22)
     have q52 := Tropic.Lin.rzPlus _ _ _ q43 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q51)
     have q53 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.rscale _ q33 _ _ (@Tropic.spot_intro _ q33 15 _ 155 rfl rfl) q5 _ (@Tropic.spot_intro _ q33 16 q5 155 rfl rfl) 1 2 (@Mist.Rule.log_pow q4 2))) 2
     have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.rzTimes _ q33 _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 15 _ 155 rfl rfl) q16 _ (@Tropic.spot_intro _ q33 5 q16 155 rfl rfl) q24 _
       (@Tropic.spot_intro _ q33 17 q24 155 rfl rfl) rfl) 2)
     have q55 := Tropic.spot_intro Mist.kit q33 18 q27 155 rfl rfl
     have q56 := Tropic.spot_intro Mist.kit q33 19 q26 155 rfl rfl
     have q57 := Tropic.spot_intro Mist.kit q33 17 q24 155 rfl rfl
     have q58 := Tropic.Lin.radd Mist.kit q33 q27 (Tropic.Pack.spot (Nat.pow 155 18)) q55 q26 (Tropic.Pack.spot (Nat.pow 155 19)) q56 q24 (Tropic.Pack.spot (Nat.pow 155 17)) q57 (Tropic.Op.subRow Mist.kit q24 q26)
     have q59 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 18)) (Tropic.Pack.spot (Nat.pow 155 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 17)))) q58
     have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q59 2) _ (@Tropic.Lin.rzTimes _ q33 _ (@Tropic.Lin.radd _ q33 q10 _ (Tropic.spot_intro Mist.kit q33 1 q10 155 rfl rfl) q26 _ q56 _ _
       (@Tropic.spot_intro _ q33 20 _ 155 rfl rfl) rfl) 2)
     have q61 := Tropic.spot_intro Mist.kit q33 22 q29 155 rfl rfl
     have q62 := Tropic.spot_intro Mist.kit q33 21 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q10 q26) q29) 155 rfl rfl
     have q63 := Tropic.spot_intro Mist.kit q33 20 (Tropic.Op.add Mist.kit q10 q26) 155 rfl rfl
     have q64 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q10 q26) q29
     have q65 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q62 _ _ q61 _ _ q63 q64)
     have q66 := Tropic.spot_intro Mist.kit q33 23 (Tropic.Op.sub Mist.kit (log q13) q29) 155 rfl rfl
     have q67 := Tropic.Lin.radd _ _ _ _ q66 _ _ q61 _ _ q49 (Tropic.Op.subRow Mist.kit (log q13) q29)
     have q68 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q65 2) _ (Tropic.Lin.rzTimes _ _ _ q67 2)
     have q69 := Tropic.spot_intro Mist.kit q33 25 q30 155 rfl rfl
     have q70 := Tropic.Lin.radd _ _ _ _ q69 _ _ (Tropic.spot_intro Mist.kit q33 16 q5 155 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 4 q3 155 rfl rfl) (Tropic.Op.subRow Mist.kit q3 q5)
     have q71 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q70) 4
     have q72 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 q31 _ (@Tropic.spot_intro _ q33 26 q31 155 rfl rfl) q11 _ (Tropic.spot_intro Mist.kit q33 2 q11 155 rfl rfl) q30 _ q69
       (@Tropic.Op.subRow _ q30 q11))) 4
     have q73 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q33 24 _ 155 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 1 q10 155 rfl rfl) _ _ q49 (Tropic.Op.subRow Mist.kit (log q13) q10)
     have q74 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q73 2) _ (Tropic.Lin.rzPlus _ _ _ q71 _ q72)
     have q75 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q54 _ q60) _ (Tropic.Lin.rzPlus _ _ _ q68 _ q74)
     have q76 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q40 _ q52) _ q75
     have q77 := Tropic.Step.of_zero Mist.kit (log q13) false log_one
     have q78 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 155 14)) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q49 q77) 5
     have q79 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q76) _ q78
     have q81 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
     have q84 := fun (q80 : Tropic.Good Mist.kit false false q12) => have q82 := (Tropic.Step.of_zero Mist.kit q2 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ q2 q12 1 rfl) q80) :);
       (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q81 (green_pos E w' (DFunLike.coe (E.auto g) x.val)) q82 :)
     have q87 := fun (q85 : Tropic.Good Mist.kit false false q15) => @Mist.Rule.bridge_np q15 q13 false (Tropic.Op.maxX Mist.kit q13 q14) (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero _ _ true q85)
     have q88 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q84 q87)
     have q89 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro Mist.kit q33 7 q20 155 rfl rfl) (Tropic.Step.of_zero Mist.kit q20 true q88)
     have q90 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 7))) q89 2
     have q92 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Theta.x E.T x.val)
     have q93 := Mist.Rule.bridge_nn q15 q14 false (Tropic.Op.maxY Mist.kit q13 q14) (And.left q92)
     have q94 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q18) false false (Tropic.Step.pow_even Mist.kit q2 q12 1 rfl) q93
     have q96 := fun (q91 : Tropic.Good Mist.kit true true q18) => Tropic.Step.prod_nz _ _ _ _ rfl q84 q87 (Tropic.Step.sign_zero _ _ q94 q91)
     have q97 := Mist.Rule.bridge_lr q18 q7 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q18 q7) (@And.left _ _ ht)) q96
     have q98 := Tropic.Lin.ofGood _ _ true q31 true _ _ (@Tropic.spot_intro _ q33 9 _ 155 rfl rfl) q97
     have q99 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 9))) q98 3
     have q103 := fun (q100 : Tropic.Good Mist.kit false false q7) => have q101 := (Mist.Rule.bridge_nn q18 q7 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q18 q7) (@And.left _ _ ht)) (Tropic.Step.of_zero Mist.kit q7 true q100) :);
       (Tropic.Step.prod_nz _ _ _ _ rfl q84 q87 (Tropic.Step.sign_zero _ _ q94 q101) :)
     have q104 := Tropic.Step.prod_nz Mist.kit q7 q18 q21 (@Eq.refl ℝ q21) q103 (Tropic.Step.prod_nz _ _ _ _ rfl q84 q87)
     have q105 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 q19) q22) false (Mist.Rule.log_mul _ _ _ rfl q104)
     have q106 := Tropic.Lin.plus _ _ _ _ _ q99 (Tropic.Pack.spot (Nat.pow 155 11)) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q45 q105)
     have q107 := Tropic.Lin.plus _ _ _ _ _ q79 _ (Tropic.Lin.plus _ _ _ _ _ q90 _ q106)
     have q108 := Mist.Rule.bridge_lr q13 q21 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 q21) (@And.right _ _ ht)) (Tropic.Step.pos_one Mist.kit)
     have q110 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q4
     have q113 := fun (q109 : Tropic.Good Mist.kit false false q23) => have q111 := (Tropic.Step.of_zero Mist.kit q4 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ q4 q23 1 rfl) q109) :);
       (@Iff.mp (0 < q4) (¬Tropic.Good Mist.kit true true q4) q110 (green_pos E w x.val) q111 :)
     have q114 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q113 q87)
     have q115 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ q55 (Tropic.Step.of_zero Mist.kit q27 false q114)
     have q116 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 155 18)) q115 2
     have q117 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 13))) (Tropic.Lin.ofGood _ _ true q31 true _ _ q50 q108) _ q116
     have q119 := Tropic.Step.prod_sign _ _ _ _ rfl false false (Tropic.Step.pow_even Mist.kit q4 q23 1 rfl) q93
     have q122 := fun (q118 : Tropic.Good Mist.kit false false q9) => have q120 := (Mist.Rule.bridge_nn q25 q9 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q25 q9) (@And.left _ _ (@green_xy E w _))) (Tropic.Step.of_zero Mist.kit q9 true q118) :);
       (Tropic.Step.prod_nz _ _ _ _ rfl q113 q87 (Tropic.Step.sign_zero _ _ q119 q120) :)
     have q123 := Tropic.Step.prod_nz Mist.kit q9 q25 q28 (@Eq.refl ℝ q28) q122 (Tropic.Step.prod_nz _ _ _ _ rfl q113 q87)
     have q124 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q10 q26) q29) false (Mist.Rule.log_mul _ _ _ rfl q123)
     have q125 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 155 21)) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q62 q124) 2
     have q126 := Mist.Rule.bridge_lr q13 q28 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 q28) (@And.right _ _ (@green_xy E w _))) (Tropic.Step.pos_one Mist.kit)
     have q127 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 23))) (Tropic.Lin.ofGood _ _ true q31 true _ _ q66 q126) 2
     have q128 := @Iff.mp (1 ≤ q9) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q9)) (Tropic.Op.leSub Mist.kit q13 q9) (And.left (Geo.slack_basic E w))
     have q129 := Mist.Rule.bridge_lr q13 q9 false q128 (Tropic.Step.pos_one Mist.kit)
     have q130 := Tropic.Lin.ofGood _ _ true q31 true _ _ (@Tropic.spot_intro _ q33 24 _ 155 rfl rfl) q129
     have q131 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 24))) q130 2
     have q132 := Tropic.Lin.plus _ _ _ _ _ q125 _ (Tropic.Lin.plus _ _ _ _ _ q127 _ q131)
     have q133 := Tropic.Lin.plus _ _ _ _ _ q107 _ (Tropic.Lin.plus _ _ _ _ _ q117 _ q132)
     have q136 := Tropic.spot_intro Mist.kit q33 30 q32 155 rfl rfl
     have q137 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.rscale _ q33 _ _ (@Tropic.spot_intro _ q33 3 _ 155 rfl rfl) q3 _ (Tropic.spot_intro Mist.kit q33 4 q3 155 rfl rfl) 1 2 (@Mist.Rule.log_pow q2 2))) 2
     have q138 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q33 _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 3 _ 155 rfl rfl) q16 _ (@Tropic.spot_intro _ q33 5 q16 155 rfl rfl) q17 _
       (Tropic.spot_intro Mist.kit q33 6 q17 155 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzTimes _ q33 _ (@Tropic.Lin.rzNeg _ q33 _ q38) 2)
     have q139 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q35 _ q137) _ q138
     have q140 := Tropic.Lin.rzPlus _ _ _ q139 _ (@Tropic.Lin.rzPlus _ q33 _ (@Tropic.Lin.rzPlus _ q33 _ q41 _ (@Tropic.Lin.rzTimes _ q33 _ q42 3)) _ (@Tropic.Lin.rzPlus _ q33 _ (@Tropic.Lin.rzTimes _ q33 _ q48 3) _
       (@Tropic.Lin.rzTimes _ q33 _ q51 3)))
     have q141 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 15 _ 155 rfl rfl) q16 _ (@Tropic.spot_intro _ q33 5 q16 155 rfl rfl) q24 _ q57 rfl)) 2
     have q142 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q33 _ (@Tropic.Lin.rscale _ q33 _ _ (@Tropic.spot_intro _ q33 15 _ 155 rfl rfl) q5 _ (Tropic.spot_intro Mist.kit q33 16 q5 155 rfl rfl) 1 2
       (@Mist.Rule.log_pow q4 2)) 2) _ q141
     have q143 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q33 27 _ 155 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 1 q10 155 rfl rfl) _ _ q56 (Tropic.Op.subRow Mist.kit q26 q10)
     have q144 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q58 2) _ (Tropic.Lin.rzTimes _ _ _ q143 2)
     have q145 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 28 _ 155 rfl rfl) q30 _ q69 _ _ (@Tropic.spot_intro _ q33 29 _ 155 rfl rfl) (@Tropic.Op.negRow _ q30))) 4
     have q146 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 q32 _ q136 q11 _ (Tropic.spot_intro Mist.kit q33 2 q11 155 rfl rfl) _ _ (@Tropic.spot_intro _ q33 28 _ 155 rfl rfl)
       (@Tropic.Op.subRow _ _ q11))) 4
     have q147 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q33 _ (Tropic.Lin.rzTimes _ _ _ q73 2) _ (@Tropic.Lin.rzTimes _ q33 _ q70 4)) _ (Tropic.Lin.rzPlus _ _ _ q145 _ q146)
     have q148 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q142 _ q144) _ q147
     have q149 := Tropic.Lin.ofZero _ _ true q32 _ (Tropic.Lin.rzPlus _ _ _ q140 _ q148)
     have q150 := Tropic.spot_intro Mist.kit q33 29 (Tropic.Step.zero Mist.kit) 155 rfl rfl
     have q151 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q152 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 29))) (Tropic.Lin.ofGood _ _ _ q32 _ _ _ q150 q151) 4
     have q153 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 155 14)) (Tropic.Lin.ofGood _ _ _ q32 _ _ _ q49 q77) 5
     have q154 := Tropic.Lin.ofGood Mist.kit q33 true q32 false q20 (Tropic.Pack.spot (Nat.pow 155 7)) (Tropic.spot_intro Mist.kit q33 7 q20 155 rfl rfl) (Tropic.Step.of_zero Mist.kit q20 false q88)
     have q155 := Tropic.Lin.times Mist.kit q33 true q32 (Tropic.Pack.spot (Nat.pow 155 7)) q154 2
     have q156 := Tropic.Lin.ofGood _ _ true q32 true _ _ (@Tropic.spot_intro _ q33 9 _ 155 rfl rfl) q97
     have q157 := Tropic.Lin.plus _ _ _ _ _ q155 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 9))) q156
     have q158 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q149 _ q152) _ (Tropic.Lin.plus _ _ _ _ _ q153 _ q157)
     have q159 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 155 11)) (@Tropic.Lin.ofGood _ q33 _ q32 _ _ _ q45 q105) 3
     have q160 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 13))) (Tropic.Lin.ofGood _ _ true q32 true _ _ q50 q108) 3
     have q161 := Tropic.Lin.ofGood Mist.kit q33 true q32 true q27 (Tropic.Pack.spot (Nat.pow 155 18)) q55 (Tropic.Step.of_zero Mist.kit q27 true q114)
     have q162 := Tropic.Lin.times Mist.kit q33 true q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 18))) q161 2
     have q165 := fun (q163 : Tropic.Good Mist.kit true true q25) => Tropic.Step.prod_nz _ _ _ _ rfl q113 q87 (Tropic.Step.sign_zero _ _ q119 q163)
     have q166 := Mist.Rule.bridge_lr q25 q9 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q25 q9) (@And.left _ _ (@green_xy E w _))) q165
     have q167 := Tropic.Lin.ofGood _ _ true q32 true _ _ (@Tropic.spot_intro _ q33 27 _ 155 rfl rfl) q166
     have q168 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 27))) q167 2
     have q169 := Tropic.Lin.ofGood _ _ true q32 true _ _ (@Tropic.spot_intro _ q33 24 _ 155 rfl rfl) q129
     have q170 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 24))) q169 2
     have q171 := Tropic.Lin.plus _ _ _ _ _ q162 _ (Tropic.Lin.plus _ _ _ _ _ q168 _ q170)
     have q172 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q159 _ q160) _ q171
     have q174 := fun (q135 : ¬Tropic.Good Mist.kit true true q32) => Tropic.Lin.finish Mist.kit q33 true q32 true (Tropic.Pack.spot (Nat.pow 155 30)) q136 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 0)) (Tropic.Pack.spot (Nat.pow 155 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 155 2))))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 155 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 155 4)) 2)))) 2))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 3)) (Tropic.Pack.spot (Nat.pow 155 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 6)))) 2) (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 7)) (Tropic.Pack.spot (Nat.pow 155 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 6))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 9)) (Tropic.Pack.spot (Nat.pow 155 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 8)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 155 0)) (Tropic.Pack.spot (Nat.pow 155 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 10)))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 155 11)) (Tropic.Pack.spot (Nat.pow 155 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 10))))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 13))
       (Tropic.Pack.spot (Nat.pow 155 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 14)))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 155 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 155 16)) 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 15)) (Tropic.Pack.spot
       (Nat.pow 155 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 17))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 18)) (Tropic.Pack.spot (Nat.pow 155 19)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 17)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 27)) (Tropic.Pack.spot (Nat.pow 155 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 155 19)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 24)) (Tropic.Pack.spot (Nat.pow 155 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 155 14)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 25)) (Tropic.Pack.spot (Nat.pow 155 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 4)))) 4)) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 28)) (Tropic.Pack.spot (Nat.pow 155 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 29))))) 4) (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 30)) (Tropic.Pack.spot (Nat.pow 155 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 28))))) 4))))) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 155 29))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 155 14)) 5) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 155 7)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 155 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 155 11)) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 13))) 3)) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 18))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 27))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 24))) 2)))))
       (Tropic.Lin.plus _ _ _ _ _ q158 _ q172) 3 (@Tropic.checked _ q33 _ 155 rfl rfl) q135
     have q175 := @Iff.mpr _ (Tropic.Good Mist.kit true true q32) (@Tropic.Op.leSub _ _ q11) (Classical.byContradiction q174)
     have q179 := fun (q1 : ¬(q6 ≤ q8 + q10 ∧ -q6 ≤ q8 + q10)) => have q177 := (fun (q134 : Tropic.Good Mist.kit true true q31) => have q176 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub _ q30 q11) q134) q175 :); (q1 q176 :) :);
       (Tropic.Lin.finish Mist.kit q33 true q31 true (Tropic.Pack.spot (Nat.pow 155 26)) (@Tropic.spot_intro _ _ 26 _ 155 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 0)) (Tropic.Pack.spot (Nat.pow 155 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 2))))) 4)
          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 155 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 155 4)) 2))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 3)) (Tropic.Pack.spot (Nat.pow 155 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 6))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 155 7)) (Tropic.Pack.spot (Nat.pow 155 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 6)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 155 9)) (Tropic.Pack.spot (Nat.pow 155 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 8)))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 0)) (Tropic.Pack.spot
          (Nat.pow 155 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 11)) (Tropic.Pack.spot (Nat.pow 155 12)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 13)) (Tropic.Pack.spot (Nat.pow 155 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 14)))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 155 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 155 16)) 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 15)) (Tropic.Pack.spot (Nat.pow 155 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 17)))) 2))
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 18)) (Tropic.Pack.spot (Nat.pow 155 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 17))))) 2)
          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 1)) (Tropic.Pack.spot (Nat.pow 155 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 20)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 21)) (Tropic.Pack.spot (Nat.pow 155 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 20))))) 2) (Tropic.Pack.times
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 23)) (Tropic.Pack.spot (Nat.pow 155 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 14)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 24)) (Tropic.Pack.spot (Nat.pow 155 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 14)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 25)) (Tropic.Pack.spot (Nat.pow 155 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 4))))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 155 26)) (Tropic.Pack.spot (Nat.pow 155 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 25))))) 4)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 155 14)) 5)) (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 7))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 9))) 3) (Tropic.Pack.spot (Nat.pow 155 11))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 13))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 155 18)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 155 21)) 2) (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 23))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 24))) 2))))) q133 3 (@Tropic.checked _ q33 _ 155 rfl rfl) q177 :)
     exact Classical.byContradiction q179)
  have hq' : Quadratic (fun x => - f x) := fun x y => by linarith [hq x y]
  have h₁ := nonpos_of_quadratic hq (fun x => (bd x).1) ⟨P,hp⟩
  have h₂ := nonpos_of_quadratic hq' (fun x => (bd x).2) ⟨P,hp⟩
  dsimp [f] at h₁ h₂
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := green E w' (DFunLike.coe (E.auto g) P)
   let q3 := green E w P
   let q4 := Tropic.Op.sub Mist.kit (log q2) (log q3)
   have q5 := Tropic.spot_intro Mist.kit ({ base := 9, env := Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => log q3) fun h => log q2) }) 0 q4 9 rfl rfl
   have q6 := Tropic.spot_intro Mist.kit ({ base := 9, env := Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => log q3) fun h => log q2) }) 1 (log q3) 9 rfl rfl
   have q7 := Tropic.spot_intro Mist.kit ({ base := 9, env := Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => log q3) fun h => log q2) }) 2 (log q2) 9 rfl rfl
   have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow Mist.kit (log q2) (log q3))
   have q9 := Tropic.Lin.rzPlus _ _ _ q8 _ (Tropic.Lin.rzNeg _ _ _ q8)
   have q10 := @Iff.mp (Tropic.Good Mist.kit true true (Tropic.Op.neg Mist.kit q4)) (Tropic.Good Mist.kit true false q4) (Mist.Rule.neg_sign q4 true) h₂
   have q11 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q9) (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 q10)
   let q13 := Tropic.Op.sub Mist.kit q2 q3
   have q16 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q8)
   have q17 := Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Lin.ofGood _ _ true q4 true _ _ q5 h₁)
   have q18 := Tropic.checked Mist.kit ({ base := 9, env := Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => log q3) fun h => log q2) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
     (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 0))) 1))) 9 rfl rfl
   have q20 := fun (q15 : ¬Tropic.Good Mist.kit true true q4) => Tropic.Lin.finish Mist.kit ({ base := 9, env := Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => log q3) fun h => log q2) }) true q4 true
     (Tropic.Pack.spot (Nat.pow 9 0)) q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 0)))) q17 0 q18 q15
   have q21 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q3
   have q22 := @Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q21 (green_pos E w P)
   have q24 := fun (q14 : ¬Tropic.Good Mist.kit true true q13) => Mist.Rule.bridge_s _ _ false q14 q22 (Classical.byContradiction q20)
   have q28 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
   have q29 := @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q28 (green_pos E w' (DFunLike.coe (E.auto g) P))
   have q31 := fun (q1 : ¬q2 = q3) => have q27 := (fun (q12 : Tropic.Good Mist.kit true false q13) => have q25 := (Tropic.Step.sign_zero _ _ q12 (Classical.byContradiction q24) :); have q26 := (@Iff.mpr _
     (Tropic.Good Mist.kit false false q13) (Tropic.Op.eqSub Mist.kit q2 q3) q25 :); (q1 q26 :) :);
     (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ q11 0 (@Tropic.checked _ _ _ 9 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q27 q29) :)
   exact Classical.byContradiction q31)

lemma green_wact (E : Geo) (w g P) :
    green E (wact w g) P = green E w (E.auto g P) :=
  (green_transport (K := ⊤) (fun _ _ => (v_wact ..).symm)
    (mem_defined.mpr ⟨trivial,trivial⟩)).symm

lemma over_green {K : Amb} {P} (hp : P ∈ Defined E K) :
    Over K (fun w => green E w P) :=
  over_iff.mpr (fun w g hg => by rw [green_wact,hp g hg])

lemma green_congr {w' : World} {K : Amb} (h : ∀ x ∈ K, w.v x = w'.v x)
    {P} (hp : P ∈ Defined E K) :
    green E w P = green E w' P := by
  simpa using green_transport (g := 1) h hp

lemma delta_wact (E : Geo) (w g P) :
    E.delta (wact w g) P = E.delta w (E.auto g P) := by
  rcases eq_or_ne P 0 with rfl|h
  · simp
  simpa [green, h] using green_wact E w g P

lemma over_delta {K : Amb} {P} (hp : P ∈ Defined E K) :
    Over K (fun w => E.delta w P) :=
  over_iff.mpr (fun w g hg => by rw [delta_wact,hp g hg])

lemma rho_fin_transport {w' : World} [Mist.Ultra w'.v] [Mist.Ultra w.v] (g : AutC)
    (P) (h : w'.v (g (E.T.x P)) = w.v (E.T.x P)) :
    E.rho w' (E.auto g P) = E.rho w P := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  have hr := E.rho_x w' (show E.auto g P ≠ 0 by simpa)
  rw [E.auto_x,h] at hr
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Model.rho E.toModel w' (DFunLike.coe (E.auto g) P)
   let q3 := Model.rho E.toModel w P
   let q4 := log q2
   let q5 := log q3
   let q6 := Tropic.Op.sub Mist.kit q4 q5
   let q7 := Tropic.Op.pow Mist.kit q2 2
   let q8 := Tropic.Step.one Mist.kit
   let q9 := DFunLike.coe (World.v w) (Theta.x E.T P)
   let q10 := Tropic.Op.sup Mist.kit q8 q9
   let q11 := log q10
   let q12 := Tropic.Op.mul Mist.kit q7 q10
   let q13 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q7) q11) (log q12)
   let q14 := Tropic.Op.pow Mist.kit q3 2
   let q15 := Tropic.Op.mul Mist.kit q14 q10
   let q16 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q14) q11) (log q15)
   let q17 : (Tropic.Basis Mist.kit) := { base := 33, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => q5) fun h => q4)) (Tropic.fork Mist.kit 3 (fun h => log q7)
                                            (Tropic.fork Mist.kit 4 (fun h => q11) fun h => Tropic.Op.add Mist.kit (log q7) q11))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q13) (Tropic.fork Mist.kit 7 (fun h => log q12)
     fun h => log q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q14) fun h => Tropic.Op.add Mist.kit (log q14) q11) (Tropic.fork Mist.kit 11 (fun h => q16) fun h => log q15))) }
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 0 q6 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 1 q5 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 2 q4 33 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q5)
   have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ q17 _ _ (@Tropic.spot_intro _ q17 3 _ 33 rfl rfl) q4 _ (Tropic.spot_intro Mist.kit q17 2 q4 33 rfl rfl) 1 2 (@Mist.Rule.log_pow q2 2))
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q18 2) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q17 _ _ (@Tropic.spot_intro _ q17 3 _ 33 rfl rfl) q11 _ (@Tropic.spot_intro _ q17 4 q11 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 5 _ 33 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q17 _
     (@Tropic.Lin.radd _ q17 q13 _ (@Tropic.spot_intro _ q17 6 q13 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 7 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 5 _ 33 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q17 _ _ (@Tropic.spot_intro _ q17 12 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 8 _ 33 rfl rfl) (@Mist.Rule.eq_log q15 q8 (@Model.rho_x _ w qi1 P hp)))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q17 q16 _ (@Tropic.spot_intro _ q17 11 q16 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 12 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 10 _ 33 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q22
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q17 _ (@Tropic.Lin.radd _ q17 _ _ (@Tropic.spot_intro _ q17 9 _ 33 rfl rfl) q11 _ (@Tropic.spot_intro _ q17 4 q11 33 rfl rfl) _ _
     (@Tropic.spot_intro _ q17 10 _ 33 rfl rfl) rfl)) _ q23
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q17 _ (@Tropic.Lin.req _ q17 _ _ (@Tropic.spot_intro _ q17 7 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 8 _ 33 rfl rfl) (@Mist.Rule.eq_log q12 q8 hr)) _
     (@Tropic.Lin.rscale _ q17 _ _ (@Tropic.spot_intro _ q17 9 _ 33 rfl rfl) q5 _ (Tropic.spot_intro Mist.kit q17 1 q5 33 rfl rfl) 1 2 (@Mist.Rule.log_pow q3 2))) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21) _ q25
   have q28 := Mist.Rule.bridge_nn q10 q9 false (Tropic.Op.maxY Mist.kit q8 q9) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q31 := fun (q27 : Tropic.Good Mist.kit false false q7) => have q29 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q27) q28 :); have q30 := (@Iff.mp (Tropic.Good Mist.kit true true q12)
     (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign q12 q8 true hr) q29 :); (Tropic.Step.pos_one _ q30 :)
   have q34 := fun (q32 : Tropic.Good Mist.kit false false q10) => Mist.Rule.bridge_np q10 q8 false (Tropic.Op.maxX Mist.kit q8 q9) (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero _ _ true q32)
   have q35 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q31 q34)
   have q36 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro Mist.kit q17 6 q13 33 rfl rfl) (Tropic.Step.of_zero Mist.kit q13 false q35)
   have q38 := Mist.Rule.eq_sign q15 q8 true (@Model.rho_x E.toModel _ qi1 _ hp)
   have q41 := fun (q37 : Tropic.Good Mist.kit false false q14) => have q39 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q37) q28 :); have q40 := (@Iff.mp (Tropic.Good Mist.kit true true q15)
     (Tropic.Good Mist.kit true true q8) q38 q39 :); (Tropic.Step.pos_one _ q40 :)
   have q42 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q41 q34)
   have q43 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro Mist.kit q17 11 q16 33 rfl rfl) (Tropic.Step.of_zero Mist.kit q16 true q42)
   have q44 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 6)) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) q43
   have q45 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q26) _ q44
   let q47 := Tropic.Op.sub Mist.kit q2 q3
   have q54 := fun (q49 : Tropic.Good Mist.kit true true q3) => have q50 := (Tropic.Step.sign_zero Mist.kit q3 (@And.left _ _ (@Model.rho_basic _ w P)) q49 :); have q51 := (@Iff.mpr (Tropic.Good Mist.kit false false q14)
     (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q14 1 rfl) q50 :); have q52 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q51) q28 :); have q53 := (@Iff.mp
     (Tropic.Good Mist.kit true true q15) (Tropic.Good Mist.kit true true q8) q38 q52 :); (Tropic.Step.pos_one _ q53 :)
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q17 _ (@Tropic.Lin.radd _ q17 _ _ (@Tropic.spot_intro _ q17 3 _ 33 rfl rfl) q11 _ (@Tropic.spot_intro _ q17 4 q11 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 5 _ 33 rfl rfl) rfl)) _
     (@Tropic.Lin.radd _ q17 q13 _ (Tropic.spot_intro Mist.kit q17 6 q13 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 7 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 5 _ 33 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q17 _ (@Tropic.Lin.rzTimes _ q17 _ (@Tropic.Lin.rzNeg _ q17 _ q18) 2) _ (@Tropic.Lin.rscale _ q17 _ _ (@Tropic.spot_intro _ q17 3 _ 33 rfl rfl) q4 _
     (Tropic.spot_intro Mist.kit q17 2 q4 33 rfl rfl) 1 2 (@Mist.Rule.log_pow q2 2))) _ q56
   have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q17 _ (@Tropic.Lin.req _ q17 _ _ (@Tropic.spot_intro _ q17 7 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 8 _ 33 rfl rfl) (@Mist.Rule.eq_log q12 q8 hr))) _
     (@Tropic.Lin.rzNeg _ q17 _ (@Tropic.Lin.rscale _ q17 _ _ (@Tropic.spot_intro _ q17 9 _ 33 rfl rfl) q5 _ (Tropic.spot_intro Mist.kit q17 1 q5 33 rfl rfl) 1 2 (@Mist.Rule.log_pow q3 2)))
   have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q17 _ (@Tropic.Lin.radd _ q17 q16 _ (Tropic.spot_intro Mist.kit q17 11 q16 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 12 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 10 _ 33 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.req _ q17 _ _ (@Tropic.spot_intro _ q17 12 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 8 _ 33 rfl rfl) (@Mist.Rule.eq_log q15 q8 (@Model.rho_x E.toModel _ qi1 _ hp)))
   have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q17 _ _ (@Tropic.spot_intro _ q17 9 _ 33 rfl rfl) q11 _ (@Tropic.spot_intro _ q17 4 q11 33 rfl rfl) _ _ (@Tropic.spot_intro _ q17 10 _ 33 rfl rfl) rfl) _ q59
   have q61 := Tropic.Lin.rzPlus _ _ _ q57 _ (Tropic.Lin.rzPlus _ _ _ q58 _ q60)
   have q62 := Tropic.Lin.ofGood Mist.kit q17 true q6 true q13 (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.spot_intro Mist.kit q17 6 q13 33 rfl rfl) (Tropic.Step.of_zero Mist.kit q13 true q35)
   have q63 := Tropic.Lin.ofGood Mist.kit q17 true q6 false q16 (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro Mist.kit q17 11 q16 33 rfl rfl) (Tropic.Step.of_zero Mist.kit q16 false q42)
   have q64 := Tropic.Lin.plus Mist.kit q17 true q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) q62 (Tropic.Pack.spot (Nat.pow 33 11)) q63
   have q65 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q61) _ q64
   have q67 := fun (q55 : ¬Tropic.Good Mist.kit true true q6) => Tropic.Lin.finish Mist.kit q17 true q6 true (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro Mist.kit q17 0 q6 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) 2)
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot
     (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.spot (Nat.pow 33 11)))) q65 1 (@Tropic.checked _ q17 _ 33 rfl rfl) q55
   have q69 := fun (q48 : ¬Tropic.Good Mist.kit true true q47) => Mist.Rule.bridge_s _ _ false q48 q54 (Classical.byContradiction q67)
   have q78 := fun (q73 : Tropic.Good Mist.kit true true q2) => have q74 := (Tropic.Step.sign_zero Mist.kit q2 (@And.left _ _ (@Model.rho_basic _ w' _)) q73 :); have q75 := (@Iff.mpr (Tropic.Good Mist.kit false false q7)
     (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q7 1 rfl) q74 :); have q76 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q75) q28 :); have q77 := (@Iff.mp
     (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign q12 q8 true hr) q76 :); (Tropic.Step.pos_one _ q77 :)
   have q80 := fun (q1 : ¬q2 = q3) => have q72 := (fun (q46 : Tropic.Good Mist.kit true false q47) => have q70 := (Tropic.Step.sign_zero _ _ q46 (Classical.byContradiction q69) :); have q71 := (@Iff.mpr _
     (Tropic.Good Mist.kit false false q47) (Tropic.Op.eqSub Mist.kit q2 q3) q70 :); (q1 q71 :) :);
     (Tropic.Lin.finish Mist.kit q17 true q6 false (Tropic.Pack.spot (Nat.pow 33 0)) (@Tropic.spot_intro _ _ 0 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 33 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 33 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 33 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot
        (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) q45 1 (@Tropic.checked _ q17 _ 33 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q72 q78) :)
   exact Classical.byContradiction q80)

lemma rho_wact (E : Geo) (w g P) :
    E.rho (wact w g) P = E.rho w (E.auto g P) := by
  cases w with
  | inf e =>
    change ‖E.auto (e*g) P‖ = _
    rw [E.auto_mul,E.rho_inf]
  | fin e =>
    exact (rho_fin_transport (w := .fin (g.trans e)) g P rfl).symm

lemma over_rho {K : Amb} {P} (hp : P ∈ Defined E K) :
    Over K (fun w => E.rho w P) :=
  over_iff.mpr (fun w g hg => by rw [rho_wact,hp g hg])

end OAI.NumberTheory.ShaFiniteness
