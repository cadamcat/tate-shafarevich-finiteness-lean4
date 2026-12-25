-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Disc.Reversion
public import OAI.NumberTheory.ShaAV.Disc.Formal
public import OAI.NumberTheory.ShaAV.Disc.Budget
public import OAI.NumberTheory.ShaAV.Disc.Eval

/-!
# Solving at a budget

The formal expression for the displacement in terms of reversion gives
a radius of convergence and bound immediately. Evaluating the reversion
identity shows that the arc recovers all nearby points.
-/

public section

open MvPowerSeries
open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV.AV.Params.Budget

variable {X : AV} {p : X.Params} {x : X} {s : p.System x} {w : World}
  {C : ℝ} (h : Budget s w C)
include h

lemma gauss_Q_one (j) : w.Gauss (fun _ => 1) (s.Q j) (C ^ 2) := by
  refine (w.hasSeries_poly _ _).gauss fun z hz => ?_
  refine (w.v_eval_le _ le_rfl (h.q j) (fun k => (hz k).le)).trans ?_
  rw [one_pow]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := World.loss w (Nat.cast (Finset.card (MvPolynomial.support (s.q j))))
   let q3 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q2 C
   let q4 := Real.log q3
   let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q3 (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)
   let q6 := Real.log q5
   let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2
   let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 (Real.log q7)
   have q9 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 27, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => q4) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q6) fun h => q6))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q8) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)))) }) 3 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) q4) 27 rfl rfl
   have q10 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 27, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => q4) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q6) fun h => q6))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q8) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)))) }) 4 q4 27 rfl rfl
   have q11 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 27, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => q4) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q6) fun h => q6))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q8) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)))) }) 2 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
     (Real.log C)) 27 rfl rfl
   have q12 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) q4
   have q13 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q12
   have q14 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q13
   have q15 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q10 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 5 _ 27 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 27 rfl rfl) rfl
   have q16 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q14 _ q15
   have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 27 rfl rfl) rfl) _ q16
   have q18 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 27, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => q4) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q6) fun h => q6))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q8) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)))) }) 7 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q6) 27 rfl rfl
   have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 27, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => q4) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q6) fun h => q6))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q8) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)))) }) 8 q6 27 rfl rfl
   have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 27, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => q4) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q6) fun h => q6))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q8) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)))) }) 6 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) 27 rfl rfl
   have q21 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q6
   have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q21
   have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q22
   have q24 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 2
   have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 27, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => q4) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q6) fun h => q6))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q8) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)))) }) 9 (Real.log q7) 27 rfl rfl
   have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 27, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => q4) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q6) fun h => q6))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q8) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)))) }) 1 (Real.log C) 27 rfl rfl
   have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q25 _ _ q26 _ _ q24
   have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q23 _ q27
   have q29 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q6 (Real.log q7)
   have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 q8 27 rfl rfl) _ _ q25 _ _ q19 q29
   have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q30
   have q32 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 27, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => q4) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q6) fun h => q6))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q8) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)))) }) 11 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
     (Real.log C)) 27 rfl rfl
   have q33 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 27, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => q4) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q6) fun h => q6))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q8) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)))) }) 0 (Real.log q2) 27 rfl rfl
   have q34 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)
   have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q32 _ _ q26 _ _ q33 q34
   have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q31 _ q35
   have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q28 _ q36
   have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q17 _ q37
   have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q8 _ q38
   have q42 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q5 q7
   have q45 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C q7 1 rfl
   have q64 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
   have q65 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q64 (one h)
   have q68 := fun (q62 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false C) => have q63 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q62 :);
     have q66 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C true q65 q63 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q66 :)
   have q73 := fun (q70 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) =>
     have q71 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q70 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q71 :)
   have q77 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 C
   have q78 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 C)) q77 (qcard h j)
   have q82 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) true Real.log_one
   have q83 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 27, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => q4) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q6) fun h => q6))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q8) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)))) }) 5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) 27 rfl rfl
   have q84 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q83 q82
   have q88 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q7 1 rfl
   have q98 := fun (q1 : (¬q2 * C * 1 ≤ C ^ 2 :)) => have q44 := (fun (q41 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q7)) => have q43 := (@Iff.mpr (q2 * C * 1 ≤ C ^ 2 :) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q7)) q42 q41 :); (q1 q43 :) :); have q49 := (fun
     (q40 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) => have q46 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q3
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q5 (@Eq.refl ℝ q5) q40 :); have q47 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q46 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q5 q7 false q44 q45 q47 :) :); have q50 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q49 :);
     have q51 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) q4) false q50 :); have q52 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q9 q51 :);
     have q53 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q39 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 3)) q52 :); have q57 := (fun
     (q54 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q5) => have q55 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q54 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q5 q7 false q44 q45 q55 :) :); have q58 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q57 :);
     have q59 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q6) false q58 :);
     have q60 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q18 q59 :); have q76 := (fun (q61 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) =>
     have q69 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q3 rfl _ _ q61 (Classical.byContradiction q68) :); have q74 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q69
     (Classical.byContradiction q73) :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q5 q7 false q44 q45 q74 :) :); have q79 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 C false q78 q76 :);
     have q80 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q8 true _ _ q32 q79 :); have q81 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 7)) q60
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 11))) q80 :); have q85 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 5))) q84 _ q81 :); have q86 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q53 _ q85 :); have q95 := (fun
     (q87 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q7) => have q89 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q45 q87 :); have q90 := (@Iff.mp
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q7) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q88 q89 :);
     have q91 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q2 C q3 (@Eq.refl ℝ q3) q90 :);
     have q92 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q3 (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q5 (@Eq.refl ℝ q5) q91 :);
     have q93 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q92 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q5 q7 false q44 q45 q93 :) :);
     have q96 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q5 q7 false q44 q95 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
        ({ base := 27, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h =>
             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) q4)
             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => q4) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))))
             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)))
        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q6) fun h => q6))
        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q8) fun h =>
        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)))) }) true q8 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 10))
        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 _ 27 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 0))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 3))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 6)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 8)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 6))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 9)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 27 1)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 27 8))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 27 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 0))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 3)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 11)))))) q86 0
        (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 27 rfl rfl) q96 :)
   exact Classical.byContradiction q98)

set_option maxRecDepth 20000 in
lemma gauss_rev (j) :
    w.Gauss (fun _ => (C ^ 3)⁻¹) (revert s.Q j) 1 := by
  refine (w.gauss_revert s.unipotent_Q zero_lt_one ?_ h.gauss_Q_one ?_ ?_ j).mono ?_ <;>
    (first
     | (set_option backward.isDefEq.respectTransparency false in
        let q2 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
        let q3 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2
        have q4 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)
        let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)
        have q6 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
          ({ base := 17, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h =>
               Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) }) 2 q5 17 rfl rfl
        have q7 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
          ({ base := 17, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h =>
               Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) }) 0 (Real.log q3) 17 rfl rfl
        have q8 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
          ({ base := 17, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h =>
               Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) }) 3 (Real.log q2) 17 rfl rfl
        have q9 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 q4
        have q10 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q9
        have q11 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)
        have q12 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 4 _ 17 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 1 _ 17 rfl rfl) _ _ q8 q11
        have q13 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q12 2
        have q14 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q10 _ q13
        have q15 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 1 _ 17 rfl rfl) 1 2 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 2)) _ q14
        have q16 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q5 _ q15
        have q18 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q3
        have q21 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C q3 1 rfl
        have q23 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 C
        have q24 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 C)) q23 (one h)
        have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
          ({ base := 17, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h =>
               Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) }) 4 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
          (Real.log C)) 17 rfl rfl
        have q29 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) false Real.log_one
        have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q5 _ _ _ q8 q29
        have q34 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q3 1 rfl
        have q43 := fun (q1 : (¬1 ≤ C ^ 2 :)) => have q20 := (fun (q17 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
          (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q3)) => have q19 := (@Iff.mpr (1 ≤ C ^ 2 :) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
          (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q3)) q18 q17 :); (q1 q19 :) :); have q22 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q3 false q20 q21 :);
          have q25 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 C false q24 q22 :); have q27 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q26 q25 :);
          have q28 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 17 4))) q27 2 :);
          have q31 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 17 3)) q30 _ q28 :); have q32 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q16 _ q31 :);
          have q40 := (fun (q33 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) => have q35 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q21 q33 :); have q36 := (@Iff.mp
          (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q34 q35 :);
          have q37 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit C true q36 :); have q38 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 C true q24 q37 :);
          (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q3 false q20 q21 q38 :) :); have q41 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q2 q3 false q20 q40 :);
          (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
             ({ base := 17, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h =>
                  Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2)
             fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))) }) true q5 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 17 2))
             (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 17 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 17 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 17 1)) 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 17 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 17 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 17 3))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 17 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 17 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
             (Nat.pow 17 3)))) 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 17 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 17 4))) 2))) q32 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 17 rfl rfl) q41 :)
        exact Classical.byContradiction q43)
     | (set_option backward.isDefEq.respectTransparency false in
        have q2 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3) 1 rfl true
        have q3 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
        have q4 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q3 true true
        have q6 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
        have q10 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
        have q11 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q10 (one h)
        have q14 := fun (q1 : (¬0 < (C ^ 3)⁻¹ :)) => have q8 := (fun (q5 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))) => have q7 := (@Iff.mpr (0 < (C ^ 3)⁻¹ :)
          (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))) q6 q5 :); (q1 q7 :) :); have q9 := (Iff.mp q2 (Iff.mp q4 (Classical.byContradiction q8)) :);
          have q12 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C true q11 q9 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q12 :)
        exact Classical.byContradiction q14)
     | (set_option backward.isDefEq.respectTransparency false in
        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
        let q3 := World.loss w 8
        let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
        let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit q5 2
        have q7 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit q5 q6 1 (@Eq.refl ℝ q6)
        have q11 := fun (q4 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) => have q8 := (@Iff.mp
          (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q5) q7 q4 :);
          have q9 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q8 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q9 :)
        let q13 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2
        let q14 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q3 q13
        let q15 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q14
        have q17 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q3 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8)
        have q19 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 3
        let q20 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)
        let q21 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q6 q14
        let q22 := Real.log q21
        let q23 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q15)) q22
        let q24 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q20) q22
        let q25 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 41) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 3))) fun
          (h : Nat) => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (fun (h : Nat) => Real.log q20) fun (h : Nat) =>
          OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (fun (h : Nat) => Real.log q6) fun (h : Nat) => Real.log q5)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6) (fun (h : Nat) => Real.log q13) fun (h : Nat) => Real.log q3)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q13)) fun
          (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q13)) (Real.log q14))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (fun (h : Nat) => Real.log q14) fun (h : Nat) => Real.log q15))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 13) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12) (fun (h : Nat) =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q15)) fun (h : Nat) => q23) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 14)
          (fun (h : Nat) => q22) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 15) (fun (h : Nat) => q24) fun (h : Nat) =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))))
        have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 0 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)) 41 rfl rfl
        have q27 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 1 (Real.log C) 41 rfl rfl
        have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q26 _ _ q27 _ _ q19
        have q29 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 2 (Real.log q20) 41 rfl rfl
        have q30 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 3 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 41 rfl rfl
        have q31 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)
        have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q29 _ _ q26 _ _ q30 q31
        have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q32
        have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q28 _ q33
        have q35 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 4 (Real.log q6) 41 rfl rfl
        have q36 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 5 (Real.log q5) 41 rfl rfl
        have q37 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow q5 2
        have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q35 _ _ q36 _ _ q37
        have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q25 _ _
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 6 _ 41 rfl rfl) _ _ q27 1 2 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 2))) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 7 _ 41 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 6 _ 41 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 8 _ 41 rfl rfl) rfl)
        have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q38 _ q39
        have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q34 _ q40
        have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 11 _ 41 rfl rfl) _ _
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 10 _ 41 rfl rfl) _ _ q30 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q14)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _
          (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _ q35 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 11 _ 41 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 12 _ 41 rfl rfl) rfl))
        have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 9 _ 41 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 10 _ 41 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 8 _ 41 rfl rfl)
          (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))) _ q42
        have q44 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 15 q24 41 rfl rfl
        have q45 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 14 q22 41 rfl rfl
        have q46 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q20) q22
        have q47 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q44 _ _ q45 _ _ q29 q46
        have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q47
        have q49 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 7 (Real.log q3) 41 rfl rfl
        have q50 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)
        have q51 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 16 _ 41 rfl rfl) _ _ q27 _ _ q49 q50
        have q52 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q48 _ q51
        have q53 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 13 q23 41 rfl rfl
        have q54 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 12 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q15)) 41 rfl rfl
        have q55 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q15)) q22
        have q56 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q53 _ _ q45 _ _ q54 q55
        have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q56 _ q52
        have q58 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q43 _ q57
        have q59 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q41 _ q58
        have q60 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q24 _ q59
        have q61 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) false Real.log_one
        have q62 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _ q36 q61
        have q63 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 5)) q62 2
        have q64 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q60 _ q63
        have q66 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q3 q5
        have q70 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
        have q75 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3) 1 rfl true
        have q76 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q20) true true
        have q77 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q20) false false
        have q78 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3) 2 rfl
        have q79 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q13 1 rfl
        have q83 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q5 C
        have q84 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 C)) q83 (one h)
        have q87 := fun (q74 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q13) => have q80 := (@Iff.mp
          (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q13) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q79 q74 :); have q81 := (@Iff.mpr
          (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
          (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q78 q80 :); have q82 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q20 true
          (Iff.mpr q77 q81) :); have q85 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 C true q84 (Iff.mp q75 (Iff.mp q76 q82)) :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q85 :)
        have q92 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q6 q14
        have q94 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q14 q15 (@Eq.refl ℝ q15) false false
        have q102 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q3 C
        have q103 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 C)) q102 (eight h)
        have q110 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q20 q21
        have q114 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit q5 q6 1 rfl
        have q115 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q14 q15 (@Eq.refl ℝ q15) true false
        have q119 := fun (q116 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q5) => have q117 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q116 :);
          (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q117 :)
        have q121 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C q13 1 rfl
        have q132 := OAI.NumberTheory.RankCircuits.Mist.Rule.pos_nat 6
        have q141 := fun (q138 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8)) =>
          have q139 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q138 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.pos_nat _ q139 :)
        have q147 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 9 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q13)) (Real.log q14)) 41 rfl rfl
        have q168 := fun (q1 : (¬(C ^ 3)⁻¹ ≤ 1 ^ 2 / (q3 * C ^ 2) :)) => have q112 := (fun (q109 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
          (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q20 q21)) => have q111 := (@Iff.mpr ((C ^ 3)⁻¹ ≤ 1 ^ 2 / (q3 * C ^ 2) :)
          (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q20 q21)) q110 q109 :); (q1 q111 :) :);
          have q129 := (fun (q18 : ¬(q3 = 8 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) => have q67 := (And.left (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (@World.loss_cases w _) q18) :); have q68 := (@Iff.mp
          (q3 = 1) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 q5)) q66 q67 :);
          have q69 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q68 :); have q73 := (fun (q65 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) =>
          have q71 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q3 true q65 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q3 q5 false q69 q70 q71 :) :);
          have q88 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q3 q13 q14 rfl q73 q87 :); have q89 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q88 :);
          have q90 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q13)) (Real.log q14)) false q89 :); have q91 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 9 _ 41 rfl rfl) q90 :); have q96 := (fun (q93 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) =>
          OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q3 q13 q14 (@Eq.refl ℝ q14) q73 q87 (Iff.mp q94 q93) :);
          have q97 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q6 q15 q21 q92 q11 q96 :); have q98 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q92 q97 :);
          have q99 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q23 true q98 :); have q100 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _ q53 q99 :);
          have q101 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q3 q5 false q69 q70 :); have q104 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 C false q103 q101 :);
          have q105 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q24 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 16 _ 41 rfl rfl) q104 :);
          have q106 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 13))) q100
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 16))) q105 :); have q107 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 9)) q91 _ q106 :); have q108 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q64 _ q107 :);
          have q120 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 q5 false q69 (Classical.byContradiction q119) :);
          have q122 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q13 q14 rfl false false q120 q121 :);
          have q123 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q6 q15 q21 q92 false false q114 (Iff.mpr q115 q122) :); have q126 := (fun
          (q113 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q21) => have q124 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q123 q113 :);
          (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q6 q15 q21 q92 q11 q96 q124 :) :); have q127 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q20 q21 false q112 q126 :);
          (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q25 true q24 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 15))
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 15 _ 41 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 41 1)) 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 2))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 3)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 4)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 5)) 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 6)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 1)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 41 8))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 8))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 41 3)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 4))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 12)))))))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 13))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 12)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 15))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 16)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 7)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 5)) 2))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 16)))))) q108 0
          (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q25 _ 41 rfl rfl) q127 :) :); have q130 := (@Iff.mp (q3 = 8) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
          (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))) q17 (And.left (Classical.byContradiction q129)) :);
          have q131 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q130 :); have q135 := (fun (q16 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) =>
          have q133 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q3 true q16 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q3
          (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8) false q131 q132 q133 :) :); have q137 := (fun (q12 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) =>
          OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q3 q13 q14 (@Eq.refl ℝ q14) q135 q87 (Iff.mp q94 q12) :); have q142 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3
          (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8) false q131 (Classical.byContradiction q141) :);
          have q143 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q13 q14 rfl false false q142 q121 :);
          have q144 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q6 q15 q21 q92 false false q114 (Iff.mpr q115 q143) :);
          have q148 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q3 q13 q14 rfl q135 q87 :); have q149 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q148 :);
          have q150 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q13)) (Real.log q14)) false q149 :);
          have q151 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _ q147 q150 :); have q152 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q6 q15 q21 q92 q11 q137 :);
          have q153 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q92 q152 :); have q154 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q23 true q153 :);
          have q155 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _ q53 q154 :); have q156 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q3 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8) false q131 q132 :);
          have q157 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 C false q103 q156 :); have q158 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q24 true _ _
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 16 _ 41 rfl rfl) q157 :); have q159 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 13))) q155 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 16))) q158 :);
          have q160 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 9)) q151 _ q159 :);
          have q161 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q64 _ q160 :); have q163 := (fun (q146 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q24) =>
          OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q25 true q24 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 15)) q44 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 1)) 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 3)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 4)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 41 5)) 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 6)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 41 1)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 41 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 8))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 9))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 8))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 10)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 3)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 12))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 41 12)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 41 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 16)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 41 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 7)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 5)) 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 41 16)))))) q161 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q25 _ 41 rfl rfl) q146 :); have q165 := (fun (q145 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q21) =>
          OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s _ _ false q112 q145 (Classical.byContradiction q163) :); have q166 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q144 (Classical.byContradiction q165) :);
          (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q6 q15 q21 q92 q11 q137 q166 :)
        exact Classical.byContradiction q168)
     | (set_option backward.isDefEq.respectTransparency false in
        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q3 := World.loss w 2
        have q4 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)
        let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)
        let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q3 q5
        let q7 := Real.log q6
        let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
        let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 (Real.log q8)
        have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
        let q11 := World.loss w 8
        let q12 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9610542967) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 3)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1) (fun (h : Nat) => Real.log C) fun (h : Nat) => Real.log q5))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (fun (h : Nat) => Real.log q3) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
          (Real.log q3) (Real.log q5)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6) (fun
          (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q5)) q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (fun (h : Nat) => q7) fun (h : Nat) => q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
          (nat_lit 9) (fun (h : Nat) => Real.log q8) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (fun (h : Nat) =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log C)) fun (h : Nat) => Real.log q11)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
          (nat_lit 17) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 14) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12) (fun (h : Nat) =>
          OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 100000) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 13)
          (fun (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2))) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69314) q8))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 15) (fun (h : Nat) => q8) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 16) (fun (h : Nat) =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 100000) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2))))
          (OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69314) q8)) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69315) q8)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 20) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 18) (fun (h : Nat) =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 100000) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2))))
          (OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69315) q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 19) (fun (h : Nat) =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2)))) fun (h : Nat) => Real.log
          (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 21) (fun (h : Nat) =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 8))))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 22) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C)) fun
          (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q8))))))
        have q13 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 2 (Real.log q5) 9610542967 rfl rfl
        have q14 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 0 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)) 9610542967 rfl rfl
        have q15 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 3 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 9610542967 rfl rfl
        have q16 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q4
        have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q16
        have q18 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q17 12500
        have q19 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q12 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q12 _ _
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 4 _ 9610542967 rfl rfl) _ _ q13 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 5 _ 9610542967 rfl rfl) rfl) 12500)
        have q20 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 0 _ 9610542967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 1 _ 9610542967 rfl rfl) 1 3
          (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 3)) 12500) _ q19
        have q21 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 7 q7 9610542967 rfl rfl
        have q22 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 6 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q5)) q7) 9610542967 rfl rfl
        have q23 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 5 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
          (Real.log q5)) 9610542967 rfl rfl
        have q24 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q5)) q7
        have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q22 _ _ q21 _ _ q23 q24
        have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q25
        have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q26 12500
        have q28 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 8 q9 9610542967 rfl rfl
        have q29 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 9 (Real.log q8) 9610542967 rfl rfl
        have q30 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q7 (Real.log q8)
        have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q21 q30
        have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q31
        have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q32 12500
        have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q27 _ q33
        have q35 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 1 (Real.log C) 9610542967 rfl rfl
        have q36 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 11 (Real.log q11) 9610542967 rfl rfl
        have q37 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log C)
        have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 10 _ 9610542967 rfl rfl) _ _ q35 _ _ q36 q37
        have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q38 37500
        have q40 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 12 (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log
          (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) 9610542967 rfl rfl
        have q41 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 13 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)) 9610542967 rfl rfl
        have q42 := OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)) 100000
        have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q40 _ _ q41 _ _ q42
        have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q43
        have q45 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q39 _ q44
        have q46 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q34 _ q45
        have q47 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q20 _ q46
        have q48 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 14 (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69314 q8) 9610542967 rfl rfl
        have q49 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)))
          (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69314 q8)
        have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 16 _ 9610542967 rfl rfl) _ _ q48 _ _ q40 q49
        have q51 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q50
        have q52 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q51 69315
        have q53 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q12 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q12 _ _
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 17 _ 9610542967 rfl rfl) q8 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 15 q8 9610542967 rfl rfl) 1 69315
          (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row q8 69315))) 69314
        have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q52 _ q53
        have q55 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q12 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q12 _ _
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 14 _ 9610542967 rfl rfl) q8 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 15 q8 9610542967 rfl rfl) 1 69314
          (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row q8 69314)) 69315) _ q54
        have q56 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 17 (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69315 q8) 9610542967 rfl rfl
        have q57 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)))
          (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69315 q8)
        have q58 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 18 _ 9610542967 rfl rfl) _ _ q56 _ _ q40 q57
        have q59 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q58 69314
        have q60 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 4 (Real.log q3) 9610542967 rfl rfl
        have q61 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))
        have q62 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 19 _ 9610542967 rfl rfl) _ _ q41 _ _ q60 q61
        have q63 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q62 12500
        have q64 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q59 _ q63
        have q65 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 20 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8)) 9610542967 rfl rfl
        have q66 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))
        have q67 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 21 _ 9610542967 rfl rfl) _ _ q65 _ _ q36 q66
        have q68 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q67
        have q69 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q68 37500
        have q70 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q12 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q12 _ _
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 20 _ 9610542967 rfl rfl) _ _ q41 1 3 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_power 0 3)) 37500) _ q69
        have q71 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q64 _ q70
        have q72 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q55 _ q71
        have q73 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q47 _ q72
        have q74 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q9 _ q73
        have q75 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
        have q76 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q75
        have q77 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q15 q76
        have q78 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 3))) q77 12500
        have q79 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q74 _ q78
        let q82 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8
        have q83 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8
        have q87 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
        have q95 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) false Real.log_one
        have q96 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q29 q95
        have q97 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 9)) q96 12500
        have q100 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q11 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8)
        have q102 := Iff.refl (¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))
        have q104 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 22 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
          (Real.log C)) 9610542967 rfl rfl
        have q105 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C)
        have q106 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q104 _ _ q35 _ _ q29 q105
        have q107 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q106 3
        have q108 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q8)
        have q109 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 23 _ 9610542967 rfl rfl) _ _ q29 _ _ q60 q108
        have q110 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q107 _ q109
        have q111 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q12 _ q26 _ q32) _ q110
        have q112 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q12 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q12 _ _ q14 _ _ q35 1 3
          (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 3)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q12 _ q17 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q12 _ _ q60 _ _ q13 _ _ q23 rfl))) _ q111
        have q113 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q9 _ q112
        have q116 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 9)) q96 3
        have q117 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q8 C
        have q118 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q8 C)) q117 (one h)
        have q119 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q8 C false q118 q87
        have q120 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q9 true _ _ q104 q119
        have q121 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 22))) q120 3
        have q122 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q3 q8
        have q128 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3) 1 rfl true
        have q129 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q5) true true
        have q133 := fun (q127 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q5) => have q130 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q127 :);
          have q131 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q8 C true q118 (Iff.mp q128 (Iff.mp q129 q130)) :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q131 :)
        have q152 := OAI.NumberTheory.RankCircuits.Mist.Rule.pos_nat 6
        have q154 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q11 C
        have q155 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q11 C)) q154 (eight h)
        have q161 := fun (q159 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69314 q8))) => OAI.NumberTheory.RankCircuits.Mist.Rule.log_two_lower
          (@OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q159)
        have q162 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 16 _ 9610542967 rfl rfl) (Classical.byContradiction q161)
        have q163 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 16)) q162 69315
        have q165 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q9 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 18 _ 9610542967 rfl rfl)
          (@OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ OAI.NumberTheory.RankCircuits.Mist.Rule.log_two_upper)
        have q166 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 18))) q165 69314
        have q167 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q3 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)
        have q173 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 21 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log
          (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))) 9610542967 rfl rfl
        have q183 := fun (q1 : (¬q3 * (C ^ 3)⁻¹ ≤ 1 :)) => have q86 := (fun (q81 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q82) =>
          have q84 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q81 :); have q85 := (@Iff.mpr (q3 * (C ^ 3)⁻¹ ≤ 1 :)
          (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q82) q83 q84 :); (q1 q85 :) :); have q90 := (fun
          (q80 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) => have q88 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q6 true q80 :);
          (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q6 q8 false (Classical.byContradiction q86) q87 q88 :) :); have q91 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q90 :);
          have q92 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q5)) q7) false q91 :); have q93 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q22 q92 :);
          have q94 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 6)) q93 12500 :);
          have q98 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q94 _ q97 :); have q99 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q79 _ q98 :);
          have q114 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 3))) q77
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 6)) q93 :); have q115 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q113 _ q114 :); have q136 := (fun
          (q126 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) => have q134 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q6 rfl _ _ q126 (Classical.byContradiction q133) :);
          (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q6 q8 false (Classical.byContradiction q86) q87 q134 :) :); have q143 := (fun
          (q142 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q82) => q1 (@Iff.mpr _ _ q83 q142) :); have q144 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q6 q8 false q143 q87 :);
          have q146 := (fun (q103 : ¬(q3 = 2 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) => have q123 := (And.left (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (@World.loss_cases w _) q103) :); have q124 := (@Iff.mp
          (q3 = 1) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 q8)) q122 q123 :);
          have q125 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q124 :); have q137 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 q8 false q125 q136 :);
          have q138 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q9 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 23 _ 9610542967 rfl rfl) q137 :);
          have q139 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q121 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 23))) q138 :);
          have q140 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q116 _ q139 :); have q141 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q115 _ q140 :);
          (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q12 true q9 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 8)) q28 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 1)) 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 0)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 3))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 5)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 9610542967 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 5))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 9610542967 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 7)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 22))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 9)))) 3)
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 23)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 9610542967 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 4))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 6))))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 9)) 3) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 22))) 3) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 23)))))) q141 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q12 _ 9610542967 rfl rfl) q144 :) :); have q149 := (fun
          (q101 : ¬(q11 = 8 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) => have q147 := (And.right (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (@World.loss_cases w _) q101) :); (Iff.mp q102 (And.right
          (Classical.byContradiction q146)) q147 :) :); have q150 := (@Iff.mp (q11 = 8) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
          (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q11 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))) q100 (And.left (Classical.byContradiction q149)) :);
          have q151 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q150 :); have q153 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q11 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8) false q151 q152 :);
          have q156 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q11 C false q155 q153 :); have q157 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q9 true _ _
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 10 _ 9610542967 rfl rfl) q156 :); have q158 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 10))) q157 37500 :); have q164 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q158 _ q163 :); have q168 := (@Iff.mp (q3 = 2)
          (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3
          (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) q167 (And.left (Classical.byContradiction q146)) :); have q169 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q168 :);
          have q170 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) true q169 :); have q171 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q12 19 _ 9610542967 rfl rfl) q170 :);
          have q172 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 19))) q171 12500 :);
          have q174 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q150 :); have q175 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))) false q174 :);
          have q176 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q173 q175 :); have q177 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 9610542967 21)) q176 37500 :); have q178 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q172 _ q177 :); have q179 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q166 _ q178 :);
          have q180 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q164 _ q179 :); have q181 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q99 _ q180 :);
          (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q12 true q9 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 8))
             (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 8 _ 9610542967 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 1)) 3))) 12500) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 3))))) 12500) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 5)))) 12500))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 6))
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 5))))) 12500)
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 7))))) 12500)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 1)))
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 11)))) 37500) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 12)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 13)) 100000))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 14)) 1)
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 15)) 69314))) 69315)
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 16)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 14)))
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 12))))) 69315) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 17)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 15)) 69315)))) 69314))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 18)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 17))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 12)))) 69314) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 19)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 4)))) 12500)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 20)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 13)) 3))) 37500) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 21)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
             (Nat.pow 9610542967 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 11))))) 37500))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 3))) 12500)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 6)) 12500) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 9)) 12500)))
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 10))) 37500) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 16)) 69315))
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 18))) 69314)
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 19))) 12500)
             (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610542967 21)) 37500))))) q181 12499 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q12 _ 9610542967 rfl rfl) q144 :)
        exact Classical.byContradiction q183))

lemma gauss_Q (j) : w.Gauss (fun _ => solveRadius C) (s.Q j) (C ^ 3)⁻¹ := by
  have h' := (h.gauss_Q_one j).shrink (s.unipotent_Q.cc j)
    h.solve_pos (by (set_option backward.isDefEq.respectTransparency false in
                     have q2 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (solveRadius C)) (Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                     let q3 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (solveRadius C)) (Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                     have q4 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => q3) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log (solveRadius C)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log C) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) }) 0 q3 43 rfl rfl
                     have q5 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => q3) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log (solveRadius C)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log C) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) }) 1 (Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) 43 rfl rfl
                     have q6 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => q3) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log (solveRadius C)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log C) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) }) 2 (Real.log
                       (solveRadius C)) 43 rfl rfl
                     have q7 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 q2
                     have q8 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q7
                     have q9 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)
                     have q10 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 4 _ 43 rfl rfl) _ _ q5 q9
                     have q11 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q10 5
                     have q12 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q8 _ q11
                     have q13 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q6 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 43 rfl rfl)
                       (@OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (@solveRadius_eq C)))
                     have q14 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
                       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 5 _ 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 _ 43 rfl rfl)
                       (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _))) _ q13
                     have q15 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 5 _ 43 rfl rfl) _ _
                       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 4 _ 43 rfl rfl) 1 5 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 5)) _ q14
                     have q16 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q12 _ q15
                     have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q3 _ q16
                     have q18 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                     have q19 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q18
                     have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => q3) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log (solveRadius C)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log C) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) }) 7
                       (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 43 rfl rfl
                     have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q3 _ _ _ q20 q19
                     have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q17 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 7))) q21
                     have q23 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
                     have q24 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
                     have q25 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q24 (one h)
                     have q26 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C false q25 q23
                     have q27 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => q3) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log (solveRadius C)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log C) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) }) 3
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) 43 rfl rfl
                     have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q3 true _ _ q27 q26
                     have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 3))) q28 5
                     have q30 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) false Real.log_one
                     have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q3 _ _ _ q5 q30
                     have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 1)) q31 6
                     have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q32 _ q29
                     have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q22 _ q33
                     have q36 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (solveRadius C) (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)
                     have q41 := fun (q1 : ¬solveRadius C ≤ 1) => have q38 := (fun (q35 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (solveRadius C) (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) => have q37 := (@Iff.mpr
                       (solveRadius C ≤ 1) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (solveRadius C)
                       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q36 q35 :); (q1 q37 :) :); have q39 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s (solveRadius C)
                       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) false q38 q23 :);
                       (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
                          ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => q3) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log (solveRadius C)) fun h =>
                               OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)))
                               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log C) fun h => Real.log
                          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) fun h =>
                          OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) }) true q3 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 0))
                          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 0 _ 43 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 1)))) 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 5)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                          (Nat.pow 43 4)) 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 7))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                          (Nat.pow 43 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 6)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 7)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                          (Nat.pow 43 1)) 6) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 3))) 5))) q34 0
                          (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 43 rfl rfl) q39 :)
                     exact Classical.byContradiction q41))
  simp only [mul_one] at h'
  exact h'.mono (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := solveRadius C
                     have q3 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 2
                     let q4 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2
                     let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q2 q4
                     let q6 := Real.log q5
                     let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)
                     let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 (Real.log q7)
                     have q9 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C)
                            fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log q2) (Real.log q4)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6)))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
                       OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => q8)
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 0 (Real.log q4) 33 rfl rfl
                     have q10 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C)
                            fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log q2) (Real.log q4)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6)))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
                       OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => q8)
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 1 (Real.log C) 33 rfl rfl
                     have q11 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q9 _ _ q10 _ _ q3
                     have q12 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q11
                     have q13 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 33 rfl rfl) _ _ q9 _ _
                       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 33 rfl rfl) rfl
                     have q14 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q12 _ q13
                     have q15 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C)
                            fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log q2) (Real.log q4)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6)))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
                       OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => q8)
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 4
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) 33 rfl rfl
                     have q16 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C)
                            fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log q2) (Real.log q4)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6)))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
                       OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => q8)
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 5 q6 33 rfl rfl
                     have q17 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C)
                            fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log q2) (Real.log q4)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6)))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
                       OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => q8)
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 3
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) 33 rfl rfl
                     have q18 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6
                     have q19 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q18
                     have q20 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q19
                     have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 33 rfl rfl) _ _ q10 1 3
                       (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 3))
                     have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q20 _ q21
                     have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q14 _ q22
                     have q24 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)
                     have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C)
                            fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log q2) (Real.log q4)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6)))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
                       OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => q8)
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 7 (Real.log q7) 33 rfl rfl
                     have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C)
                            fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log q2) (Real.log q4)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6)))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
                       OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => q8)
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 6 (Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)) 33 rfl rfl
                     have q27 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C)
                            fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log q2) (Real.log q4)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6)))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
                       OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => q8)
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 8
                       (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 33 rfl rfl
                     have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ q27 q24
                     have q29 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q6 (Real.log q7)
                     have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 9 q8 33 rfl rfl) _ _ q25 _ _ q16 q29
                     have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q30
                     have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q28 _ q31
                     have q33 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (solveRadius_eq C)
                     have q34 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C)
                            fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log q2) (Real.log q4)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6)))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
                       OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => q8)
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 2 (Real.log q2) 33 rfl rfl
                     have q35 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C)
                            fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log q2) (Real.log q4)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6)))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
                       OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => q8)
                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 11 (Real.log
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) 33 rfl rfl
                     have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q34 _ _ q35 q33
                     have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q36
                     have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
                       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 11 _ 33 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 _ 33 rfl rfl) _ _ q27 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _))) _ q37
                     have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 _ 33 rfl rfl) _ _ q10 1 5
                       (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 5)) _ q38
                     have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q32 _ q39
                     have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q23 _ q40
                     have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q8 _ q41
                     let q45 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q7
                     have q46 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q5 q7
                     have q51 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
                     have q52 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q51 (one h)
                     have q53 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3) 1 rfl true
                     have q57 := fun (q50 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q7) => have q54 := (Iff.mp q53 (@Iff.mp _ _
                       (@OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ q7 rfl _ _) q50) :); have q55 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn
                       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C true q52 q54 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q55 :)
                     have q59 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C q4 1 rfl
                     have q64 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (solveRadius_eq C)
                     have q65 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                     have q66 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q65 true false
                     have q68 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (solveRadius_eq C)
                     have q87 := fun (q1 : (¬q2 * C ^ 2 ≤ (C ^ 3)⁻¹ :)) => have q49 := (fun (q44 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q45) =>
                       have q47 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q44 :); have q48 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q45) q46 q47 :);
                       (q1 q48 :) :); have q62 := (fun (q43 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q2) =>
                       have q58 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q2 true q43 :);
                       have q60 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q2 q4 q5 (@Eq.refl ℝ q5) true false q58 q59 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 q7 false
                       (Classical.byContradiction q49) q57 q60 :) :); have q72 := (fun (q67 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) => have q69 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2)
                       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q68 (@Iff.mpr _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q65 _ _)
                       (@OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q67)) :); have q70 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q2 q4 q5
                       (@Eq.refl ℝ q5) true false q69 q59 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 q7 false (Classical.byContradiction q49) q57 q70 :) :); have q73 := (@Iff.mpr
                       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q2) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q64 (Iff.mpr q66
                       (Classical.byContradiction q72)) :); have q77 := (fun (q63 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) =>
                       have q74 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q4 true q63 :); have q75 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q5 rfl _ _ q73 q74 :);
                       (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 q7 false (Classical.byContradiction q49) q57 q75 :) :);
                       have q78 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q2 q4 q5 rfl q62 q77 :); have q79 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q78 :);
                       have q80 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) false q79 :);
                       have q81 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q15 q80 :); have q82 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q42 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                       (Nat.pow 33 4)) q81 :); have q84 := (fun (q83 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q45) => q1 (@Iff.mpr _ _ q46 q83) :);
                       have q85 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q5 q7 false q84 q57 :);
                       (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
                          ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h =>
                               Real.log C) fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
                               OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                               OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h =>
                               q6))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
                          OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => q8)
                          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log
                          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) true q8 true
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 9)) (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 9 _ 33 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 1)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 3))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 5)))
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 3))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 6)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 1)) 3)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                          (Nat.pow 33 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 8)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                          (Nat.pow 33 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 5)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 10)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 1)) 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                          (Nat.pow 33 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 8))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                          (Nat.pow 33 11))))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 4))) q82 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 33 rfl rfl) q85 :)
                     exact Classical.byContradiction q87))

omit h in
lemma hasSeries_L (s : p.System x) (w : World) (r : Fin X.g → ℝ) (j) :
    w.HasSeries r (fun t => ∑ a, s.A j a * t a) (s.L j) :=
  w.hasSeries_sum _ fun a _ => (w.hasSeries_C _ _).mul (w.hasSeries_X r a)

lemma gauss_L (j) : w.Gauss (fun _ => solveRadius C) (s.L j) (C ^ 3)⁻¹ := by
  refine (hasSeries_L s w _ j).gauss fun t ht => ?_
  refine (w.v_sum _ _ (mul_nonneg h.pos.le h.solve_pos.le) ?_).trans ?_
  · exact fun a _ => by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := DFunLike.coe (World.v w) (s.A j a * t a)
                         let q3 := solveRadius C
                         let q4 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit C q3
                         let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)
                         let q6 := DFunLike.coe (World.v w) (s.A j a)
                         let q7 := DFunLike.coe (World.v w) (t a)
                         let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q6 q7
                         have q9 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                           ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h =>
                                Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
                                OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                                (Real.log q4)) fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q5) fun h => Real.log q2)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                           Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)))
                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q7) fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))
                           fun h => Real.log q8))) }) 0 (Real.log C) 29 rfl rfl
                         have q10 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                           ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h =>
                                Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
                                OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                                (Real.log q4)) fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q5) fun h => Real.log q2)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                           Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)))
                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q7) fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))
                           fun h => Real.log q8))) }) 1 (Real.log q3) 29 rfl rfl
                         have q11 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                           ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h =>
                                Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
                                OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                                (Real.log q4)) fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q5) fun h => Real.log q2)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                           Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)))
                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q7) fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))
                           fun h => Real.log q8))) }) 2 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) 29 rfl rfl
                         have q12 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                         have q13 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q12
                         have q14 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q13
                         have q15 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                           (Real.log q4)
                         have q16 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 29 rfl rfl) _ _
                           (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 4 _ 29 rfl rfl) _ _ q11 q15
                         have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q14 _ q16
                         have q18 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                           ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h =>
                                Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
                                OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                                (Real.log q4)) fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q5) fun h => Real.log q2)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                           Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)))
                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q7) fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))
                           fun h => Real.log q8))) }) 5 q5 29 rfl rfl
                         have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                           ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h =>
                                Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
                                OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                                (Real.log q4)) fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q5) fun h => Real.log q2)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                           Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)))
                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q7) fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))
                           fun h => Real.log q8))) }) 4 (Real.log q4) 29 rfl rfl
                         have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                           ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h =>
                                Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
                                OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                                (Real.log q4)) fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q5) fun h => Real.log q2)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                           Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)))
                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q7) fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))
                           fun h => Real.log q8))) }) 6 (Real.log q2) 29 rfl rfl
                         have q21 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)
                         have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q21
                         have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q22
                         have q24 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)
                         have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 _ 29 rfl rfl) _ _ q9 _ _
                           (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 8 _ 29 rfl rfl) q24
                         have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q23 _ q25
                         have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q17 _ q26
                         have q28 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)
                         have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 9 _ 29 rfl rfl) _ _
                           (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 _ 29 rfl rfl) _ _ q10 q28
                         have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q29
                         have q31 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                           ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h =>
                                Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
                                OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                                (Real.log q4)) fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q5) fun h => Real.log q2)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                           Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)))
                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q7) fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))
                           fun h => Real.log q8))) }) 8 (Real.log q6) 29 rfl rfl
                         have q32 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                           ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h =>
                                Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
                                OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                                (Real.log q4)) fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q5) fun h => Real.log q2)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                           Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)))
                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q7) fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))
                           fun h => Real.log q8))) }) 10 (Real.log q7) 29 rfl rfl
                         have q33 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                           ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h =>
                                Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
                                OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                                (Real.log q4)) fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q5) fun h => Real.log q2)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                           Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)))
                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q7) fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))
                           fun h => Real.log q8))) }) 11 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) 29 rfl rfl
                         have q34 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))
                         have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q31 _ _ q32 _ _ q33 q34
                         have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q30 _ q35
                         have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q20 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 13 _ 29 rfl rfl)
                           (@OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log q2 q8 (@OAI.NumberTheory.RankCircuits.Mist.Abs.mul _ _ _ _ _)))
                         have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
                           (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 _ 29 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 13 _ 29 rfl rfl) _ _ q33
                           (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))) _ q37
                         have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ q38
                         have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q27 _ q39
                         have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q5 _ q40
                         let q44 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 q7
                         have q45 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q7 q3
                         have q46 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q3 q7
                         have q48 := fun (q43 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q44) => have q47 := (@Iff.mpr _
                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q44) q46 q43 :); (Iff.mp q45 (ht a) q47 :)
                         have q49 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (solveRadius_eq C)
                         let q50 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)
                         have q51 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q50) true true
                         have q52 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5) 2 rfl true
                         have q56 := fun (q42 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) =>
                           have q53 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit C true q42 :); have q54 := (@Iff.mpr
                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q50) q49 (Iff.mpr q51
                           (Iff.mpr q52 q53)) :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q3 q7 false q48 (@And.left _ _ (@OAI.NumberTheory.RankCircuits.Mist.Abs.basic _ _ _ _)) q54 :)
                         have q60 := fun (q57 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) =>
                           have q58 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q3 true q57 :);
                           (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q3 q7 false q48 (@And.left _ _ (@OAI.NumberTheory.RankCircuits.Mist.Abs.basic _ _ _ _)) q58 :)
                         have q61 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit C q3 q4 rfl q56 q60
                         have q62 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q61
                         have q63 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                           (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) true q62
                         have q64 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                           ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h =>
                                Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
                                OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                                (Real.log q4)) fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q5) fun h => Real.log q2)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                           Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)))
                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q7) fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))
                           fun h => Real.log q8))) }) 3 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C)
                           (Real.log q3)) (Real.log q4)) 29 rfl rfl
                         have q65 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q5 _ _ _ q64 q63
                         have q66 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q41 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 3))) q65
                         have q69 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q4
                         have q76 := fun (q72 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false C) => have q73 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q72 :);
                           have q74 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3)
                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q50) q49 (Iff.mpr q51 (Iff.mpr q52 q73)) :);
                           (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q3 q7 false q48 (@And.left _ _ (@OAI.NumberTheory.RankCircuits.Mist.Abs.basic _ _ _ _)) q74 :)
                         have q77 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (solveRadius_eq C)
                         have q78 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q50) true false
                         have q79 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5) 2 rfl false
                         have q80 := Iff.mpr q78 (Iff.mpr q79 (Classical.byContradiction q76))
                         have q81 := @Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q3)
                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q50) q77 q80
                         have q82 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q4 rfl _ _ (Classical.byContradiction q76) q81
                         have q83 := @OAI.NumberTheory.RankCircuits.Mist.Abs.mul ℂ Complex.instField (World.v w) (s.A j a) (t a)
                         have q84 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true q83
                         have q89 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q6 C
                         have q90 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 C)) q89
                           (A h j a)
                         have q92 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                           ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h =>
                                Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
                                OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                                (Real.log q4)) fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q5) fun h => Real.log q2)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                           Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)))
                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q7) fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))
                           fun h => Real.log q8))) }) 7 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) 29 rfl rfl
                         have q97 := fun (q94 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q44) => have q95 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q94 :);
                           have q96 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q44) q46 q95 :); (Iff.mp q45 (ht a) q96 :)
                         have q104 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                           ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h =>
                                Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
                                OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                                (Real.log q4)) fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q5) fun h => Real.log q2)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                           Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)))
                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q7) fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))
                           fun h => Real.log q8))) }) 9 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)) 29 rfl rfl
                         have q121 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                           ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h =>
                                Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
                                OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                                (Real.log q4)) fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q5) fun h => Real.log q2)))
                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                           Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)))
                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q7) fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h =>
                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))
                           fun h => Real.log q8))) }) 12 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6)
                           (Real.log q7)) (Real.log q8)) 29 rfl rfl
                         have q129 := fun (q126 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q4) => have q127 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q82 q126 :);
                           (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit C q3 q4 rfl q56 q60 q127 :)
                         have q132 := fun (q1 : ¬q2 ≤ C * q3) => have q71 := (fun (q68 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                           (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q4)) => have q70 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                           (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q4)) q69 q68 :); (q1 q70 :) :); have q88 := (fun
                           (q67 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) => have q85 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ q7 q8 rfl _ false q67 (@And.left _ _
                           (@OAI.NumberTheory.RankCircuits.Mist.Abs.basic _ _ _ _)) :); have q86 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2)
                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q8) q84 q85 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q4 false q71 q82 q86 :) :);
                           have q91 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q6 C false q90 q88 :); have q93 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q92 q91 :); have q102 := (fun
                           (q98 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q7) => have q99 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ q6 _ q8 rfl false _ (@And.left _ _
                           (@OAI.NumberTheory.RankCircuits.Mist.Abs.basic _ _ _ _)) q98 :); have q100 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2)
                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q8) q84 q99 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q4 false q71 q82 q100 :) :);
                           have q103 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_l q3 q7 false (Classical.byContradiction q97) q102 :); have q105 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q5 false _ _ q104 q103 :);
                           have q111 := (fun (q106 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) =>
                           have q107 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q6 true q106 :); have q108 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ q7 q8 rfl _ false q107
                           (@And.left _ _ (@OAI.NumberTheory.RankCircuits.Mist.Abs.basic _ _ _ _)) :); have q109 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2)
                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q8) q84 q108 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q4 false q71 q82 q109 :) :); have q117 := (fun
                           (q112 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q7) =>
                           have q113 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q7 true q112 :); have q114 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ q6 _ q8 rfl false _
                           (@And.left _ _ (@OAI.NumberTheory.RankCircuits.Mist.Abs.basic _ _ _ _)) q113 :); have q115 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2)
                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q8) q84 q114 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q4 false q71 q82 q115 :) :);
                           have q118 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q6 q7 q8 rfl q111 q117 :); have q119 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q118 :);
                           have q120 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                           (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) false q119 :);
                           have q122 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q5 _ _ _ q121 q120 :); have q123 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                           (Nat.pow 29 9)) q105 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 12)) q122 :); have q124 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 7))) q93 _ q123 :); have q125 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q66 _ q124 :);
                           have q130 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q2 q4 false q71 q129 :);
                           (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
                              ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h =>
                                   Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
                                   OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
                                   (Real.log q4)) fun h => Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q5) fun h => Real.log q2)))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q7)))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q7) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))
                              fun h => Real.log q8))) }) true q5 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 5)) (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 5 _ 29 rfl rfl)
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                              (Nat.pow 29 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 2)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 6))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                              (Nat.pow 29 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 8))))))
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 10)))
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 1))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 11))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                              (Nat.pow 29 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 11))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                              (Nat.pow 29 13)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 3)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                              (Nat.pow 29 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 12))))) q125 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 29 rfl rfl) q130 :)
                         exact Classical.byContradiction q132)
  · rw [Finset.card_univ]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := World.loss w (Nat.cast (Fintype.card (Fin (AV.g X))))
     let q3 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit C (solveRadius C)
     let q4 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q2 q3
     let q5 := Real.log q4
     let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3)
     let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)
     have q8 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 41, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) fun h => Real.log (solveRadius C))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) (Real.log q3)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => Real.log q2)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => q5) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => q7) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 0 (Real.log C) 41 rfl rfl
     have q9 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 41, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) fun h => Real.log (solveRadius C))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) (Real.log q3)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => Real.log q2)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => q5) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => q7) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 1 (Real.log (solveRadius C)) 41 rfl rfl
     have q10 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 41, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) fun h => Real.log (solveRadius C))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) (Real.log q3)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => Real.log q2)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => q5) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => q7) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 2 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) 41 rfl rfl
     have q11 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C)))
     have q12 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q11
     have q13 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 41 rfl rfl) _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 4 _ 41 rfl rfl) _ _ q10 (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))
     have q14 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q12 _ q13
     have q15 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 41, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) fun h => Real.log (solveRadius C))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) (Real.log q3)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => Real.log q2)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => q5) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => q7) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 7 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) 41 rfl rfl
     have q16 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 41, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) fun h => Real.log (solveRadius C))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) (Real.log q3)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => Real.log q2)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => q5) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => q7) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 8 q5 41 rfl rfl
     have q17 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 41, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) fun h => Real.log (solveRadius C))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) (Real.log q3)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => Real.log q2)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => q5) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => q7) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 6 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) 41 rfl rfl
     have q18 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5
     have q19 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q18
     have q20 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q19
     have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 9 _ 41 rfl rfl) _ _ q8 1 3
       (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 3))
     have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q20 _ q21
     have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 5 _ 41 rfl rfl) _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 4 _ 41 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 41 rfl rfl) rfl) _ q22
     have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q14 _ q23
     have q25 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)
     have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 q7 41 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 _ 41 rfl rfl) _ _ q16 q25
     have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q26
     have q28 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)
     have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 13 _ 41 rfl rfl) _ _ q8 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 5 _ 41 rfl rfl) q28
     have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q27 _ q29
     have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 _ 41 rfl rfl) _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 9 _ 41 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 11 _ 41 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _)) _ q30
     have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q9 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 15 _ 41 rfl rfl)
       (@OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (@solveRadius_eq C)))
     have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 15 _ 41 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 14 _ 41 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 11 _ 41 rfl rfl)
       (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _))) _ q32
     have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 14 _ 41 rfl rfl) _ _ q8 1 5
       (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 5)) _ q33
     have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q31 _ q34
     have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ q35
     have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q7 _ q36
     let q40 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q6
     have q41 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q4 q6
     have q46 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
     have q47 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q46 (one h)
     have q48 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3) 1 rfl true
     have q52 := fun (q45 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) => have q49 := (Iff.mp q48 (@Iff.mp _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ q6 rfl _ _) q45) :);
       have q50 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C true q47 q49 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q50 :)
     have q59 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 41, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) fun h => Real.log (solveRadius C))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) (Real.log q3)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => Real.log q2)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => q5) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => q7) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 3 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) (Real.log q3)) 41 rfl rfl
     have q70 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3) 1 rfl false
     have q71 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q6) true false
     have q73 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q6) true true
     have q77 := fun (q72 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q6) => have q74 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q72 :);
       have q75 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C true q47 (Iff.mp q48 (Iff.mp q73 q74)) :);
       (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q75 :)
     have q78 := Iff.mp q70 (Iff.mp q71 (Classical.byContradiction q77))
     have q79 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (solveRadius_eq C)
     have q80 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
     have q81 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q80 true false
     have q82 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5) 2 rfl false
     have q83 := @Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false (solveRadius C)) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false
       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q79 (Iff.mpr q81 (Iff.mpr q82 q78))
     have q84 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q3 rfl _ _ q78 q83
     have q88 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 C
     have q89 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 C)) q88 (g h)
     have q91 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 41, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) fun h => Real.log (solveRadius C))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C))) (Real.log q3)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => Real.log q2)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => q5) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => q7) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 13 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) 41 rfl rfl
     have q99 := fun (q1 : (¬q2 * (C * solveRadius C) ≤ (C ^ 3)⁻¹ :)) => have q44 := (fun (q39 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q40) =>
       have q42 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q39 :); have q43 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q40) q41 q42 :); (q1 q43 :) :);
       have q56 := (fun (q38 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) =>
       have q53 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q2 q3 q4 rfl q38 :);
       have q54 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q4 true q53 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q4 q6 false (Classical.byContradiction q44) q52 q54 :) :);
       have q57 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q56 :); have q58 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C)))
       (Real.log q3)) false q57 :); have q60 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q59 q58 :); have q61 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q37
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 3)) q60 :); have q65 := (fun (q62 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) =>
       have q63 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q4 true q62 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q4 q6 false (Classical.byContradiction q44) q52 q63 :) :);
       have q66 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q65 :); have q67 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) false q66 :);
       have q68 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q15 q67 :); have q87 := (fun (q69 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) =>
       have q85 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q4 rfl _ false q69 q84 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q4 q6 false (Classical.byContradiction q44) q52 q85 :) :);
       have q90 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 C false q89 q87 :); have q92 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q91 q90 :);
       have q93 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 7)) q68 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 41 13))) q92 :); have q94 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q61 _ q93 :); have q96 := (fun (q95 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q40) =>
       q1 (@Iff.mpr _ _ q41 q95) :); have q97 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q4 q6 false q96 q52 :);
       (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
          ({ base := 41, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) fun h => Real.log (solveRadius C))
               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C)))
               fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log (solveRadius C)))
               (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h =>
               Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))
               fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5)))
               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => q5) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q6) fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => q7) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) true q7 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 12))
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 _ 41 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 41 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 3))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 2)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 4)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 6)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 8)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 6))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 9)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 0)) 3))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 11)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 8))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 13))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 5)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 14)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 0)) 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 14)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 11))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 1)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 15)))))))))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 41 13))))) q94 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 41 rfl rfl) q97 :)
     exact Classical.byContradiction q99)

variable [SmoothKit]

lemma gauss_disp (j) : w.Gauss (fun _ => solveRadius C) (p.disp x j) 1 := by
  rw [s.disp_eq h.reg]
  exact (h.gauss_rev j).subst h.gauss_L (fun _ => by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3) 1 rfl true
                                                      have q3 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
                                                      have q4 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q3 true true
                                                      have q6 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
                                                      have q10 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
                                                      have q11 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q10
                                                        (one h)
                                                      have q14 := fun (q1 : (¬0 < (C ^ 3)⁻¹ :)) => have q8 := (fun (q5 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))) =>
                                                        have q7 := (@Iff.mpr (0 < (C ^ 3)⁻¹ :) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))) q6 q5 :);
                                                        (q1 q7 :) :); have q9 := (Iff.mp q2 (Iff.mp q4 (Classical.byContradiction q8)) :); have q12 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C true q11 q9 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q12 :)
                                                      exact Classical.byContradiction q14)) s.L_cc

lemma gauss_aff (j) : w.Gauss (fun _ => solveRadius C) ((p.arc x).aff X.den j) (C ^ 2) := by
  rw [arc_aff_eq]
  refine ((h.gauss_disp j).add (w.gauss_C ..)).mono ?_
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := World.loss w 2
   let q4 := DFunLike.coe (World.v w) (PV.aff X.toPV x (AV.den X) j)
   let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sup OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q4
   let q6 := Real.log q5
   let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q3 q5
   let q8 := Real.log q7
   let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2
   let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q8 (Real.log q9)
   let q11 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 27) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1) (fun (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) fun (h : Nat) => q6))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (fun (h : Nat) => Real.log q3) fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) q6) q8) fun (h : Nat) => q8)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (fun (h : Nat) => Real.log q9) fun (h : Nat) => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
     (nat_lit 9) (fun (h : Nat) => q10) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
     (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 (Real.log q4))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 13) (fun (h : Nat) => Real.log q4) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (Real.log q4) (Real.log C)))))
   have q12 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q11 3 (Real.log q3) 27 rfl rfl
   have q13 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q11 2 q6 27 rfl rfl
   have q14 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q11 4 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) q6) 27 rfl rfl
   have q15 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) q6)
   have q16 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q15
   have q17 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q11 6 q8 27 rfl rfl
   have q18 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q11 5 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) q6) q8) 27 rfl rfl
   have q19 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) q6) q8
   have q20 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q18 _ _ q17 _ _ q14 q19
   have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q20
   have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q16 _ q21
   have q23 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q11 1 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) 27 rfl rfl
   have q24 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q6 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
   have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q11 0 _ 27 rfl rfl) _ _ q23 _ _ q13 q24
   have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q25 _ q22
   have q27 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q11 7 (Real.log q9) 27 rfl rfl
   have q28 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q11 8 (Real.log C) 27 rfl rfl
   have q29 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 2
   have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q27 _ _ q28 _ _ q29
   have q31 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q11 9 q10 27 rfl rfl
   have q32 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q8 (Real.log q9)
   have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q31 _ _ q27 _ _ q17 q32
   have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q33
   have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q30 _ q34
   have q36 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q11 10 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) 27 rfl rfl
   have q37 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)
   have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q36 _ _ q28 _ _ q23 q37
   have q39 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)
   have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q11 11 _ 27 rfl rfl) _ _ q28 _ _ q12 q39
   have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q38 _ q40
   have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q35 _ q41
   have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q26 _ q42
   have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q10 _ q43
   have q46 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q11 14 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)) 27 rfl rfl
   have q47 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q11 13 (Real.log q4) 27 rfl rfl
   have q48 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)
   have q49 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q46 _ _ q28 _ _ q47 q48
   have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q40 _ q49
   have q51 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q35 _ q50
   have q52 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q11 12 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 (Real.log q4)) 27 rfl rfl
   have q53 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q6 (Real.log q4)
   have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q52 _ _ q47 _ _ q13 q53
   have q55 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q54 _ q22
   have q56 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q55 _ q51
   have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q10 _ q56
   have q65 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q7 q9
   have q68 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C q9 1 rfl
   have q76 := OAI.NumberTheory.RankCircuits.Tropic.Op.maxY OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q4
   have q77 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q4 false q76 (@And.left _ _ (@OAI.NumberTheory.RankCircuits.Mist.Abs.basic _ _ _ _))
   have q81 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q3 C
   have q82 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 C)) q81 (two h)
   have q96 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q4 C
   have q97 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 C)) q96 (aff h j)
   have q104 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q9 1 rfl
   have q119 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
   have q120 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
   have q121 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q120 (one h)
   have q122 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C false q121 q119
   have q123 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q10 true _ _ q36 q122
   have q128 := fun (q1 : (¬q3 * max 1 q4 ≤ C ^ 2 :)) => have q67 := (fun (q64 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 q9)) => have q66 := (@Iff.mpr (q3 * max 1 q4 ≤ C ^ 2 :) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 q9)) q65 q64 :); (q1 q66 :) :); have q71 := (fun
     (q63 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q7) => have q69 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q7 true q63 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q7 q9 false q67 q68 q69 :) :); have q72 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q71 :);
     have q73 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) q6) q8) false q72 :); have q74 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q18 q73 :); have q80 := (fun
     (q75 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) => have q78 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q5 q7
     (@Eq.refl ℝ q7) true false q75 q77 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q7 q9 false q67 q68 q78 :) :); have q83 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 C false q82 q80 :);
     have q84 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q10 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q11 11 _ 27 rfl rfl) q83 :); have q90 := (fun
     (q86 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q3) => have q87 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q86 :);
     have q88 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q5 q7 rfl true false q87 q77 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q7 q9 false q67 q68 q88 :) :);
     have q111 := (fun (q103 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9) => have q105 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q68 q103 :); have q106 := (@Iff.mp
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q104 q105 :);
     have q107 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit C true q106 :); have q108 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 C true q82 q107 :);
     have q109 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q5 q7 rfl true false q108 q77 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q7 q9 false q67 q68 q109 :) :);
     have q112 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q7 q9 false q67 q111 :); have q114 := (fun (q45 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) =>
     have q58 := (OAI.NumberTheory.RankCircuits.Tropic.Op.maxComp _ _ _ q45 :); have q59 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q58 :);
     have q60 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 (Real.log q4)) true q59 :);
     have q61 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q52 q60 :); have q62 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q57 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 12))) q61 :); have q91 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q58 :); have q95 := (fun
     (q85 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q4) => have q92 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q4 true q91 q85 :);
     have q93 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q5 q7 (@Eq.refl ℝ q7) false true (Classical.byContradiction q90) q92 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q7 q9 false q67 q68 q93 :) :); have q98 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q4 C false q97 q95 :);
     have q99 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q10 true _ _ q46 q98 :); have q100 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 11))) q84 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 14))) q99 :);
     have q101 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 5)) q74 _ q100 :); have q102 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q62 _ q101 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q11 true q10 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 9)) q31 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 27 4)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 5))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 4))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 7)) 1)
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 8)) 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 7)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 6)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 3)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 14))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 13))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 12)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 27 14)))))) q102 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q11 _ 27 rfl rfl) q112 :) :); have q115 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ (Classical.byContradiction q114) :);
     have q116 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) true q115 :); have q117 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q11 0 _ 27 rfl rfl) q116 :); have q118 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q44 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 0))) q117 :); have q124 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 10))) q123 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 11))) q84 :);
     have q125 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 5)) q74 _ q124 :); have q126 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q118 _ q125 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q11 true q10 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 9))
        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 9 _ 27 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 0))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 2)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 4)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 4))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 7)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 8)) 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 27 6)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 10))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 1)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 3))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 0)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 10)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 27 11)))))) q126 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q11 _ 27 rfl rfl) q112 :)
   exact Classical.byContradiction q128)

lemma sum_aff {y : X} (hy : X.coord y X.den ≠ 0)
    (hz : X.aff y X.den - X.aff x X.den ∈ w.disc (fun _ => solveRadius C))
    (ht : p.eval y - p.eval x ∈ w.disc (fun _ => solveRadius C))
    (j) :
    w.sum ((p.arc x).aff X.den j) (p.eval y - p.eval x) = X.aff y X.den j := by
  let z := X.aff y X.den - X.aff x X.den
  let t := p.eval y - p.eval x
  have he : (fun i => w.sum (s.Q i) z) = (fun i => w.sum (s.L i) t) := by
    funext i
    unfold System.Q
    rw [w.sum_poly, (hasSeries_L s w _ _).sum_eq ht]
    exact s.eqn i y hy
  have hr : ∀ _ : X.ι, 0 < (C ^ 3)⁻¹ := fun _ => by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3) 1 rfl true
                                                     have q3 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
                                                     have q4 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q3 true true
                                                     have q6 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))
                                                     have q10 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
                                                     have q11 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q10
                                                       (one h)
                                                     have q14 := fun (q1 : (¬0 < (C ^ 3)⁻¹ :)) => have q8 := (fun (q5 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))) =>
                                                       have q7 := (@Iff.mpr (0 < (C ^ 3)⁻¹ :) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 3))) q6 q5 :);
                                                       (q1 q7 :) :); have q9 := (Iff.mp q2 (Iff.mp q4 (Classical.byContradiction q8)) :); have q12 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C true q11 q9 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q12 :)
                                                     exact Classical.byContradiction q14)
  rw [arc_aff_eq, (h.gauss_disp j).converges.sum_add (w.converges_C _ _) ht, w.sum_C,
    s.disp_eq h.reg, (h.gauss_rev j).sum_subst h.gauss_L hr s.L_cc ht,
    ← he, ← (h.gauss_rev j).sum_subst h.gauss_Q hr s.unipotent_Q.cc hz,
    s.unipotent_Q.subst_revert_right, w.sum_X, Pi.sub_apply, sub_add_cancel]

lemma gauss_coord (j) :
    w.Gauss (fun _ => discRadius C) ((p.arc x).coord j) (discRadius C)⁻¹ := by
  have hn : X.coord (p.arc x).base X.den ≠ 0 := by simpa using h.reg.1
  let F := (p.arc x).aff X.den (X.lead x)
  have hc : constantCoeff F = (X.coord x X.den)⁻¹ := by
    rw [arc_aff_cc, PV.aff, X.coord_lead, one_div]
  have hid : (p.arc x).coord X.den = F⁻¹ := by
    refine left_inv_eq_right_inv ?_ (MvPowerSeries.mul_inv_cancel F
      (hc.symm ▸ inv_ne_zero h.reg.1))
    rw [mul_comm, (p.arc x).aff_mul_coord hn]
    simpa using (p.arc x).norm
  have hd : w.Gauss (fun _ => discRadius C) (F - MvPowerSeries.C (constantCoeff F))
      (C ^ 2)⁻¹ := by
    rw [arc_aff_cc]
    have hd := (h.gauss_disp (X.lead x)).shrink (p.disp_cc x _)
      (div_pos h.disc_pos h.solve_pos) (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := discRadius C
                                            let q3 := solveRadius C
                                            have q4 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q3
                                            let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3
                                            let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q2 q3
                                            let q7 := Real.log q6
                                            let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
                                            let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 (Real.log q8)
                                            have q10 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                              ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q5)
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5)) q7) fun h => q7)))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q9) fun h => Real.log q8)
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                              (Real.log C)) fun h => Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)))
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 0 (Real.log q5) 129 rfl rfl
                                            have q11 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                              ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q5)
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5)) q7) fun h => q7)))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q9) fun h => Real.log q8)
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                              (Real.log C)) fun h => Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)))
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 1 (Real.log q3) 129 rfl rfl
                                            have q12 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                              ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q5)
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5)) q7) fun h => q7)))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q9) fun h => Real.log q8)
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                              (Real.log C)) fun h => Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)))
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 2
                                              (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 129 rfl rfl
                                            have q13 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q4
                                            have q14 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q13
                                            have q15 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 129 rfl rfl) _ _ q10 _ _
                                              (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 4 _ 129 rfl rfl) rfl
                                            have q16 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q14 _ q15
                                            have q17 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q7 (Real.log q8)
                                            have q18 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                              ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q5)
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5)) q7) fun h => q7)))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q9) fun h => Real.log q8)
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                              (Real.log C)) fun h => Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)))
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 7 q9 129 rfl rfl
                                            have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                              ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q5)
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5)) q7) fun h => q7)))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q9) fun h => Real.log q8)
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                              (Real.log C)) fun h => Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)))
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 8 (Real.log q8) 129 rfl rfl
                                            have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                              ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q5)
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5)) q7) fun h => q7)))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q9) fun h => Real.log q8)
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                              (Real.log C)) fun h => Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)))
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 6 q7 129 rfl rfl
                                            have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q17
                                            have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q21
                                            have q23 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C)
                                            have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 9 _ 129 rfl rfl) _ _
                                              (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 _ 129 rfl rfl) _ _ q19 q23
                                            have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q24 15
                                            have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q22 _ q25
                                            have q27 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                              ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q5)
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5)) q7) fun h => q7)))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q9) fun h => Real.log q8)
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                              (Real.log C)) fun h => Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)))
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 5 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5)) q7) 129 rfl rfl
                                            have q28 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                              ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q5)
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5)) q7) fun h => q7)))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q9) fun h => Real.log q8)
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                              (Real.log C)) fun h => Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)))
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 4 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                              (Real.log q2) (Real.log q5)) 129 rfl rfl
                                            have q29 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                              (Real.log q5)) q7
                                            have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q27 _ _ q20 _ _ q28 q29
                                            have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q30
                                            have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q31 _ q26
                                            have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q16 _ q32
                                            have q34 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (discRadius_eq C)
                                            have q35 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                              ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q5)
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5)) q7) fun h => q7)))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q9) fun h => Real.log q8)
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                              (Real.log C)) fun h => Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)))
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 3 (Real.log q2) 129 rfl rfl
                                            have q36 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                              ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q5)
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5)) q7) fun h => q7)))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q9) fun h => Real.log q8)
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                              (Real.log C)) fun h => Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)))
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 12 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) 129 rfl rfl
                                            have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q35 _ _ q36 q34
                                            have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q37
                                            have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
                                              (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 _ 129 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 11 _ 129 rfl rfl) _ _ q12
                                              (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _))) _ q38
                                            have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _
                                              (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 11 _ 129 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 _ 129 rfl rfl) 1 20
                                              (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 20)) _ q39
                                            have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
                                              (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 14 _ 129 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 13 _ 129 rfl rfl) _ _ q12
                                              (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q11 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 14 _ 129 rfl rfl)
                                              (@OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log q3 _ (@solveRadius_eq C)))
                                            have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _
                                              (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 13 _ 129 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 _ 129 rfl rfl) 1 5
                                              (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 5))) _ q41
                                            have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q40 _ q42
                                            have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q33 _ q43
                                            have q45 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q9 _ q44
                                            have q46 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                            have q47 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q46
                                            have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q12 q47
                                            have q49 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q45 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 2))) q48
                                            have q50 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q2 q3
                                            let q53 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8
                                            have q54 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8
                                            have q58 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
                                            have q60 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q3 q5 rfl true false
                                            have q61 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (solveRadius_eq C)
                                            have q62 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                            have q63 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q62 true false
                                            have q64 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5) 2 rfl false
                                            have q66 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q3 q5 rfl true true
                                            have q67 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (solveRadius_eq C)
                                            have q68 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q62 true true
                                            have q69 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5) 2 rfl true
                                            have q72 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (discRadius_eq C)
                                            have q73 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                            have q74 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q73 true false
                                            have q75 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20) 10 rfl
                                            have q76 := @Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q2)
                                              (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) q72 (Iff.mpr q74 q75)
                                            have q86 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q3 q5 rfl false false
                                            have q95 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q8 C
                                            have q96 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q8 C)) q95 (one h)
                                            have q97 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q8 C false q96 q58
                                            have q98 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                              ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q5)
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                                                   OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5)) q7) fun h => q7)))
                                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q9) fun h => Real.log q8)
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                              (Real.log C)) fun h => Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)))
                                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                              fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) 9 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                              (Real.log q8) (Real.log C)) 129 rfl rfl
                                            have q99 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q9 true _ _ q98 q97
                                            have q100 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 9))) q99 15
                                            have q101 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) false Real.log_one
                                            have q102 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q19 q101
                                            have q103 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 8)) q102 16
                                            have q104 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q103 _ q100
                                            have q111 := fun (q1 : ¬q2 / q3 ≤ 1) => have q57 := (fun (q52 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q53) =>
                                              have q55 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q52 :); have q56 := (@Iff.mpr (q2 / q3 ≤ 1)
                                              (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q53) q54 q55 :); (q1 q56 :) :); have q79 := (fun
                                              (q65 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false C) => have q70 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q65 :);
                                              have q71 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3)
                                              (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q67 (Iff.mpr q68 (Iff.mpr q69 q70)) :);
                                              have q77 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q6 q50 _ _ q76 (Iff.mpr q66 q71) :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q6 q8 false
                                              (Classical.byContradiction q57) q58 q77 :) :); have q80 := (Iff.mpr q63 (Iff.mpr q64 (Classical.byContradiction q79)) :); have q81 := (@Iff.mpr
                                              (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q3) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q61 q80 :);
                                              have q84 := (fun (q51 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q2) =>
                                              have q59 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q2 true q51 :);
                                              have q82 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q6 q50 _ _ q59 (Iff.mpr q60 q81) :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q6 q8 false
                                              (Classical.byContradiction q57) q58 q82 :) :); have q90 := (fun (q85 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q5) =>
                                              have q87 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q3 true (Iff.mp q86 q85) :);
                                              have q88 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q6 q50 _ _ q76 (Iff.mpr q66 q87) :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q6 q8 false
                                              (Classical.byContradiction q57) q58 q88 :) :); have q91 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q2 q5 q6 q50 q84 q90 :);
                                              have q92 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q50 q91 :); have q93 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
                                              (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                              (Real.log q5)) q7) false q92 :); have q94 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q27 q93 :); have q105 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
                                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 5)) q94 _ q104 :); have q106 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q49 _ q105 :); have q108 := (fun
                                              (q107 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q53) => q1 (@Iff.mpr _ _ q54 q107) :);
                                              have q109 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q6 q8 false q108 q58 :);
                                              (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
                                                 ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                                      (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q5)
                                                      (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                      OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                      (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                                                      OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5))
                                                      (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                      (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q5)) q7) fun h => q7)))
                                                      (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q9) fun h => Real.log q8)
                                                 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                                 (Real.log C)) fun h => Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                                 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)) fun h => Real.log
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)))
                                                 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))))) }) true q9 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 7))
                                                 (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 _ 129 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 0))
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 2)))))
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 3))
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 4)))))
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 4))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 7))
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 6)))))
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 8)))) 15)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 11)) 1)
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 10)) 20)))
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 12)))))))
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 13)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 10)) 5)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 14))
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 2))))
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 1)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 14)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 2))))
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 8)) 16) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 9))) 15)))) q106 0
                                                 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 129 rfl rfl) q109 :)
                                            exact Classical.byContradiction q111))
    simp only [div_mul_cancel₀ _ h.solve_pos.ne'] at hd
    exact hd.mono (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := discRadius C
                       let q3 := solveRadius C
                       let q4 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q2 q3
                       let q5 := Real.log q4
                       let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q4 (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)
                       let q7 := Real.log q6
                       let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)
                       let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 (Real.log q8)
                       have q10 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                         ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) 3 (Real.log q2) 129 rfl rfl
                       have q11 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                         ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) 0 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) 129 rfl rfl
                       have q12 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                         ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) 4 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) 129 rfl rfl
                       have q13 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))
                       have q14 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q13
                       have q15 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                         ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) 5 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) 129 rfl rfl
                       have q16 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                         ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) 6 q5 129 rfl rfl
                       have q17 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5
                       have q18 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q12 q17
                       have q19 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q18
                       have q20 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q14 _ q19
                       have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
                         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 0 _ 129 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 1 _ 129 rfl rfl) _ _
                         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 129 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q3))) _ q20
                       have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q16 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 _ 129 rfl rfl) _ _
                         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 8 _ 129 rfl rfl) rfl
                       have q23 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                         ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) 9 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7) 129 rfl rfl
                       have q24 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                         ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) 10 q7 129 rfl rfl
                       have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                         ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) 8 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) 129 rfl rfl
                       have q26 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7
                       have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ q25 q26
                       have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q27
                       have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q22 _ q28
                       have q30 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 2
                       have q31 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                         ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) 11 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) 129 rfl rfl
                       have q32 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                         ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) 12 (Real.log C) 129 rfl rfl
                       have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q31 _ _ q32 _ _ q30
                       have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q33
                       have q35 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)
                       have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 13 _ 129 rfl rfl) _ _ q31 _ _
                         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 129 rfl rfl) q35
                       have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q34 _ q36
                       have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q29 _ q37
                       have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q21 _ q38
                       have q40 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q7 (Real.log q8)
                       have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 14 q9 129 rfl rfl) _ _
                         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 13 _ 129 rfl rfl) _ _ q24 q40
                       have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q41
                       have q43 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)
                       have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 15 _ 129 rfl rfl) _ _ q32 _ _
                         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 _ 129 rfl rfl) q43
                       have q45 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q44 13
                       have q46 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q42 _ q45
                       have q47 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 16 _ 129 rfl rfl) _ _ q32 1 20
                         (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 20)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
                         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 17 _ 129 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 16 _ 129 rfl rfl) _ _
                         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 129 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _)))
                       have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q46 _ q47
                       have q49 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q10 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 17 _ 129 rfl rfl)
                         (@OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log q2 _ (@discRadius_eq C)))
                       have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q49 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _
                         (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 18 _ 129 rfl rfl) _ _ q32 1 5 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 5)))
                       have q51 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)
                       have q52 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                         ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) 19 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) 129 rfl rfl
                       have q53 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                         ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) 18 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) 129 rfl rfl
                       have q54 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                         ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) 2 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 129 rfl rfl
                       have q55 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q52 _ _ q53 _ _ q54 q51
                       have q56 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (solveRadius_eq C)
                       have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 1 _ 129 rfl rfl) _ _ q52 q56
                       have q58 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q55 _ q57
                       have q59 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q50 _ q58
                       have q60 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q48 _ q59
                       have q61 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q39 _ q60
                       have q62 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q9 _ q61
                       have q63 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q2 q3
                       have q66 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8
                       have q71 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q8) true false
                       have q72 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2) 1 rfl
                       have q86 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
                       have q87 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
                       have q88 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q87 (one h)
                       have q89 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C false q88 q86
                       have q90 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                         ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) 15 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) 129 rfl rfl
                       have q91 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q9 true _ _ q90 q89
                       have q92 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 15))) q91 13
                       have q94 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) false Real.log_one
                       have q95 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                         ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) 7 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) 129 rfl rfl
                       have q96 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q95 q94
                       have q97 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 7)) q96 12
                       have q101 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (discRadius_eq C)
                       have q102 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                       have q103 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q102 true true
                       have q104 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20) 19 rfl
                       have q105 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2) 1 rfl
                       have q106 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q8) false false
                       have q112 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (discRadius_eq C)
                       have q113 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q102 true false
                       have q114 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20) 10 rfl
                       have q115 := @Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q2) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) q112 (Iff.mpr q113 q114)
                       have q124 := fun (q1 : (¬q2 / q3 * 1 ≤ (C ^ 2)⁻¹ :)) => have q68 := (fun (q65 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8)) => have q67 := (@Iff.mpr (q2 / q3 * 1 ≤ (C ^ 2)⁻¹ :)
                         (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8)) q66 q65 :); (q1 q67 :) :);
                         have q74 := (fun (q64 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) =>
                         have q69 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q4 (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q6
                         (@Eq.refl ℝ q6) q64 :); have q70 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q6 true q69 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q8 false q68
                         (Iff.mpr q71 q72) q70 :) :); have q75 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q63 q74 :); have q76 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) false q75 :); have q77 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q15 q76 :);
                         have q78 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q62 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 5)) q77 :); have q82 := (fun
                         (q79 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) =>
                         have q80 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q6 true q79 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q8 false q68 (Iff.mpr q71 q72) q80 :) :);
                         have q83 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q82 :); have q84 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7) false q83 :); have q85 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q23 q84 :);
                         have q93 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 9)) q85 _ q92 :);
                         have q98 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q97 _ q93 :); have q99 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q78 _ q98 :); have q121 := (fun
                         (q100 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q8) => have q107 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q71 q72) q100 :);
                         have q108 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                         (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q105 (Iff.mp q106 q107) :); have q109 := (@Iff.mpr
                         (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                         (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q104 q108 :); have q110 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q109 :); have q111 := (@Iff.mpr
                         (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) q101 (Iff.mpr q103 q110) :);
                         have q116 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q115 q111 :); have q117 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q2
                         (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3) q4 q63 q116 :); have q118 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q4
                         (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q6 (@Eq.refl ℝ q6) q117 :);
                         have q119 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q6 true q118 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q8 false q68
                         (Iff.mpr q71 q72) q119 :) :); have q122 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q6 q8 false q68 q121 :);
                         (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
                            ({ base := 129, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
                                 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                 OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => Real.log q2) fun h =>
                                 OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))))
                                 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                 OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
                                 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h =>
                                 Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h =>
                                 OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) fun h =>
                                 OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log
                                 (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q7)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => q7) fun h => Real.log
                            (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log C)
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q8) fun h => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                            (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                            (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => Real.log
                            (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                            (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)))))) }) true q9 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 14))
                            (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 14 _ 129 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                            (Nat.pow 129 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                            (Nat.pow 129 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 4)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                            (Nat.pow 129 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 4))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 6))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 8))))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 9))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 8))))))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 11)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 12)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 2))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 14)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 10))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 12)))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 7)))) 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 16)) 1)
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 12)) 20)))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 17))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 16))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 2)))))))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 17)))))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                            (Nat.pow 129 18)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 12)) 5)))))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 19))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 18))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 2))))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 1)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                            (Nat.pow 129 19)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 7)) 12) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 9))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 15))) 13)))) q99 0
                            (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 129 rfl rfl) q122 :)
                       exact Classical.byContradiction q124))
  have hi := hd.inv_loss (by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2) 1 rfl
                              have q3 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                              have q4 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q3 false false
                              have q6 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                              have q9 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q3 true false
                              have q10 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2) 1 rfl
                              have q14 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
                              have q15 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q14 (one h)
                              have q18 := fun (q1 : (¬0 < (C ^ 2)⁻¹ :)) => have q8 := (fun (q5 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))) => have q7 := (@Iff.mpr
                                (0 < (C ^ 2)⁻¹ :) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))) q6 q5 :); (q1 q7 :) :); have q11 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q9 q10)
                                (Classical.byContradiction q8) :); have q12 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
                                (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q2
                                (Iff.mp q4 q11) :); have q13 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit C true q12 :); have q16 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn
                                (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C true q15 q13 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q16 :)
                              exact Classical.byContradiction q18))
    (by rw [hc, map_inv₀]; (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q3 := World.loss w 2
                            let q4 := DFunLike.coe (World.v w) (X.coord x (AV.den X))
                            have q5 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 2
                            let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q3 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                            let q7 := Real.log q6
                            let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q4
                            let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 (Real.log q8)
                            have q10 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                              ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                   (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7)
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q7) fun h => Real.log q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q4) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                              (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 0 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) 29 rfl rfl
                            have q11 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                              ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                   (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7)
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q7) fun h => Real.log q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q4) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                              (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 1 (Real.log C) 29 rfl rfl
                            have q12 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ q5
                            have q13 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 29 rfl rfl) _ _ q10 _ _
                              (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 29 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _))
                            have q14 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q12 _ q13
                            have q15 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                              ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                   (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7)
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q7) fun h => Real.log q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q4) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                              (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 4 (Real.log q3) 29 rfl rfl
                            have q16 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                              ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                   (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7)
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q7) fun h => Real.log q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q4) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                              (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 2 (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))) 29 rfl rfl
                            have q17 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                              ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                   (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7)
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q7) fun h => Real.log q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q4) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                              (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 5 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                              (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) 29 rfl rfl
                            have q18 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))
                            have q19 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q18
                            have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                              ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                   (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7)
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q7) fun h => Real.log q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q4) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                              (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 6 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7) 29 rfl rfl
                            have q21 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                              ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                   (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7)
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q7) fun h => Real.log q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q4) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                              (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 7 q7 29 rfl rfl
                            have q22 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7
                            have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q17 q22
                            have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q23
                            have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q19 _ q24
                            have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q14 _ q25
                            have q27 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q4
                            have q28 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                              ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                   (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7)
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q7) fun h => Real.log q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q4) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                              (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 8 (Real.log q8) 29 rfl rfl
                            have q29 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                              ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                   (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7)
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q7) fun h => Real.log q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q4) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                              (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 9 (Real.log q4) 29 rfl rfl
                            have q30 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                              ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                   (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7)
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q7) fun h => Real.log q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q4) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                              (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 3
                              (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 29 rfl rfl
                            have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q30 q27
                            have q32 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                              ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                   (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7)
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q7) fun h => Real.log q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q4) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                              (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 10 q9 29 rfl rfl
                            have q33 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q7 (Real.log q8)
                            have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q32 _ _ q28 _ _ q21 q33
                            have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q34
                            have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q31 _ q35
                            have q37 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                              ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                   (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7)
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q7) fun h => Real.log q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q4) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                              (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 11 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                              (Real.log q4) (Real.log C)) 29 rfl rfl
                            have q38 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)
                            have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q37 _ _ q11 _ _ q29 q38
                            have q40 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)
                            have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 _ 29 rfl rfl) _ _ q11 _ _ q15 q40
                            have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q39 _ q41
                            have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ q42
                            have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q26 _ q43
                            have q45 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q9 _ q44
                            have q48 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8
                            have q52 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 q8 rfl true false
                            have q53 := Iff.mpr q52 (@And.left _ _ (@OAI.NumberTheory.RankCircuits.Mist.Abs.basic _ _ _ _))
                            have q60 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q4
                            have q61 := @AbsoluteValue.pos _ ℝ _ Real.semiring Real.partialOrder (World.v w) _ (@And.left _ _ (@reg X p x s w C h))
                            have q62 := @Iff.mp (0 < q4) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q4) q60 q61
                            have q63 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q4 C
                            have q64 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 C)) q63
                              (den h)
                            have q65 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q4 C false q64 q62
                            have q66 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q9 true _ _ q37 q65
                            have q68 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                            have q69 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q68 true false
                            have q70 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2) 1 rfl
                            have q74 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q3 C
                            have q75 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 C)) q74
                              (two h)
                            have q77 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                              ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
                                   (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                   (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))))
                                   (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7)
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q7) fun h => Real.log q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                              (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q4) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                              (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)) fun h =>
                              OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 12 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                              (Real.log q3) (Real.log C)) 29 rfl rfl
                            have q82 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 q8 rfl true true
                            have q84 := fun (q81 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q8) => @Iff.mp (0 < q4)
                              (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q4) q60 q61 (Iff.mp q82 q81)
                            have q87 := fun (q1 : (¬q3 * (C ^ 2)⁻¹ ≤ q4⁻¹ :)) => have q50 := (fun (q47 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8)) => have q49 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8)) q48 q47 :); (q1 q49 :) :); have q55 := (fun
                              (q46 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) =>
                              have q51 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q6 true q46 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q8 false q50 q53 q51 :) :);
                              have q56 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q55 :); have q57 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                              (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7) false q56 :);
                              have q58 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q20 q57 :); have q59 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q45 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                              (Nat.pow 29 6)) q58 :); have q73 := (fun (q67 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) =>
                              have q71 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q6 (@Eq.refl ℝ q6) _ _ q67 (Iff.mpr q69 q70) :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q8 false q50 q53 q71 :) :);
                              have q76 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 C false q75 q73 :); have q78 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q9 true _ _ q77 q76 :);
                              have q79 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 11))) q66
                              (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 12))) q78 :); have q80 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q59 _ q79 :);
                              have q85 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q6 q8 false q50 q84 :);
                              (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
                                 ({ base := 29, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
                                      (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
                                      (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
                                      (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))
                                      (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                      (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => Real.log q3) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                      (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))))))
                                      (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h =>
                                 OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
                                 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)))) q7)
                                 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q7) fun h => Real.log q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q4) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log C)) fun h =>
                                 OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) true q9 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 10))
                                 (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 _ 29 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 1)) 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                 (Nat.pow 29 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 3)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                 (Nat.pow 29 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 5)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                 (Nat.pow 29 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 5))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 8))
                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 3))))
                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                 (Nat.pow 29 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 7))))))
                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                 (Nat.pow 29 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 9))))
                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 12))
                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 4)))))))
                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 29 12))))) q80 0
                                 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 29 rfl rfl) q85 :)
                            exact Classical.byContradiction q87))
  rw [← (p.arc x).aff_mul_coord hn j, hid]
  refine (((h.gauss_aff j).restrict (fun _ => h.disc_le_solve)).mul hi).mono ?_
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 2
   let q3 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2
   let q4 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q3 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))
   let q5 := Real.log q4
   let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (discRadius C)
   let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)
   have q8 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 133, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) q5)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q5) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
     (discRadius C)) fun h => q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))))) }) 0 (Real.log q3) 133 rfl rfl
   have q9 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 133, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) q5)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q5) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
     (discRadius C)) fun h => q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))))) }) 1 (Real.log C) 133 rfl rfl
   have q10 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q8 _ _ q9 _ _ q2
   have q11 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q10
   have q12 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q11 2
   have q13 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q12 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 133 rfl rfl) _ _ q8 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 133 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q3))
   have q14 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q8 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 4 _ 133 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 5 _ 133 rfl rfl) rfl
   have q15 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 133, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) q5)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q5) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
     (discRadius C)) fun h => q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))))) }) 6 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) q5) 133 rfl rfl
   have q16 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 133, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) q5)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q5) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
     (discRadius C)) fun h => q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))))) }) 7 q5 133 rfl rfl
   have q17 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 133, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) q5)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q5) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
     (discRadius C)) fun h => q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))))) }) 5 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) 133 rfl rfl
   have q18 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) q5
   have q19 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q18
   have q20 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q19
   have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q14 _ q20
   have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 4 _ 133 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 133 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 133 rfl rfl)
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _))) _ q21
   have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q13 _ q22
   have q24 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)
   have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 q7 133 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 8 _ 133 rfl rfl) _ _ q16 q24
   have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q25
   have q27 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)
   have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 11 _ 133 rfl rfl) _ _ q9 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 _ 133 rfl rfl) q27
   have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q28 16
   have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q26 _ q29
   have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 8 _ 133 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 9 _ 133 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 133 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _)) _ q30
   have q32 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (discRadius_eq C)
   have q33 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 133, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) q5)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q5) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
     (discRadius C)) fun h => q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))))) }) 9 (Real.log (discRadius C)) 133 rfl rfl
   have q34 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 133, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) q5)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q5) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
     (discRadius C)) fun h => q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))))) }) 14 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) 133 rfl rfl
   have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q33 _ _ q34 q32
   have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q35
   have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 14 _ 133 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 13 _ 133 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 133 rfl rfl)
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _))) _ q36
   have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 13 _ 133 rfl rfl) _ _ q9 1 20
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 20)) _ q37
   have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q31 _ q38
   have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q23 _ q39
   have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q7 _ q40
   have q44 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q4 q6
   have q47 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit (discRadius C) q6 rfl true false
   have q48 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (discRadius_eq C)
   have q49 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
   have q50 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q49 true false
   have q51 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20) 10 rfl
   have q52 := @Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false (discRadius C)) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false
     (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) q48 (Iff.mpr q50 q51)
   have q60 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
   have q61 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
   have q62 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q61 (one h)
   have q63 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C false q62 q60
   have q64 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 133, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) q5)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q5) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
     (discRadius C)) fun h => q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))))) }) 11 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) 133 rfl rfl
   have q65 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q64 q63
   have q66 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 11))) q65 16
   have q67 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) false Real.log_one
   have q68 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 133, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) q5)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q5) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
     (discRadius C)) fun h => q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))))) }) 12 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) 133 rfl rfl
   have q69 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q68 q67
   have q70 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 12)) q69 16
   have q71 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q70 _ q66
   have q74 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q3 1 rfl
   have q75 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20) 19 rfl
   have q76 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q49 false false
   have q77 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (discRadius_eq C)
   have q88 := fun (q1 : (¬C ^ 2 * (C ^ 2)⁻¹⁻¹ ≤ (discRadius C)⁻¹ :)) => have q46 := (fun (q43 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q6)) => have q45 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q6)) q44 q43 :); (q1 q45 :) :); have q55 := (fun
     (q42 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) => have q53 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q4 true q42 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q4 q6 false q46 (Iff.mpr q47 q52) q53 :) :); have q56 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q55 :);
     have q57 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) q5) false q56 :); have q58 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q15 q57 :);
     have q59 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q41 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 6)) q58 :); have q72 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q59 _ q71 :);
     have q85 := (fun (q73 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) => have q78 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
     (discRadius C)) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) q77 (@Iff.mp _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ q6 rfl _ _) q73) :);
     have q79 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q50 q51) q78 :); have q80 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q75 (Iff.mp q76 q79) :); have q81 := (@Iff.mpr
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q74 q80 :);
     have q82 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q3 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) q4 (@Eq.refl ℝ q4) q81 :); have q83 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q4 true q82 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q4 q6 false q46 (Iff.mpr q47 q52) q83 :) :); have q86 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q4 q6 false q46 q85 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
        ({ base := 133, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h =>
             Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun h => Real.log
             (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))
             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
             (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) fun h =>
             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
             (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)))) q5)))
             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => q5) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
        (discRadius C)) fun h => q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log C)) fun h => Real.log
        (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log
        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))))) }) true q7 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 10))
        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 _ 133 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 1)) 2)))) 2) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 133 3))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 133 3))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 0))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 5)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 7)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 5)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 9)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 3)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 8)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 7))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 12)))) 16))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 13)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 133 1)) 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 14)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 133 3))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 14))))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 12)) 16) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 133 11))) 16))) q72 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 133 rfl rfl) q86 :)
   exact Classical.byContradiction q88)

end SAV.AV.Params.Budget
