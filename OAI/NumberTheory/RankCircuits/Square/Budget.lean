-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HMeasure
set_option synthInstance.maxSize 4096

variable {G g : Scale} {I : NSA.Obj}

theorem budget_reval (μ : HMeasure I) [SlimSupport μ]
    [G.ModMass μ] [g.ModMass μ] {f : I → G.R}
    (b : ∀ i ∈ supp μ, g.Mod (f i))
    (hf : Legal f) :
    g.Mod (reval μ f) := by
  obtain ⟨a,ha⟩ := hf.approxRes_on μ
  have h := reval_approx_on μ (by exact fun I_1 => legal_ieval_const a I_1) ha
  have bm := heval_mod μ (G:=g) (f:=ieval a) (by exact fun I_1 => legal_ieval_const a I_1)
    (fun i hi => by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := ieval a i
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Tropic.Step.one q4
                     have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (q2 - Scale.R.val (f i))) (@Iff.refl _) (ha _ hi)
                     let q8 := Tropic.Step.two q4
                     have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 2 (q2 - Scale.R.val
                       (f i)) 7 rfl rfl
                     have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 3 (Scale.R.val
                       (f i)) 7 rfl rfl
                     have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 1 q2 7 rfl rfl
                     have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q4 q2 (Scale.R.val (f i)))
                     have q13 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q12)
                     have q24 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 0 q5 7 rfl rfl
                     have q27 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                     have q29 := fun (q1 : ¬Scale.Mod g q2) => have q19 := (fun (q14 : Tropic.Cmp q4 q8 q2 (Scale.R.val (f i))) => have q15 := (Tropic.Step.cmp_link _ _ _ _ q14 (Tropic.Step.cmp_z q4 (Scale.v g) q2 q5 q1) :);
                       have q16 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) (b _ hi) q15 (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q17 := (Tropic.Mag.plus _ _ _ _ q16 _
                       (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q10 q14 (Tropic.Step.cmp_z q4 (Scale.v g) q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q11 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q17 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q18 :) :); have q22 := (fun (q7 : ¬Tropic.Cmp q4 q8 q2
                       (q2 - Scale.R.val (f i))) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q19) (Tropic.Pack.spot (Nat.pow 7 2))
                       (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q7) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q20) 0 (@Tropic.checked q4 _ _ 7 rfl rfl)
                       (Tropic.Step.cmp_z q4 (Scale.v g) q2 q5 q1) :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z q4 (Scale.v g) q2 q5 q1) :); have q25 := (Tropic.Mag.strong _ _
                       (Scale.v g) _ _ _ q9 _ _ q24 q6 q23 :); have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q9 (Classical.byContradiction q22) (Tropic.Step.cmp_z q4 (Scale.v g) q2 q5 q1)
                       (@Tropic.Mag.twoMark q4 _)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q11 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                     exact Classical.byContradiction q29))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := Scale.R.val (reval μ f)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.two q5
   have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => heval μ (ieval a) - q2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h => heval μ (ieval a)) }) 0 (heval μ
     (ieval a) - q2) 7 rfl rfl
   have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => heval μ (ieval a) - q2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h => heval μ (ieval a)) }) 2 q2 7 rfl rfl
   have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => heval μ (ieval a) - q2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h => heval μ (ieval a)) }) 3 (heval μ
     (ieval a)) 7 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q5 (heval μ (ieval a)) q2)
   have q11 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q10)
   have q23 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => heval μ (ieval a) - q2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h => heval μ (ieval a)) }) 1
     (Tropic.Step.one q5) 7 rfl rfl
   have q24 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) (Tropic.Step.one q5) (heval μ (ieval a) - q2)) (@Iff.refl _) h
   have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => heval μ (ieval a) - q2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h => heval μ (ieval a)) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q27 := fun (q1 : ¬Scale.Mod g q2) => have q15 := (fun (q12 : Tropic.Cmp q5 q6 q2 (heval μ (ieval a))) => have q13 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ q9 _ _ (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) bm
     (@Tropic.Step.cmp_link q5 q6 q2 _ q12 (@Tropic.Step.cmp_z q5 _ q2 _ q1)) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q6 q2 _ q8 _ _ q9 q12 (@Tropic.Step.cmp_z q5 _ q2 _ q1) (@Tropic.Mag.twoMark q5 _)) :);
     have q14 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) _ _ q8 q1 (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _ (@Iff.refl _) h)) _ q13 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q14 :) :);
     have q17 := (Tropic.Step.cmp_z q5 (Scale.v g) q2 (Tropic.Step.one q5) q1 :); have q19 := (fun (q3 : ¬Tropic.Cmp q5 q6 q2 (heval μ (ieval a) - q2)) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q9 q15) (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q7 q3) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 2 q2 7 rfl rfl) _
     (Tropic.Lin.plus _ _ _ _ _ q11 _ q16) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q17 :); have q21 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
     (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) _ _ q8 q1 (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _ (@Iff.refl _) h)) :); have q22 := (Tropic.Mag.plus _ _ _ _ q21 _ (@Tropic.Mag.weak q5 _ _ q6 q2 _ q8 _ _ q7 (Classical.byContradiction q19) q17
     (@Tropic.Mag.twoMark q5 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q23 q24 q20 _ q22 q25 :); (Tropic.Mag.finish _ _ q26 :)
   exact Classical.byContradiction q27)

theorem budget_sumOn (s : HFinset I)
    [G.Light s] [g.Light s] {f : I → G.R}
    (b : ∀ i ∈ s, g.Mod (f i))
    (hf : Legal f) :
    g.Mod (Scale.sumOn s f) :=
  budget_reval (count s) (by simpa) hf

theorem budget_sum
    [G.Small I] [g.Small I] {f : I → G.R}
    (b : ∀ i, g.Mod (f i))
    (hf : Legal f) :
    g.Mod (Scale.sum f) :=
  budget_sumOn _ (fun i _ => b i) hf

end OAI.NumberTheory.RankCircuits.Square
