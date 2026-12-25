-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.Tally.Bounds
public import OAI.NumberTheory.RankCircuits.NSA.RSum

/-!
# Tally instances for hyperreal and residue integrals
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Tally

open Growth NSA NSA.HMeasure

universe u v
variable {I : Obj.{u}} {J : Obj.{v}} {G : Scale} (μ : HMeasure I)

/-- Residue on moderate elements (variant with proof for `Legal`,
reducible for tactic matching). -/
abbrev moderateRes (G : Scale) (x : ℝˢ) (_ : G.Mod x) : G.R := G.res x

theorem legal_moderateRes : Legal (moderateRes G) := Scale.legal_res'

/-- Choose a support expression for `+ae`. -/
class Support (μ : HMeasure I) (s : outParam (HFinset I)) : Prop where
  eq : supp μ = s

instance (priority := low) : Support μ (supp μ) := ⟨rfl⟩

instance (s : HFinset I) : Support (count s) s := ⟨supp_count s⟩

variable [SlimSupport μ]

section Hyper

instance : Summator (heval μ) where
  Valid := Legal
  valid_const x := by exact fun I_1 => plot_fun fun J r x_1 a => legal_auto x J
  valid_add hf hg := by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (hf J) ‹Plot x›)) (Plot.app (hg J) ‹Plot x›))
  valid_mul x {_} hf := by exact fun I_1 => plot_fun fun J r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) J) (Plot.app (hf J) ‹Plot x_1›))
  mass := mass μ
  map_const := heval_const μ
  map_add := heval_add μ
  map_mul x {_} := heval_mul μ x

instance (priority := low) : Display (heval μ) (mass μ) := ⟨rfl⟩

instance (P : HDist I) [SlimSupport (HDist.measure P)] : Display (hexpect P) 1 := ⟨(HDist.mass_eq P).symm⟩

instance (s : HFinset I) [SlimSupport (count s)] : Display (hsumOn s) (HFinset.card s : ℝˢ) :=
  ⟨(mass_count s).symm⟩

instance (priority := high) [HFinite I] [Testable I] : Display (hsum (I:=I)) (hcard I : ℝˢ) :=
  ⟨(by rw [← HFinset.card_univ]; exact (mass_count _).symm)⟩

instance {s} [h : Support μ s] : Attains (heval μ) false (fun p => ∀ i ∈ s, p i) where
  sure k i _ := k i
  bound {p f} hp hf := by
    rcases heval_bounds μ hf with b | ⟨pos,_,_,i,hi,_,b⟩
    · exact .inl b
    · exact .inr ⟨pos,i,hp i (h.eq ▸ hi),b⟩

instance (ν : HMeasure J) [SlimSupport ν] :
    Exchange (heval μ) (heval ν) where
  Side := Legal
  swap {f} h _ := ⟨by change Legal _; exact fun I_1 => plot_fun fun J_1 r x a => plot_heval (legal_auto J J_1) (legal_auto ν J_1) (plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (h J_2) ‹Plot x_1›) (Plot.app (Plot.asLegal ‹Plot x› J_2)
                        (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))), (heval_comm ν μ h).symm⟩

end Hyper

section Residue

instance [G.ModMass μ] : Summator (reval (G:=G) μ) where
  Valid := Legal
  valid_const x := by exact fun I_1 => plot_fun fun J r x_1 a => legal_auto x J
  valid_add hf hg := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (hf J) ‹Plot x›)) (Plot.app (hg J) ‹Plot x›)
  valid_mul x {_} hf := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto x J)) (Plot.app (hf J) ‹Plot x_1›)
  mass := moderateRes G _ (G.mod_mass μ)
  map_const := reval_const μ
  map_add := reval_add μ
  map_mul x {_} := reval_mul μ x

instance (priority := low) [G.ModMass μ] :
    Display (reval μ) (moderateRes G _ (G.mod_mass μ)) := ⟨rfl⟩

instance (P : HDist I) [SlimSupport (HDist.measure P)] : Display (rexpect (G:=G) P) 1 := by
  constructor
  change 1 = G.res (mass (HDist.measure P))
  rw [HDist.mass_eq, Scale.res_one]

instance (s : HFinset I) [SlimSupport (count s)] [G.ModMass (count s)] :
    Display (reval (count s))
      (moderateRes G (HFinset.card s) (by rw [← mass_count]; exact G.mod_mass _)) :=
  ⟨congrArg G.res (mass_count s).symm⟩

instance (priority := high) [HFinite I] [Testable I] [G.ModMass (count (HFinset.univ I))] :
    Display (reval (count (HFinset.univ I))) (moderateRes G (hcard I)
      (by rw [← HFinset.card_univ, ← mass_count]; exact G.mod_mass _)) :=
  ⟨congrArg G.res (by rw [mass_count, HFinset.card_univ])⟩

variable [G.ModMass μ]

set_option maxHeartbeats 4000000 in
/-- Residue integral has bounds witnesses on support. -/
theorem interval {f : I → G.R} (hf : Legal f) :
    (G.res (mass μ) = 0 ∧ reval μ f = 0) ∨
    (0 < G.res (mass μ) ∧ ∃ i ∈ supp μ, reval μ f ≤ G.res (mass μ) * f i) := by
  obtain ⟨g,h⟩ := hf.approxRes_on μ
  have hm := G.mod_mass μ
  have hr : 0 ≤ G.res (mass μ) := by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := Scale.res G (mass μ)
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      let q6 := Scale.R.val q2
                                      let q7 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6
                                      let q8 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => mass μ - q6) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q7)) (Tropic.fork q5 3 (fun h => q6)
                                        (Tropic.fork q5 4 (fun h => mass μ) fun h => Tropic.Step.zero q5)) }
                                      have q9 := Tropic.spot_intro q5 q8 0 (mass μ - q6) 9 rfl rfl
                                      have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q5 q8 3 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q8 4 (mass μ) 9 rfl rfl) (Tropic.Op.subRow q5 (mass μ) q6)
                                      have q11 := Tropic.Lin.ofGood _ _ true q6 false _ _ (Tropic.spot_intro q5 q8 4 (mass μ) 9 rfl rfl) (@mass_nonneg I μ)
                                      let q22 := Tropic.Step.two q5
                                      have q23 := Tropic.spot_intro q5 q8 1 (Tropic.Step.one q5) 9 rfl rfl
                                      have q32 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) (Tropic.Step.one q5) (mass μ - q6)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) hm)
                                      have q35 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 q7 _ (Tropic.spot_intro q5 q8 2 q7 9 rfl rfl) q6 _ (Tropic.spot_intro q5 q8 3 q6 9 rfl rfl) _ _
                                        (@Tropic.spot_intro q5 q8 5 _ 9 rfl rfl) (@Tropic.Op.subRow q5 _ q6)))
                                      have q36 := Tropic.spot_intro q5 q8 5 (Tropic.Step.zero q5) 9 rfl rfl
                                      have q44 := Tropic.checked q5 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                      have q46 := fun (q1 : ¬0 ≤ q2) => have q15 := (fun (q14 : Tropic.Good q5 true false q6) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q2) q14) :); have q17 := (fun (q3 : ¬Tropic.Promo q5 true q6 (mass μ - q6)) =>
                                        have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) (@Tropic.Lin.ofNotPromo q5 q8 q6 _ _ _ q9 q3) :);
                                        have q13 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q10) _ q12 :); (Tropic.Lin.finish q5 q8 true q6 false (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro q5 _ 3 q6 9 rfl rfl)
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q13 0 (@Tropic.checked q5 q8 _ 9 rfl rfl) q15 :) :); have q18 := (Tropic.Step.promo_cmp _ _ _ _
                                        (Classical.byContradiction q17) :); have q21 := (fun (q19 : Tropic.Good q5 false false q6) => have q20 := (@Iff.mpr _ (Tropic.Good q5 true false q6) (@RTrop.le G 0 q2)
                                        (Tropic.Step.of_zero q5 q6 false q19) :); (q1 q20 :) :); have q28 := (fun (q25 : @Eq (Obj.El (fixed ℝ)) (@Scale.R.val G 0) q6) => have q26 := (Tropic.Step.of_zero q5 q6 false (@Iff.mp _ _
                                        (@Tropic.Op.eqZero q5 q6) q25) :); have q27 := (@Iff.mpr _ (Tropic.Good q5 true false q6) (@RTrop.le G 0 q2) q26 :); (q1 q27 :) :); have q29 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2) (Iff.mpr
                                        (@Iff.refl _) q28) :); have q31 := (fun (q24 : ¬Tropic.Cmp q5 (Scale.v G) (Tropic.Step.one q5) q7) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q7) (@Iff.refl _) q29 (@Iff.mpr _ _ (@Iff.refl _) q24) :);
                                        have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q5 q8 2 q7 9 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.rootMark q5 (Scale.v G)) :);
                                        have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) :); have q41 := (fun (q34 : ¬Tropic.Cmp q5 q22 q7 q6) =>
                                        have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q8 3 q6 9 rfl rfl) q34 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))
                                        (Tropic.Lin.ofGood _ _ false q7 true _ _ q36 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q37 :); (Tropic.Lin.finish q5 q8 false q7 true (Tropic.Pack.spot (Nat.pow 9 2))
                                        (Tropic.spot_intro q5 q8 2 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q38) 0
                                        (@Tropic.checked q5 q8 _ 9 rfl rfl) q39 :) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q8 2 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q8 3 q6 9 rfl rfl)
                                        (Classical.byContradiction q41) q39 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q8 _ q22 q6 _
                                        (Tropic.spot_intro q5 q8 3 q6 9 rfl rfl) _ _ q9 q18 q21 (@Tropic.Mag.twoMark q5 _)) _ q42 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q23 q32 (Tropic.Step.cmp_link _ q22 _ _ q18 q21) _
                                        (Tropic.Mag.plus _ _ _ _ q33 _ q43) q44 :); (Tropic.Mag.finish _ _ q45 :)
                                      exact Classical.byContradiction q46)
  have e := reval_approx_on μ (by exact fun I_1 => legal_ieval_const g I_1) h
  rcases heval_bounds μ (f:=g) (by exact fun I_1 => legal_ieval_const g I_1) with b | ⟨_,i,hi',j,hj,lo,hi⟩
  · left; (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1
           let q2 := mass μ
           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
           let q6 := Tropic.Step.one q5
           have q7 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => Tropic.Step.cmp_z _ _ _ _ q3 (And.left b)
           have q8 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q7)
           let q9 := Scale.R.val (Scale.res G q2)
           let q10 := q2 - q9
           have q11 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q10) (@Iff.refl _) q8
           let q13 := Tropic.Step.two q5
           let q14 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q9 (@Scale.R.val G 0)
           let q15 := Scale.R.val (reval μ f)
           let q16 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q15 (@Scale.R.val G 0)
           let q17 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q6) (Tropic.fork q5 2 (fun h => q14) (Tropic.fork q5 3 (fun h => q9) fun h => q2)))
                                              (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => heval μ (ieval g) - q15) fun h => q15) (Tropic.fork q5 7 (fun h => heval μ (ieval g)) (Tropic.fork q5 8 (fun h => q16) fun h =>
             Tropic.Step.zero q5))) }
           have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q17 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 3 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 4 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 q9)
           have q19 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzNeg _ _ _ q18)
           have q20 := Tropic.Lin.ofGood _ _ false q9 true _ _ (Tropic.spot_intro q5 q17 4 q2 11 rfl rfl) (And.left b)
           have q26 := Tropic.spot_intro q5 q17 7 (heval μ (ieval g)) 11 rfl rfl
           have q27 := Tropic.Lin.ofGood _ _ false q15 false _ _ q26 (And.right b)
           have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q16 _ (Tropic.spot_intro q5 q17 8 q16 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 9 _ 11 rfl rfl) q15 _
             (Tropic.spot_intro q5 q17 6 q15 11 rfl rfl) (@Tropic.Op.subRow q5 q15 _))) _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 5 _ 11 rfl rfl) q15 _
             (Tropic.spot_intro q5 q17 6 q15 11 rfl rfl) _ _ q26 (@Tropic.Op.subRow q5 _ q15)))
           have q40 := Tropic.spot_intro q5 q17 9 (Tropic.Step.zero q5) 11 rfl rfl
           have q41 := Tropic.Lin.ofGood _ _ false q16 false _ _ q40 rfl
           have q42 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q39) (Tropic.Pack.spot (Nat.pow 11 9)) q41
           have q43 := Tropic.Lin.ofGood _ _ false q16 true _ _ q26 (And.right b)
           have q51 := fun (q24 : ¬Tropic.Good q5 false false q15) => have q32 := (fun (q25 : ¬Tropic.Cmp q5 q13 q15 (heval μ (ieval g) - q15)) => have q28 := (Tropic.Lin.ofSmall _ _ false _ true _ _
             (@Tropic.spot_intro q5 q17 5 _ 11 rfl rfl) q25 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 7)) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _
             (@Tropic.Lin.ofZero q5 q17 _ q15 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 5 _ 11 rfl rfl) q15 _ (Tropic.spot_intro q5 q17 6 q15 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 7 _ 11 rfl rfl)
             (@Tropic.Op.subRow q5 _ q15))) _ q29 :); (Tropic.Lin.finish q5 q17 false q15 false (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.spot_intro q5 q17 6 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
             (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 11 5))))) q30 0 (@Tropic.checked q5 q17 _ 11 rfl rfl) q24 :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q24 :); have q36 := (fun (q34 : ¬Tropic.Cmp q5 (Scale.v G) q6 q16) => @Iff.mp _
             (¬¬Grow (Scale.v G) 1 q16) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap G _ _) (@Iff.mpr _ _ (@Iff.refl _) q24)) (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _
             (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 8 q16 11 rfl rfl) (Classical.byContradiction q36) (@Tropic.Step.cmp_z q5 _ q6 _ (@Iff.mp _ _ (@Iff.refl _) e)) (Tropic.Mag.rootMark q5 (Scale.v G)) :);
             have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) (@Tropic.Step.cmp_z q5 _ q6 _ (@Iff.mp _ _ (@Iff.refl _) e)) :); have q48 := (fun (q38 : ¬Tropic.Cmp q5 q13 q16 (heval μ (ieval g) - q15)) =>
             have q44 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q5 q17 5 _ 11 rfl rfl) q38 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q43 (Tropic.Pack.spot
             (Nat.pow 11 5)) q44 :); (Tropic.Lin.finish q5 q17 false q16 true (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.spot_intro q5 q17 8 q16 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
             (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 11 7))) (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q45) 0 (@Tropic.checked q5 q17 _ 11 rfl rfl) q46 :) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
             (Tropic.spot_intro q5 q17 8 q16 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 5 _ 11 rfl rfl) (Classical.byContradiction q48) q46 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _
             (@Tropic.spot_intro q5 q17 5 _ 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) q33 _ (Tropic.Mag.plus _ _ _ _ q37 _ q49) (@Tropic.checked q5 q17 _ 11 rfl rfl) :);
             (Tropic.Mag.finish _ _ q50 :)
           have q52 := @Iff.mpr _ (Tropic.Good q5 false false q15) (@RTrop.eq G (reval μ f) 0) (Classical.byContradiction q51)
           have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q14 _ (Tropic.spot_intro q5 q17 2 q14 11 rfl rfl) _ _ q40 q9 _ (Tropic.spot_intro q5 q17 3 q9 11 rfl rfl) (@Tropic.Op.subRow q5 q9 _))) _
             (Tropic.Lin.rzNeg _ _ _ q18)
           have q64 := Tropic.Lin.ofGood _ _ false q14 false _ _ q40 rfl
           have q65 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q14 _ q63) (Tropic.Pack.spot (Nat.pow 11 9)) q64
           have q66 := Tropic.Lin.ofGood _ _ false q14 true _ _ (Tropic.spot_intro q5 q17 4 q2 11 rfl rfl) (And.left b)
           have q74 := fun (q1 : ¬(Scale.res G q2 = 0 ∧ reval μ f = 0)) => have q54 := (fun (q23 : Tropic.Good q5 false false q9) => have q53 := (@Iff.mpr _ (Tropic.Good q5 false false q9) (@RTrop.eq G (Scale.res G q2) 0) q23 :); (q1
             (And.intro q53 q52) :) :); have q56 := (fun (q12 : ¬Tropic.Cmp q5 q13 q9 q10) => have q21 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q17 0 q10 11 rfl rfl) q12 :); have q22 := (Tropic.Lin.plus _ _ _ _
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q20 (Tropic.Pack.spot (Nat.pow 11 0)) q21 :); (Tropic.Lin.finish q5 q17 false q9 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q5 _ 3 q9 11 rfl rfl)
             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 0 (@Tropic.checked q5 q17 _ 11 rfl rfl) q54 :) :); have q57 := (Tropic.Step.cmp_link _ _ _ _
             (Classical.byContradiction q56) q54 :); have q60 := (fun (q58 : ¬Tropic.Cmp q5 (Scale.v G) q6 q14) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q14) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap G _ _) (@Iff.mpr _ _
             (@Iff.refl _) q54)) (@Iff.mpr _ _ (@Iff.refl _) q58) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 2 q14 11 rfl rfl) (Classical.byContradiction q60)
             (@Tropic.Step.cmp_z q5 _ q6 _ (@Iff.mp _ _ (@Iff.refl _) e)) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q69 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) (@Tropic.Step.cmp_z q5 _ q6 _ (@Iff.mp _ _
             (@Iff.refl _) e)) :); have q71 := (fun (q62 : ¬Tropic.Cmp q5 q13 q14 q10) => have q67 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q17 0 q10 11 rfl rfl) q62 :); have q68 := (Tropic.Lin.plus _ _ _ _
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q66 (Tropic.Pack.spot (Nat.pow 11 0)) q67 :); (Tropic.Lin.finish q5 q17 false q14 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q17 2 q14 11 rfl rfl)
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.spot
             (Nat.pow 11 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q68) 0 (@Tropic.checked q5 q17 _ 11 rfl rfl) q69 :) :);
             have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 2 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 0 q10 11 rfl rfl) (Classical.byContradiction q71) q69 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
             have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q11 q57 _ (Tropic.Mag.plus _ _ _ _ q61 _ q72) (@Tropic.checked q5 q17 _ 11 rfl rfl) :);
             (Tropic.Mag.finish _ _ q73 :)
           exact Classical.byContradiction q74)
  rcases hr.eq_or_lt with z | pos
  · left; (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1 _
           let q2 := mass μ
           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
           let q5 := Tropic.Step.one q4
           let q6 := ieval g j
           have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (q6 - Scale.R.val (f j))) (@Iff.refl _) (h _ hj)
           let q9 := Tropic.Step.two q4
           let q10 := Scale.R.val (reval μ f)
           let q11 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q10 (@Scale.R.val G 0)
           let q12 := q2 * q6
           let q13 := Scale.R.val (Scale.res G q2)
           let q14 := ieval g i
           let q15 := q2 * q14
           let q16 := Tropic.Op.sub q4 q15 (heval μ (ieval g))
           let q17 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6 - Scale.R.val (f j)) fun h => q5) (Tropic.fork q4 2 (fun h => q11) fun h => q2))
                                              (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q6) fun h => q12) (Tropic.fork q4 6 (fun h => q2 - q13) (Tropic.fork q4 7 (fun h => q10) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10
             (Tropic.fork q4 9 (fun h => Scale.R.val (f j)) fun h => heval μ (ieval g)) (Tropic.fork q4 11 (fun h => q15) (Tropic.fork q4 12 (fun h => Tropic.Op.sub q4 (heval μ (ieval g)) q12) fun h => heval μ (ieval g) - q10)))
             (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => Tropic.Step.zero q4) fun h => q13) (Tropic.fork q4 16 (fun h => q14) (Tropic.fork q4 17 (fun h => Scale.R.val (f i)) fun h => q14 - Scale.R.val (f i))))) }
           have q18 := Tropic.spot_intro q4 q17 0 (q6 - Scale.R.val (f j)) 21 rfl rfl
           have q19 := Tropic.spot_intro q4 q17 9 (Scale.R.val (f j)) 21 rfl rfl
           have q20 := Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ (Tropic.spot_intro q4 q17 4 q6 21 rfl rfl) (Tropic.Op.subRow q4 q6 (Scale.R.val (f j)))
           have q21 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q20)
           have q24 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 6 _ 21 rfl rfl) q13 _ (@Tropic.spot_intro q4 q17 15 q13 21 rfl rfl) q2 _
             (Tropic.spot_intro q4 q17 3 q2 21 rfl rfl) (@Tropic.Op.subRow q4 q2 q13)))
           have q25 := @Iff.mp (@Eq (Obj.El (fixed ℝ)) (@Scale.R.val G 0) q13) (Tropic.Good q4 false false q13) (Tropic.Op.eqZero q4 q13) (Iff.mp (@RTrop.eq G 0 (Scale.res G q2)) z)
           have q26 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q17 15 q13 21 rfl rfl) q25
           have q31 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzPlus q4 q17 _ (@Tropic.Lin.radd q4 q17 q16 _ (Tropic.spot_intro q4 q17 8 q16 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 10 _ 21 rfl rfl) q15 _
             (@Tropic.spot_intro q4 q17 11 q15 21 rfl rfl) (@Tropic.Op.subRow q4 q15 _)) _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 12 _ 21 rfl rfl) q12 _ (@Tropic.spot_intro q4 q17 5 q12 21 rfl rfl) _ _
             (@Tropic.spot_intro q4 q17 10 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ q12)))
           have q34 := Tropic.spot_intro q4 q17 18 (q14 - Scale.R.val (f i)) 21 rfl rfl
           have q35 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (q14 - Scale.R.val (f i))) (@Iff.refl _) (h _ hi')
           have q37 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ q34 _ _ (@Tropic.spot_intro q4 q17 17 _ 21 rfl rfl) q14 _ (Tropic.spot_intro q4 q17 16 q14 21 rfl rfl)
             (@Tropic.Op.subRow q4 q14 _)))
           have q38 := Tropic.spot_intro q4 q17 17 (Scale.R.val (f i)) 21 rfl rfl
           have q45 := @Iff.mpr _ (Tropic.Good q4 false false q13) (@RTrop.eq G (Scale.res G q2) 0) q25
           have q53 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q17 1 q5 21 rfl rfl)
           have q54 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q53)
           have q66 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 q11 _ (Tropic.spot_intro q4 q17 2 q11 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 14 _ 21 rfl rfl) q10 _
             (Tropic.spot_intro q4 q17 7 q10 21 rfl rfl) (@Tropic.Op.subRow q4 q10 _)))
           have q67 := Tropic.spot_intro q4 q17 14 (Tropic.Step.zero q4) 21 rfl rfl
           have q68 := Tropic.Lin.ofGood _ _ false q11 false _ _ q67 rfl
           have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 13 _ 21 rfl rfl) q10 _ (Tropic.spot_intro q4 q17 7 q10 21 rfl rfl) _ _
             (@Tropic.spot_intro q4 q17 10 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ q10))) _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 q16 _ (Tropic.spot_intro q4 q17 8 q16 21 rfl rfl) _ _
             (@Tropic.spot_intro q4 q17 10 _ 21 rfl rfl) q15 _ (Tropic.spot_intro q4 q17 11 q15 21 rfl rfl) (@Tropic.Op.subRow q4 q15 _)))
           have q109 := Tropic.spot_intro q4 q17 12 (Tropic.Op.sub q4 (heval μ (ieval g)) q12) 21 rfl rfl
           have q110 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (heval μ (ieval g)) q12)) (Tropic.Op.leSub q4 (heval μ (ieval g)) q12) hi
           have q143 := fun (q1 : ¬(Scale.res G q2 = 0 ∧ reval μ f = 0)) => have q47 := (fun (q44 : Tropic.Good q4 false false q10) => have q46 := (@Iff.mpr _ (Tropic.Good q4 false false q10) (@RTrop.eq G (reval μ f) 0) q44 :); (q1
             (And.intro q45 q46) :) :); have q57 := (fun (q55 : ¬Tropic.Cmp q4 (Scale.v G) q5 q11) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q11) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap G _ _) (@Iff.mpr _ _ (@Iff.refl _) q47))
             (@Iff.mpr _ _ (@Iff.refl _) q55) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 1 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q17 2 q11 21 rfl rfl) (Classical.byContradiction q57)
             (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q73 := (fun
             (q65 : ¬Tropic.Cmp q4 q9 q11 q10) => have q69 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q17 7 q10 21 rfl rfl) q65 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 14)) q68
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q69 :); (Tropic.Lin.finish q4 q17 false q11 true (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q4 q17 2 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14))
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q70) 0 (@Tropic.checked q4 q17 _ 21 rfl rfl) q71 :) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _
             (Tropic.spot_intro q4 q17 2 q11 21 rfl rfl) _ _ (Tropic.spot_intro q4 q17 7 q10 21 rfl rfl) (Classical.byContradiction q73) q71 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q88 := (fun (q33 : Tropic.Cmp q4 q9 q10 q15) =>
             have q49 := (fun (q43 : Tropic.Good q4 false false q2) => Tropic.Step.cmp_link _ _ _ _ q33 q47 (Tropic.Step.prod_left q4 q2 q14 q15 rfl q43) :); have q51 := (fun (q40 : ¬Tropic.Cmp q4 q9 q2 (q2 - q13)) =>
             have q41 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q4 q17 6 _ 21 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 15)) q26 (Tropic.Pack.spot (Nat.pow 21 6)) q41 :);
             (Tropic.Lin.finish q4 q17 false q2 false (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q4 q17 3 q2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6))
             (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q42) 0
             (@Tropic.checked q4 q17 _ 21 rfl rfl) q49 :) :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q49 :); have q61 := (fun (q59 : Tropic.Good q4 false false q14) => Tropic.Step.cmp_link _ _ _ _ q33 q47
             (Tropic.Step.prod_right q4 q2 q14 q15 rfl q59) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 7 q10 21 rfl rfl) _ _ (Tropic.spot_intro q4 q17 11 q15 21 rfl rfl) q33 q47 (Tropic.Mag.twoMark q4
             (Scale.v G)) :); have q78 := (fun (q39 : Tropic.Cmp q4 q9 q14 (Scale.R.val (f i))) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q4 q17 1 q5 21 rfl rfl) (@Scale.R.mod G (f i))
             (Tropic.Step.cmp_link _ _ _ _ q39 q61) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q63 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q17 _ _ (@Tropic.Mag.ofMul q4 q17 q2 _ (Tropic.spot_intro q4 q17 3 q2 21 rfl rfl) q14 _
             (Tropic.spot_intro q4 q17 16 q14 21 rfl rfl) q15 _ (Tropic.spot_intro q4 q17 11 q15 21 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q9 q10 q15 q33 q47))) _ q62 :); have q64 := (Tropic.Mag.plus _ _ _ _
             (Tropic.Mag.plus _ _ _ _ q54 _ q58) _ q63 :); have q76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q75) _ (@Tropic.Mag.plus q4 q17 _ _ (@Tropic.Mag.weak q4 q17 _ q9 q2 _
             (Tropic.spot_intro q4 q17 3 q2 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 6 _ 21 rfl rfl) (Classical.byContradiction q51) q49 (Tropic.Mag.twoMark q4 (Scale.v G))) _ (@Tropic.Mag.weak q4 q17 _ q9 q14 _
             (Tropic.spot_intro q4 q17 16 q14 21 rfl rfl) _ _ q38 q39 q61 (Tropic.Mag.twoMark q4 (Scale.v G)))) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q17 6 _ 21 rfl rfl) _ _
             (Tropic.spot_intro q4 q17 1 q5 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) hm)) q52 _ (Tropic.Mag.plus _ _ _ _ q64 _ q76) (@Tropic.checked q4 q17 _ 21 rfl rfl) :);
             (Tropic.Mag.finish _ _ q77 :) :); have q81 := (fun (q36 : ¬Tropic.Cmp q4 q9 q14 (q14 - Scale.R.val (f i))) => have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 17))
             (Tropic.Lin.ofSmall _ _ false _ false _ _ q38 q78) (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q34 q36) :); (Tropic.Lin.finish q4 q17 false q14 false (Tropic.Pack.spot (Nat.pow 21 16))
             (Tropic.spot_intro q4 q17 16 q14 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 21 16))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 17)) (Tropic.Pack.spot (Nat.pow 21 18)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q79) 0 (@Tropic.checked q4 q17 _ 21 rfl rfl) q61 :) :);
             have q82 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q61 :); have q83 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (@Tropic.spot_intro q4 q17 6 _ 21 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q5 21 rfl rfl)
             (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) hm)) q52 :); have q84 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q17 _ _ (@Tropic.Mag.ofMul q4 q17 q2 _
             (Tropic.spot_intro q4 q17 3 q2 21 rfl rfl) q14 _ (Tropic.spot_intro q4 q17 16 q14 21 rfl rfl) q15 _ (Tropic.spot_intro q4 q17 11 q15 21 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q9 q10 q15 q33 q47))) _ q83 :);
             have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q58) _ q84 :); have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q75) _ (@Tropic.Mag.plus q4 q17 _ _ (@Tropic.Mag.weak q4 q17 _ q9 q2 _
             (Tropic.spot_intro q4 q17 3 q2 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 6 _ 21 rfl rfl) (Classical.byContradiction q51) q49 (Tropic.Mag.twoMark q4 (Scale.v G))) _ (@Tropic.Mag.weak q4 q17 _ q9 q14 _
             (Tropic.spot_intro q4 q17 16 q14 21 rfl rfl) _ _ q34 (Classical.byContradiction q81) q61 (Tropic.Mag.twoMark q4 (Scale.v G)))) :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _
             (Tropic.spot_intro q4 q17 1 q5 21 rfl rfl) q35 q82 _ (Tropic.Mag.plus _ _ _ _ q85 _ q86) (@Tropic.checked q4 q17 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q87 :) :); have q94 := (fun (q91 : Tropic.Cmp q4 q9 q10 (heval μ
             (ieval g) - q10)) => have q92 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.plus q4 q17 _ _ (@Tropic.Mag.weak q4 q17 _ q9 q10 _ (Tropic.spot_intro q4 q17 7 q10 21 rfl rfl) _ _
             (@Tropic.spot_intro q4 q17 13 _ 21 rfl rfl) q91 q47 (Tropic.Mag.twoMark q4 (Scale.v G))) _ q74) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q17 13 _ 21 rfl rfl) _ _
             (Tropic.spot_intro q4 q17 1 q5 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) (@Tropic.Step.cmp_link q4 q9 q10 _ q91 q47) _ q92 (@Tropic.checked q4 q17 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :) :);
             have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q4 q17 13 _ 21 rfl rfl) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q90) (Tropic.Pack.spot (Nat.pow 21 13)) q95 :);
             have q97 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q17 11 q15 21 rfl rfl) q88 :); have q101 := (fun (q89 : ¬Tropic.Cmp q4 q9 q10 q16) => have q98 := (Tropic.Lin.ofSmall _ _ false _ false _ _
             (Tropic.spot_intro q4 q17 8 q16 21 rfl rfl) q89 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) q97 (Tropic.Pack.spot (Nat.pow 21 8)) q98 :);
             (Tropic.Lin.finish q4 q17 false q10 true (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.spot_intro q4 q17 7 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
             (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
             (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))))) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.spot
             (Nat.pow 21 8)))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q99) 0 (@Tropic.checked q4 q17 _ 21 rfl rfl) q47 :) :); have q102 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q47 :); have q105 := (fun
             (q32 : Tropic.Promo q4 false q16 q15) => have q103 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q32) q102 :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 11 q15 21 rfl rfl) _ _
             (Tropic.spot_intro q4 q17 7 q10 21 rfl rfl) q88 q103 _ (@Tropic.Mag.plus q4 q17 q9 _ (@Tropic.Mag.weak q4 q17 q9 q9 q10 _ (Tropic.spot_intro q4 q17 7 q10 21 rfl rfl) q16 _ (Tropic.spot_intro q4 q17 8 q16 21 rfl rfl)
             (Classical.byContradiction q101) q47 (@Tropic.Mag.rootMark q4 q9)) _ (@Tropic.Mag.weak q4 q17 q9 q9 q16 _ (Tropic.spot_intro q4 q17 8 q16 21 rfl rfl) q15 _ (Tropic.spot_intro q4 q17 11 q15 21 rfl rfl)
             (Tropic.Step.promo_cmp _ _ _ _ q32) q102 (@Tropic.Mag.rootMark q4 q9))) (@Tropic.checked q4 q17 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :) :); have q106 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
             (Tropic.spot_intro q4 q17 11 q15 21 rfl rfl) q105 :); have q107 := (Tropic.Lin.plus _ _ _ _ _ q31 (Tropic.Pack.spot (Nat.pow 21 11)) q106 :); have q115 := (fun (q112 : Tropic.Good q4 true false q16) =>
             have q113 := (Tropic.Step.sign_zero _ _ q112 (@Iff.mp _ _ (@Tropic.Op.leSub q4 q15 _) lo) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q47 q113 :) :); have q117 := (fun
             (q30 : ¬Tropic.Promo q4 true q16 q12) => have q108 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 5 q12 21 rfl rfl) q30 :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 21 5))) q108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q109 q110) :); (Tropic.Lin.finish q4 q17 true q16 false (Tropic.Pack.spot (Nat.pow 21 8))
             (Tropic.spot_intro q4 q17 8 q16 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.spot
             (Nat.pow 21 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q111) 0
             (@Tropic.checked q4 q17 _ 21 rfl rfl) q115 :) :); have q118 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q117) :); have q120 := (fun (q29 : Tropic.Good q4 false false q2) =>
             Tropic.Step.cmp_link _ q9 _ _ q118 q102 (Tropic.Step.prod_left q4 q2 q6 q12 rfl q29) :); have q122 := (fun (q23 : ¬Tropic.Cmp q4 q9 q2 (q2 - q13)) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _
             (@Tropic.spot_intro q4 q17 6 _ 21 rfl rfl) q23 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 15)) q26 (Tropic.Pack.spot (Nat.pow 21 6)) q27 :); (Tropic.Lin.finish q4 q17 false q2 false (Tropic.Pack.spot
             (Nat.pow 21 3)) (Tropic.spot_intro q4 q17 3 q2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q28) 0 (@Tropic.checked q4 q17 _ 21 rfl rfl) q120 :) :);
             have q123 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q122) q120 :); have q126 := (fun (q124 : Tropic.Good q4 false false q6) => Tropic.Step.cmp_link _ q9 _ _ q118 q102
             (Tropic.Step.prod_right q4 q2 q6 q12 rfl q124) :); have q132 := (fun (q22 : Tropic.Cmp q4 q9 q6 (Scale.R.val (f j))) => have q127 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q4 q17 1 q5 21 rfl rfl)
             (@Scale.R.mod G (f j)) (Tropic.Step.cmp_link _ _ _ _ q22 q126) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q128 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q17 _ _ (@Tropic.Mag.ofMul q4 q17 q2 _
             (Tropic.spot_intro q4 q17 3 q2 21 rfl rfl) q6 _ (Tropic.spot_intro q4 q17 4 q6 21 rfl rfl) q12 _ (Tropic.spot_intro q4 q17 5 q12 21 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q9 q16 q12 q118 q102))) _ q127 :);
             have q129 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q58) _ q128 :); have q130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q17 _ _ q74 _ (@Tropic.Mag.weak q4 q17 _ q9 q10 _
             (Tropic.spot_intro q4 q17 7 q10 21 rfl rfl) q16 _ (Tropic.spot_intro q4 q17 8 q16 21 rfl rfl) (Classical.byContradiction q101) q47 (Tropic.Mag.twoMark q4 (Scale.v G)))) _ (@Tropic.Mag.plus q4 q17 _ _
             (@Tropic.Mag.weak q4 q17 _ q9 q2 _ (Tropic.spot_intro q4 q17 3 q2 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 6 _ 21 rfl rfl) (Classical.byContradiction q122) q120 (Tropic.Mag.twoMark q4 (Scale.v G))) _
             (@Tropic.Mag.plus q4 q17 _ _ (@Tropic.Mag.weak q4 q17 _ q9 q16 _ (Tropic.spot_intro q4 q17 8 q16 21 rfl rfl) q12 _ (Tropic.spot_intro q4 q17 5 q12 21 rfl rfl) q118 q102 (Tropic.Mag.twoMark q4 (Scale.v G))) _
             (@Tropic.Mag.weak q4 q17 _ q9 q6 _ (Tropic.spot_intro q4 q17 4 q6 21 rfl rfl) _ _ q19 q22 q126 (Tropic.Mag.twoMark q4 (Scale.v G))))) :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _
             (@Tropic.spot_intro q4 q17 6 _ 21 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q5 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) hm)) q123 _ (Tropic.Mag.plus _ _ _ _ q129 _ q130)
             (@Tropic.checked q4 q17 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :) :); have q133 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q19 q132 :); have q136 := (fun (q8 : ¬Tropic.Cmp q4 q9 q6 (q6 - Scale.R.val (f j))) =>
             have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) q133 (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q18 q8) :); (Tropic.Lin.finish q4 q17 false q6 false (Tropic.Pack.spot
             (Nat.pow 21 4)) (@Tropic.spot_intro q4 _ 4 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q134) 0 (@Tropic.checked q4 q17 _ 21 rfl rfl) q126 :) :);
             have q137 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q136) q126 :); have q138 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (@Tropic.spot_intro q4 q17 6 _ 21 rfl rfl) _ _
             (Tropic.spot_intro q4 q17 1 q5 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) hm)) q123 :); have q139 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q17 _ _
             (@Tropic.Mag.ofMul q4 q17 q2 _ (Tropic.spot_intro q4 q17 3 q2 21 rfl rfl) q6 _ (Tropic.spot_intro q4 q17 4 q6 21 rfl rfl) q12 _ (Tropic.spot_intro q4 q17 5 q12 21 rfl rfl) rfl
             (@Tropic.Step.cmp_link q4 q9 q16 q12 q118 q102))) _ q138 :); have q140 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q58) _ q139 :); have q141 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q17 _ _ q74 _
             (@Tropic.Mag.weak q4 q17 _ q9 q10 _ (Tropic.spot_intro q4 q17 7 q10 21 rfl rfl) q16 _ (Tropic.spot_intro q4 q17 8 q16 21 rfl rfl) (Classical.byContradiction q101) q47 (Tropic.Mag.twoMark q4 (Scale.v G)))) _
             (@Tropic.Mag.plus q4 q17 _ _ (@Tropic.Mag.weak q4 q17 _ q9 q2 _ (Tropic.spot_intro q4 q17 3 q2 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 6 _ 21 rfl rfl) (Classical.byContradiction q122) q120 (Tropic.Mag.twoMark q4
             (Scale.v G))) _ (@Tropic.Mag.plus q4 q17 _ _ (@Tropic.Mag.weak q4 q17 _ q9 q16 _ (Tropic.spot_intro q4 q17 8 q16 21 rfl rfl) q12 _ (Tropic.spot_intro q4 q17 5 q12 21 rfl rfl) q118 q102 (Tropic.Mag.twoMark q4 (Scale.v G))) _
             (@Tropic.Mag.weak q4 q17 _ q9 q6 _ (Tropic.spot_intro q4 q17 4 q6 21 rfl rfl) _ _ q18 (Classical.byContradiction q136) q126 (Tropic.Mag.twoMark q4 (Scale.v G))))) :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _
             (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 21 rfl rfl) q7 q137 _ (Tropic.Mag.plus _ _ _ _ q140 _ q141) (@Tropic.checked q4 q17 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q142 :)
           exact Classical.byContradiction q143)
  · right
    have gj : G.Mod (g j) := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := ieval g j
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q5 := Tropic.Step.one q4
                                 have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (q2 - Scale.R.val (f j))) (@Iff.refl _) (h _ hj)
                                 let q8 := Tropic.Step.two q4
                                 have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f j)) fun h => Scale.R.val (f j)) }) 2
                                   (q2 - Scale.R.val (f j)) 7 rfl rfl
                                 have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f j)) fun h => Scale.R.val (f j)) }) 3
                                   (Scale.R.val (f j)) 7 rfl rfl
                                 have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f j)) fun h => Scale.R.val
                                   (f j)) }) 1 q2 7 rfl rfl
                                 have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q4 q2 (Scale.R.val (f j)))
                                 have q13 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                 have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f j)) fun h => Scale.R.val
                                   (f j)) }) 0 q5 7 rfl rfl
                                 have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f j)) fun h => Scale.R.val (f j)) })
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                 have q27 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q14 : Tropic.Cmp q4 q8 q2 (Scale.R.val (f j))) => have q15 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q10 q5 _
                                   (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) (@Scale.R.mod G _) (@Tropic.Step.cmp_link q4 q8 q2 _ q14 (@Tropic.Step.cmp_z q4 _ q2 q5 q1)) (@Tropic.Mag.rootMark q4 _)) _
                                   (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q10 q14 (@Tropic.Step.cmp_z q4 _ q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q11 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q15 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q16 :) :); have q20 := (fun (q7 : ¬Tropic.Cmp q4 q8 q2
                                   (q2 - Scale.R.val (f j))) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q17) (Tropic.Pack.spot (Nat.pow 7 2))
                                   (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q7) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                   (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :);
                                   have q23 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q9 _ _ q22 q6 q21 :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q9 (Classical.byContradiction q20)
                                   (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q11 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q24 q25 :);
                                   (Tropic.Mag.finish _ _ q26 :)
                                 exact Classical.byContradiction q27)
    refine ⟨pos,j,hj,?_⟩
    rw [← Scale.res_eq (h _ hj), ← Scale.res_mul hm gj]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := reval μ f
     let q3 := mass μ * ieval g j
     let q4 := Scale.res G q3
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Scale.R.val q2
     let q9 := Scale.R.val q4
     let q10 := Tropic.Op.sub q7 q8 q9
     let q11 := q3 - q9
     let q12 := Tropic.Step.one q7
     let q13 := heval μ (ieval g) - q8
     let q14 := Tropic.Op.sub q7 (heval μ (ieval g)) q3
     let q15 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q11) fun h => q12) (Tropic.fork q7 2 (fun h => q10) fun h => q9)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q8)
       fun h => q13) (Tropic.fork q7 6 (fun h => heval μ (ieval g)) (Tropic.fork q7 7 (fun h => q14) fun h => q3))) }
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 2 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 3 q9 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 q8 17 rfl rfl) (Tropic.Op.subRow q7 q8 q9)
     have q17 := Tropic.spot_intro q7 q15 6 (heval μ (ieval g)) 17 rfl rfl
     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 5 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 q8 17 rfl rfl) _ _ q17 (Tropic.Op.subRow q7 (heval μ (ieval g)) q8)
     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ (Tropic.Lin.rzNeg _ _ _ q18)
     have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzPlus q7 q15 _ (@Tropic.Lin.radd q7 q15 q14 _ (@Tropic.spot_intro q7 q15 7 q14 17 rfl rfl) q3 _ (@Tropic.spot_intro q7 q15 8 q3 17 rfl rfl) _ _ q17 (@Tropic.Op.subRow q7 _ q3)) _
       (@Tropic.Lin.radd q7 q15 q11 _ (@Tropic.spot_intro q7 q15 0 q11 17 rfl rfl) q9 _ (Tropic.spot_intro q7 q15 3 q9 17 rfl rfl) q3 _ (@Tropic.spot_intro q7 q15 8 q3 17 rfl rfl) (@Tropic.Op.subRow q7 q3 q9)))
     let q25 := Tropic.Step.two q7
     have q35 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q12 q11) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (@Scale.Mod.mul G _ _ hm gj))
     have q38 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q12 q13) (@Iff.refl _) e
     have q39 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
     have q44 := @Iff.mp _ (Tropic.Good q7 true true q14) (Tropic.Op.leSub q7 (heval μ (ieval g)) q3) hi
     have q45 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q15 7 q14 17 rfl rfl) q44
     have q55 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
     have q57 := fun (q1 : ¬q2 ≤ q4) => have q24 := (fun (q22 : Tropic.Good q7 false false q10) => have q23 := (@Iff.mpr _ (Tropic.Good q7 true true q10) (Tropic.Op.leSub q7 q8 q9) (Tropic.Step.of_zero _ _ true q22) :); (q1 (Iff.mpr
       (@RTrop.le G q2 q4) q23) :) :); have q31 := (fun (q28 : q8 = q9) => have q29 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q8 q9) q28) :); have q30 := (@Iff.mpr _ (Tropic.Good q7 true true q10)
       (Tropic.Op.leSub q7 q8 q9) q29 :); (q1 (Iff.mpr (@RTrop.le G q2 q4) q30) :) :); have q32 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q2 q4) (Iff.mpr (@Iff.refl _) q31) :); have q34 := (fun (q27 : ¬Tropic.Cmp q7 (Scale.v G) q12 q10) =>
       @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q8 - q9)) (@Iff.refl _) q32 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q12 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q10 17 rfl rfl)
       (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q41 := (fun (q21 : Tropic.Promo q7 false q10 q13) => have q26 := (Tropic.Step.cmp_link _ q25 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q21) q24 :); have q37 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q7 q15 2 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 5 q13 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q21) q24
       (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 5 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q12 17 rfl rfl) q38 q26 _ (Tropic.Mag.plus _ _ _ _ q36 _ q37) q39 :);
       (Tropic.Mag.finish _ _ q40 :) :); have q42 := (Tropic.Lin.ofNotPromo q7 q15 q10 false q13 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q7 q15 5 q13 17 rfl rfl) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q10 _ q20) (Tropic.Pack.spot (Nat.pow 17 5)) q42 :); have q50 := (fun (q48 : Tropic.Good q7 true true q10) => q1 (@Iff.mpr _ _ (@RTrop.le G q2 q4) (@Iff.mpr _ _ (Tropic.Op.leSub q7 q8 q9) q48)) :);
       have q52 := (fun (q5 : ¬Tropic.Promo q7 true q10 q11) => have q46 := (Tropic.Lin.ofNotPromo q7 q15 q10 true q11 (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q7 q15 0 q11 17 rfl rfl) q5 :);
       have q47 := (Tropic.Lin.plus q7 q15 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q46 :); (Tropic.Lin.finish q7 q15 true q10 true (Tropic.Pack.spot
       (Nat.pow 17 2)) (@Tropic.spot_intro q7 _ 2 q10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
       (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))))) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q47) 0 (@Tropic.checked q7 q15 _ 17 rfl rfl) q50 :) :); have q53 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q52) :); have q54 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q7 q15 2 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 0 q11 17 rfl rfl) q53 q24 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
       have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q11 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q12 17 rfl rfl) q35 (Tropic.Step.cmp_link _ q25 _ _ q53 q24) _ (Tropic.Mag.plus _ _ _ _ q36 _ q54) q55 :);
       (Tropic.Mag.finish _ _ q56 :)
     exact Classical.byContradiction q57)

instance {s} [h : Support μ s] :
    Attains (reval (G:=G) μ) false (fun p => ∀ i ∈ s, p i) where
  sure k i _ := k i
  bound {p f} hp hf := by
    rcases interval μ hf with b | ⟨pos,i,hi,b⟩
    · exact .inl b
    · exact .inr ⟨pos,i,hp i (h.eq ▸ hi),b⟩

instance (ν : HMeasure J) [SlimSupport ν] [G.ModMass ν] :
    Exchange (reval (G:=G) μ) (reval ν) where
  Side := Legal
  swap {f} h _ := ⟨by change Legal _; exact fun I_1 => plot_fun fun J_1 r x a => plot_reval (legal_auto J J_1) (legal_auto ν J_1) (plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (h J_2) ‹Plot x_1›) (Plot.app (Plot.asLegal ‹Plot x› J_2)
                        (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))), (reval_comm ν μ h).symm⟩

end Residue

end OAI.NumberTheory.RankCircuits.Tally
