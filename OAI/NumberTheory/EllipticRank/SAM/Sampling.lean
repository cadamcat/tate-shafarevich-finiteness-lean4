-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.SAM.Spec
public import OAI.NumberTheory.EllipticRank.SAM.March
public import OAI.NumberTheory.EllipticRank.SAM.Start

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open Keys Flag
variable {c : Clock G} {I D A : NSA.Obj.{0}} {X Z : C.Obj}
variable {m k : ℕˢ} [G.Small (HFin m)] [G.Small (HFin k)]

variable {P : ℝˢ} {ε : G.R}

/-- Uniform cue attainable at this row count. -/
def Can (c : Clock G) (I D : NSA.Obj.{0}) (V : C.Obj) (P : ℝˢ) (ε : G.R) (n : ℕˢ) :=
  ∀ [G.Small (HFin n)], ∃ T : Draw c (Choir I D n), Ticketed V P ε T

namespace Can
variable [c.Fast]

theorem step (supply : Supply c V) (vol : V.dim ≼ₐ[c.d] 1)
    (win : Can c I D V P ε m) :
    Can c I D V P ε (c.q*m) := by
  intro _
  have : G.Small (HFin c.q) := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                     let q8 := Tropic.Step.two q4
                                                     have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.q c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.q c)))) }) 1 (Scale.v G) 7 rfl rfl
                                                     have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.q c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.q c)))) }) 2 (Tropic.Step.cost q4 (Scale.v G)) 7 rfl rfl
                                                     have q11 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (hnatCast (Clock.q c)) (Scale.v G))
                                                     have q12 := Tropic.Mag.weak _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q7) q11
                                                     have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q12
                                                     have q14 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q13
                                                     have q15 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.q c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.q c)))) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                                     have q16 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.q c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.q c)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                     have q17 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q9 q7 q6 _ q14 q16
                                                     have q18 := @Iff.mp _ (¬Tropic.Cmp q4 q8 (hnatCast (Clock.q c)) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                                     have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.q c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.q c)))) }) 3 (hnatCast (Clock.q c)) 7 rfl rfl
                                                     have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.q c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.q c)))) }) 4 (Tropic.Step.cost q4 (hnatCast (Clock.q c))) 7 rfl rfl
                                                     have q21 := Tropic.Mag.weak _ _ _ q8 _ _ q19 _ _ q20 (Tropic.Step.cost_lb q4 (hnatCast (Clock.q c))) (Tropic.Step.cmp_z _ _ _ _ q18) q11
                                                     have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q21
                                                     have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q15)) _ q22
                                                     have q26 := fun (q1 : ¬Scale.Mod G (hnatCast (Clock.q c))) => have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q1 q6 _ q23
                                                       (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q24) :)
                                                     exact Classical.byContradiction q26))
  obtain ⟨T,w⟩ := win
  obtain ⟨s,g,bal⟩ := supply T.slim
  obtain ⟨μ⟩ := s.march (icomp T.read g)
  refine ⟨⟨_,s.trip_slim,μ.out⟩, ?_⟩
  intro k _ len X Z embed r p h L
  rw [hnatCast_mul,Scale.res_mul (mod_fin G c.q) (mod_fin G m),mul_assoc]
  exact μ.cue r p L.nonneg L.le_one len vol embed _ ((w k len embed r L).base bal)

omit [c.Fast] in
theorem powers (a : ℕ) :
    (1 : ℝˢ) ≤ (c.q^a:ℕˢ) ∧ ((c.q^a:ℕˢ) : ℝˢ) ≼ₐ[(c.q:ℝˢ)] 1 := by
  rw [hnatCast_pow]
  exact ⟨one_le_pow₀ (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Hy ℝ) := hnatCast (Clock.q c)
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          have q5 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) q2) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.one q4) }) 0 (Tropic.Op.sub q4
                            (Tropic.Step.one q4) q2) 7 rfl rfl
                          have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) q2) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.one q4) }) 1 q2 7 rfl rfl
                          have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) q2) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.one q4) }) 2
                            (Tropic.Step.one q4) 7 rfl rfl
                          have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q4 (Tropic.Step.one q4) q2)
                          have q9 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q8)
                          have q10 := Tropic.Lin.ofSmall _ _ true _ true _ _ q7 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c)))
                          have q18 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) q2 (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                          have q19 := fun (q16 : Tropic.Good q4 true true q2) => have q17 := (Tropic.Step.sign_zero q4 q2 (trop_hnatCast (Clock.q c)) q16 :); (Tropic.Step.cmp_z _ _ _ _ q18 q17 :)
                          have q20 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) q2) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.one q4) }) (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) 1))) 7 rfl rfl
                          have q22 := fun (q1 : ¬1 ≤ q2) => have q13 := (fun (q11 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Tropic.Step.one q4) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2)
                            (@Tropic.Step.sign_cover q4 _ q11)) :); have q14 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q5 (Classical.byContradiction q13) :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 7 2))) q10 (Tropic.Pack.spot (Nat.pow 7 0)) q14 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) q2) (Tropic.fork q4 1 (fun h => q2)
                                                                                            fun h => Tropic.Step.one q4) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) q6 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))
                                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                                            (Tropic.Lin.plus _ _ _ _ _ q9 _ q15) 0 q20 q19 :)
                          exact Classical.byContradiction q22)), pow_mod _ _⟩

theorem run (ok : OK c P) (i : Short c I) (d : Short c D)
    (supply : Supply c V) (vol : V.dim ≼ₐ[c.d] 1)
    (pos : 0 < ε) (low : 1 ≼ₐ[c.d] ε) (a : ℕ) :
    Can c I D V P ε (c.q^a) := by
  induction a with
  | zero =>
    rw [pow_zero]; intro _
    exact first_row ok i d supply pos low
  | succ a ih =>
    rw [pow_succ']
    have : G.Small (HFin (c.q^a)) :=
      Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                            let q2 : (Hy ℝ) := hnatCast (Clock.q c ^ a)
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := Tropic.Step.one q4
                            have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) (Scale.v G) q5) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                            have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => q2) }) 1
                              (Scale.v G) 7 rfl rfl
                            have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => q2) }) 2
                              (Tropic.Step.cost q4 (Scale.v G)) 7 rfl rfl
                            have q10 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (hnatCast (Clock.q c)) (Scale.v G))
                            have q11 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q8 _ _ q9 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q7) q10
                            have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q11
                            have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl))) _ q12
                            have q14 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h =>
                              q2) }) 0 q5 7 rfl rfl
                            have q15 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => q2) })
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                            have q17 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h =>
                              q2) }) 3 q2 7 rfl rfl
                            have q18 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (hnatCast (Clock.q c)) (Scale.v G))
                            have q20 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => q2) })
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 7 3))))) 7 rfl rfl
                            have q23 := fun (q1 : ¬Scale.Mod G q2) => have q6 := (Tropic.Step.cmp_link q4 (hnatCast (Clock.q c)) q2 q5 (@And.right _ _ (@powers G c a)) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :);
                              have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q8 q7 q6 _ q13 q15 :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q14 (And.right (@powers G c a)) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1)
                              (Tropic.Mag.leftMark _ _ _ _ q18) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q17 q1 q6 _ q19 q20 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q21) :)
                            exact Classical.byContradiction q23))
    intro _
    exact ih.step supply vol

end Can

/-- Mean nullity by final interval test. -/
theorem Cue.cash [Testable A] [Nonempty A]
    (r : Rig I D c X Z) {p : ℝˢ} (l : 0 ≤ p) (u : p ≤ 1)
    (len : (k:ℝˢ) ≤ p*m)
    {T : A ⟶ᵢ Choir I D m} {b h : G.R}
    (nn : 0 ≤ b) (sq : G.res m ≤ b^2) (pay : Cue r k T p h) :
    ravg (fun a => (r.run k (T a)).ker.dim) ≤ₐ[c.d] h + b * X.dim := by
  let S := cool p m (finalStop k)
  have e : (Stage X k).dim - b * X.dim ≤
      rexpect S (fun j => (band X j (finalStop k) ⊓ ⊤).dim) := by
    have e : rexpect S (index G) ≤ b := cool_end l u m (mod_fin G m) len nn sq
    apply (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right e X.dim_nonneg)).trans
    (suffices q0 : ∀ (i : NSA.Obj.El (Stop k)), dim (Stage X k) - index G i * dim X ≤ Sub.dim (band X i (finalStop k) ⊓ ⊤) from (by
        rename_i qi1 _ _
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Scale.Small.testable _ _ (@instSmallStopOfHFin _ _ qi1)
        have q2 := @HMeasure.slim_of_testable _ (HDist.measure S) q1
        have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) (dim (Stage X k)) rfl
        have q7 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El (Stop k)) (q6 : Plot q5) => Plot.app (@legal_index _ _ qi1 q4) q6
        have q8 := @legal_fun (NSA.Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => index G i) q7
        have q9 := @instModMassMeasure (Stop k) G S
        have q10 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Stop k)) (rexpect S) (instSummatorRElReval (HDist.measure S)) (fun i => index G i) q8
        have q20 := fun (q11 : Probe) (q12 : NSA.Obj.El q11.obj → NSA.Obj.El (Stop k)) (q13 : Plot q12) => have q14 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X k) q11 :); have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (Stop k)) (finalStop k) q11 :); have q16 := (Plot.app (Plot.app (@legal_band _ kx C X _ qi1 q11) q13) q15 :); have q17 := (Plot.app (Plot.app (@Sub.legal_inf G kx C q11) q14) q16 :); have q18 := (@legal_auto _ _ _
          (@Sub.instAllLegal G kx C (Stage X k)) ⊤ q11 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q11) q14) (Plot.app q17 q18) :)
        have q21 := @legal_fun (NSA.Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim
          (band X i (finalStop k) ⊓ ⊤)) q20
        have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Stop k)) (rexpect S) (instSummatorRElReval (HDist.measure S)) (fun i => Sub.dim (band X i (finalStop k) ⊓ ⊤)) q21
        have q23 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q9 _ (@instSupportSupp (Stop k) (HDist.measure S))
        have q24 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe (rexpect S) false) _ _ _ _ (Sums.sub _ q3 (Sums.mul_right _ (dim X) q10)) q22 True.intro q0)); intro; rw [inf_top_eq,band_last]
  have g : ravg (fun a => ((r.run k (T a)).image ⊤).dim) =
      (Stage X k).dim - ravg (fun a => (r.run k (T a)).ker.dim) := by
    (suffices q0 : ∀ (i : NSA.Obj.El A), Sub.dim (Hom.image (Rig.run r k (ieval T i)) ⊤) = dim (Stage X k) - Sub.dim (Hom.ker (Rig.run r k (ieval T i))) from (by
        rename_i qi1 qi2 qi3 qi4
        set_option backward.isDefEq.respectTransparency false in
        have q11 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El A) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage Z m) q1 :); have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C)
          (Stage X k) q1 :); have q6 := (Plot.app (Plot.app (@Hom.legal_image G kx C q1) q5) q4 :); have q7 := (Plot.app (@legal_ieval_const A (Choir I D m) T q1) q3 :); have q8 := (Plot.app
          (@Rig.legal_run _ kx C c X Z I D r _ qi1 _ qi2 q1) q7 :); have q9 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) ⊤ q1 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q1) q4) (Plot.app (Plot.app q6 q8) q9) :)
        have q12 := @legal_fun (NSA.Obj.El A) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn A) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (Hom.image
          (Rig.run r k (ieval T i)) ⊤)) q11
        have q13 := @instHFiniteOfTestable _ qi3
        let q14 := HDist.measure (HDist.unif A)
        have q15 := @HMeasure.slim_of_testable _ q14 qi3
        have q16 := @instModMassMeasure A G (HDist.unif A)
        have q17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El A) ravg (instSummatorRElReval q14) (fun i => Sub.dim (Hom.image (Rig.run r k (ieval T i)) ⊤)) q12
        have q18 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q15) (dim (Stage X k)) rfl
        have q28 := fun (q19 : Probe) (q20 : NSA.Obj.El q19.obj → NSA.Obj.El A) (q21 : Plot q20) => have q22 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X k) q19 :); have q23 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C)
          (Stage Z m) q19 :); have q24 := (Plot.app (Plot.app (@Hom.legal_ker G kx C q19) q22) q23 :); have q25 := (@Rig.legal_run _ kx C c X Z I D r _ qi1 _ qi2 q19 :); have q26 := (Plot.app (@legal_ieval_const A
          (Choir I D m) T q19) q21 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q19) q22) (Plot.app q24 (Plot.app q25 q26)) :)
        have q29 := @legal_fun (NSA.Obj.El A) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn A) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (Hom.ker
          (Rig.run r k (ieval T i)))) q28
        have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El A) ravg (instSummatorRElReval q14) (fun i => Sub.dim (Hom.ker (Rig.run r k (ieval T i)))) q29
        have q31 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q15 q16 _ (@instSupportSupp A q14)
        have q32 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q17 (Sums.sub _ q18 q30) True.intro q0)); intro a; rw [Hom.image_top,eq_sub_iff_add_eq']
    exact Hom.dim_ker_add_range _
  have t := pay ⊤ (Beat.stable_top _) (finalStop k)
  rw [g] at t
  unfold S at e
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instHFiniteOfTestable _ qi3
   let q3 := ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T a)))
   have q5 := @Scale.instIsStrictOrderedRingR G
   let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
   let q7 := q3 - (h + b * dim X)
   let q8 := max q7 0
   let q9 := Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)
   let q10 : (Tropic.Basis q6) := { base := 37, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h_1 => max ((rexpect (cool p m (finalStop k)) fun j => Sub.dim (band X j (finalStop k) ⊓ ⊤)) - (dim
                                      (Stage X k) - q3) - h) 0) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h => q9)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h_1 => h) fun h => b * dim X) (Tropic.fork q6 6 (fun h_1 =>
                                      h + b * dim X) (Tropic.fork q6 7 (fun h => q7) fun h => q3)))) (Tropic.fork q6 13 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 q8 q7) fun h => Tropic.Step.zero q6) (Tropic.fork q6 11
     (fun h => dim (Stage X k) - b * dim X) (Tropic.fork q6 12 (fun h => dim (Stage X k)) fun h => Tropic.Op.sub q6 (dim (Stage X k) - b * dim X) (rexpect (cool p m (finalStop k)) fun j => Sub.dim (band X j (finalStop k) ⊓ ⊤)))))
     (Tropic.fork q6 15 (Tropic.fork q6 14 (fun h => rexpect (cool p m (finalStop k)) fun j => Sub.dim (band X j (finalStop k) ⊓ ⊤)) fun h => dim (Stage X k) - q3) (Tropic.fork q6 16 (fun h => (rexpect (cool p m (finalStop k)) fun j =>
     Sub.dim (band X j (finalStop k) ⊓ ⊤)) - (dim (Stage X k) - q3)) (Tropic.fork q6 17 (fun h_1 => (rexpect (cool p m (finalStop k)) fun j => Sub.dim (band X j (finalStop k) ⊓ ⊤)) - (dim (Stage X k) - q3) - h) fun h_1 => Tropic.Op.sub q6
     (max ((rexpect (cool p m (finalStop k)) fun j => Sub.dim (band X j (finalStop k) ⊓ ⊤)) - (dim (Stage X k) - q3) - h) 0) ((rexpect (cool p m (finalStop k)) fun j => Sub.dim (band X j (finalStop k) ⊓ ⊤)) - (dim
     (Stage X k) - q3) - h))))) }
   have q11 := Tropic.spot_intro q6 q10 5 (b * dim X) 37 rfl rfl
   have q12 := Tropic.spot_intro q6 q10 6 (h + b * dim X) 37 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 4 h 37 rfl rfl) _ _ q11 _ _ q12 (@Eq.refl (Scale.R G) (h + b * dim X))
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 7 q7 37 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro q6 q10 8 q3 37 rfl rfl) (Tropic.Op.subRow q6 q3 (h + b * dim X))
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q9 _ (@Tropic.spot_intro q6 q10 3 q9 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 10 _ 37 rfl rfl) q8 _ (@Tropic.spot_intro q6 q10 2 q8 37 rfl rfl)
     (@Tropic.Op.subRow q6 q8 _))) _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 11 _ 37 rfl rfl) _ _ q11 _ _ (@Tropic.spot_intro q6 q10 12 _ 37 rfl rfl) (@Tropic.Op.subRow q6 _ _))
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 9 _ 37 rfl rfl) q7 _ (Tropic.spot_intro q6 q10 7 q7 37 rfl rfl) q8 _ (@Tropic.spot_intro q6 q10 2 q8 37 rfl rfl)
     (@Tropic.Op.subRow q6 q8 q7)) _ q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 14 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 11 _ 37 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _
     (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 15 _ 37 rfl rfl) q3 _ (Tropic.spot_intro q6 q10 8 q3 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 12 _ 37 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 17 _ 37 rfl rfl) h _ (Tropic.spot_intro q6 q10 4 h 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 16 _ 37 rfl rfl) (@Tropic.Op.subRow q6 _ h)) _
     (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 18 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 17 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 0 _ 37 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 16 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 15 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 14 _ 37 rfl rfl)
     (@Tropic.Op.subRow q6 _ _)) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17) _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
   have q22 := Tropic.spot_intro q6 q10 10 (Tropic.Step.zero q6) 37 rfl rfl
   have q23 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q6))
   let q26 := Tropic.Step.two q6
   have q27 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q9 _ (@Tropic.spot_intro q6 q10 3 q9 37 rfl rfl) _ _ q22 q8 _ (Tropic.spot_intro q6 q10 2 q8 37 rfl rfl) (@Tropic.Op.subRow q6 q8 _)))
   have q29 := Tropic.Lin.ofGood _ _ false q8 false _ _ q22 rfl
   have q44 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q6 q10 18 _ 37 rfl rfl) (@Tropic.Op.maxX q6 _ _)
   have q46 := Tropic.spot_intro q6 q10 13 (Tropic.Op.sub q6 (dim (Stage X k) - b * dim X) (rexpect (cool p m (finalStop k)) fun j => Sub.dim (band X j (finalStop k) ⊓ ⊤))) 37 rfl rfl
   have q47 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (dim (Stage X k) - b * dim X) (rexpect (cool p m (finalStop k)) fun j => Sub.dim (band X j (finalStop k) ⊓ ⊤)))) (@Tropic.Op.leSub q6 _ _) e
   have q57 := Tropic.spot_intro q6 q10 1 (Tropic.Step.one q6) 37 rfl rfl
   have q58 := Tropic.Mag.rootMark q6 (Scale.res G (hnatCast (Clock.q c)))
   have q61 := Tropic.spot_intro q6 q10 0 (max ((rexpect (cool p m (finalStop k)) fun j => Sub.dim (band X j (finalStop k) ⊓ ⊤)) - (dim (Stage X k) - q3) - h) 0) 37 rfl rfl
   have q62 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.res G (hnatCast (Clock.q c))) (Tropic.Step.one q6) (max ((rexpect (cool p m (finalStop k)) fun j => Sub.dim (band X j (finalStop k) ⊓ ⊤)) - (dim (Stage X k) - q3) - h) 0)) (@Iff.refl _) t
   have q63 := Tropic.checked q6 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))))))) 37 rfl rfl
   have q65 := fun (q1 : ¬AlmostLE (Clock.d c) q3 (h + b * dim X)) => have q32 := (fun (q31 : ¬Tropic.Cmp q6 (Scale.res G (hnatCast (Clock.q c))) (Tropic.Step.one q6) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :);
     have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) t)) :); have q35 := (fun (q25 : ¬Tropic.Cmp q6 q26 q8 q9) =>
     have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q10 3 q9 37 rfl rfl) q25 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 10)) q29 (Tropic.Pack.spot (Nat.pow 37 3)) q28 :);
     (Tropic.Lin.finish q6 q10 false q8 false (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.spot_intro q6 q10 2 q8 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3))
     (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q30) 0
     (@Tropic.checked q6 q10 _ 37 rfl rfl) q33 :) :); have q38 := (fun (q24 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) => have q36 := (Tropic.Op.maxComp q6 q7 (Tropic.Step.zero q6) q24 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q35) q33 q36 :) :); have q39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q38) :); have q40 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q6 q10 9 _ 37 rfl rfl) q39 :);
     have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q22 q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q9 _ q21) _ q41 :); have q52 := (fun (q49 : Tropic.Good q6 true true q9) => have q50 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q6 q7 (Tropic.Step.zero q6)) q49 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q35) q33 q50 :) :); have q54 := (fun (q4 : ¬Tropic.Promo q6 true q9 (max ((rexpect (cool p m (finalStop k)) fun j => Sub.dim (band X j (finalStop k) ⊓ ⊤)) - (dim (Stage X k) - q3) - h) 0)) =>
     have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q10 0 _ 37 rfl rfl) q4 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) q43 (Tropic.Pack.spot (Nat.pow 37 18)) q44 :);
     have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q46 q47) _ q45 :); (Tropic.Lin.finish q6 q10 true q9 true (Tropic.Pack.spot (Nat.pow 37 3))
     (@Tropic.spot_intro q6 _ 3 q9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4))
     (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot
     (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 18)) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.spot (Nat.pow 37 18))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q48) 0
     (@Tropic.checked q6 q10 _ 37 rfl rfl) q52 :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :); have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 :);
     have q59 := (Tropic.Mag.weak _ _ _ _ _ _ q57 _ _ (Tropic.spot_intro q6 q10 2 q8 37 rfl rfl) (Classical.byContradiction q32) (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) t)) q58 :); have q60 := (Tropic.Mag.plus _ _ _ _ q59 _
     (@Tropic.Mag.plus q6 q10 _ _ (@Tropic.Mag.weak q6 q10 _ q26 q8 _ (Tropic.spot_intro q6 q10 2 q8 37 rfl rfl) q9 _ (Tropic.spot_intro q6 q10 3 q9 37 rfl rfl) (Classical.byContradiction q35) q33 (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q10 _ q26 q9 _ (Tropic.spot_intro q6 q10 3 q9 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 0 _ 37 rfl rfl) q55 q56 (@Tropic.Mag.twoMark q6 _))) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ q61 _ _ q57 q62
     (Tropic.Step.cmp_link _ q26 _ _ q55 q56) _ q60 q63 :); (Tropic.Mag.finish _ _ q64 :)
   exact Classical.byContradiction q65)

set_option maxHeartbeats 4000000 in
theorem sampling (c : Clock G) (V : C.Obj) : Sampling c V := by
  intro _ port vol I D _ _ ii dd ni nd P p2 pm ε pos low a _
  have n := Can.powers (c:=c) a
  let j := G.res (c.q^a : ℕˢ)
  have jp : 0 < j := by unfold j; (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (Hy ℝ) := hnatCast (Clock.q c ^ a)
                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                   let q6 := Tropic.Step.one q5
                                   have q9 := fun (q7 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                   have q10 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.q c)) (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                   let q11 := Tropic.Step.two q5
                                   let q12 := Scale.R.val (Scale.res G q2)
                                   let q13 := q2 - q12
                                   let q14 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q12
                                   let q15 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q6) (Tropic.fork q5 2 (fun h => q2) fun h => Scale.v G)) (Tropic.fork q5 5
                                     (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h => Tropic.Op.sub q5 q6 q2) (Tropic.fork q5 6 (fun h => q14) (Tropic.fork q5 7 (fun h => q12) fun h => Tropic.Step.zero q5))) }
                                   have q16 := Tropic.spot_intro q5 q15 3 (Scale.v G) 11 rfl rfl
                                   have q17 := Tropic.spot_intro q5 q15 4 (Tropic.Step.cost q5 (Scale.v G)) 11 rfl rfl
                                   have q18 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (hnatCast (Clock.q c)) (Scale.v G))
                                   have q19 := Tropic.Mag.weak _ _ _ q11 _ _ q16 _ _ q17 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q10) q18
                                   have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q19
                                   have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl))) _ q20
                                   have q22 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 11 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 11 3))))))) 11 rfl rfl
                                   have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _ q16 q10 q9 _ q21 q22
                                   have q26 := Tropic.spot_intro q5 q15 5 (Tropic.Op.sub q5 q6 q2) 11 rfl rfl
                                   have q27 := @Iff.mp (1 ≤ q2) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 q2)) (Tropic.Op.leSub q5 q6 q2) (@And.left _ _ n)
                                   have q31 := fun (q24 : ¬Tropic.Cmp q5 q11 q6 q2) => have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 2 q2 11 rfl rfl) q24 :); have q28 := (Tropic.Lin.plus _ _ _ _
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q26 q27) :); have q29 := (Tropic.Lin.plus _ _ _ _ _
                                     (@Tropic.Lin.ofZero q5 q15 _ q6 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 5 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 2 q2 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl)
                                     (@Tropic.Op.subRow q5 q6 q2))) _ q28 :); (Tropic.Lin.finish q5 q15 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q29 0 (@Tropic.checked q5 q15 _ 11 rfl rfl)
                                                                                 (Tropic.Step.pos_one q5) :)
                                   have q32 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q9
                                   have q33 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (hnatCast (Clock.q c)) (Scale.v G))
                                   have q34 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) (And.right n) q32 (Tropic.Mag.leftMark _ _ _ _ q33)
                                   have q37 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q2 11 rfl rfl) q3 q9 _ q34
                                     (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q35) :)
                                   have q38 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q37)
                                   have q39 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q13) (@Iff.refl _) q38
                                   have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 7 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 q12)
                                   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q14 _ (@Tropic.spot_intro q5 q15 6 q14 11 rfl rfl) q12 _ (@Tropic.spot_intro q5 q15 7 q12 11 rfl rfl) _ _
                                     (@Tropic.spot_intro q5 q15 8 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q12))) _ q41
                                   have q43 := Tropic.spot_intro q5 q15 8 (Tropic.Step.zero q5) 11 rfl rfl
                                   have q44 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                                   have q45 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q43 q44)
                                   have q48 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                                   have q65 := fun (q62 : Tropic.Good q5 true true q2) => have q63 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (Clock.q c ^ a :)) q62 :);
                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q9 q63 :)
                                   have q69 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q2 11 rfl rfl) (Classical.byContradiction q31) q9 (Tropic.Mag.twoMark q5 (Scale.v G))
                                   have q71 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 11 2)))))) 11 rfl rfl
                                   have q73 := fun (q1 : ¬0 < Scale.res G q2) => have q51 := (fun (q49 : ¬Tropic.Good q5 true true q12) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ q12) q49)) :);
                                     have q52 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q15 7 q12 11 rfl rfl) (Classical.byContradiction q51) :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 8))
                                     (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q43 q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q14 _
                                     (@Tropic.Lin.radd q5 q15 q14 _ (Tropic.spot_intro q5 q15 6 q14 11 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 7 q12 11 rfl rfl) _ _ q43 (@Tropic.Op.subRow q5 _ q12))) _ q53 :); have q56 := (fun
                                     (q47 : ¬Tropic.Good q5 true false q14) => Tropic.Lin.finish q5 q15 true q14 false (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.spot_intro q5 q15 6 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) q54 0 (@Tropic.checked q5 q15 _ 11 rfl rfl) q47 :); have q58 := (fun (q46 : Tropic.Promo q5 false q2 q14) => Tropic.Step.promo_sign _ _ _ _ q46
                                     (Classical.byContradiction q56) :); have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 6 q14 11 rfl rfl) q58 :); have q67 := (fun (q40 : ¬Tropic.Promo q5 true q2 q13) =>
                                     have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q13 11 rfl rfl) q40 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 6)) q59 (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 11 0))) q60 :); (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q15 2 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 11 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q61) 0
                                     (@Tropic.checked q5 q15 _ 11 rfl rfl) q65 :) :); have q68 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q67) :); have q70 := (Tropic.Mag.weak _ _ _ q11 _ _
                                     (Tropic.spot_intro q5 q15 2 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q13 11 rfl rfl) q68 q32 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                     (Tropic.spot_intro q5 q15 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) q39 (Tropic.Step.cmp_link _ q11 _ _ q68 q32) _ (Tropic.Mag.plus _ _ _ _ q69 _ q70) q71 :);
                                     (Tropic.Mag.finish _ _ q72 :)
                                   exact Classical.byContradiction q73)
  have jm : j ≼ₐ[c.d] 1 := by unfold j; (set_option backward.isDefEq.respectTransparency false in
                                         let q2 : (Hy ℝ) := hnatCast (Clock.q c ^ a)
                                         let q3 := Scale.res G q2
                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                         let q7 := Tropic.Step.one q6
                                         let q9 : (Hy ℝ) := hnatCast (Clock.q c)
                                         let q10 := Scale.R.val (Scale.res G q9)
                                         let q11 := Scale.R.val q3
                                         have q14 := @Iff.mp _ (¬Tropic.Cmp q6 q9 (Scale.v G) q7) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                         let q15 := Tropic.Step.two q6
                                         let q16 := q2 - q11
                                         let q17 := q9 - q10
                                         let q18 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q16) (Tropic.fork q6 1 (fun h => q7) fun h => q11)) (Tropic.fork q6 3 (fun h =>
                                                                            Scale.v G) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 (Scale.v G)) fun h => q2))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q7 q2)
                                           (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q9) fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 9 (fun h => q10) (Tropic.fork q6 10 (fun h => q9) fun h => q17))) }
                                         have q19 := Tropic.spot_intro q6 q18 4 (Tropic.Step.cost q6 (Scale.v G)) 9 rfl rfl
                                         have q20 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q9 (Scale.v G))
                                         have q21 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q18 3 (Scale.v G) 9 rfl rfl) _ _ q19 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q14) q20
                                         have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 4 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ q9 _ (@Tropic.Mag.rootMark q6 _))) _ q21
                                         have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 9 rfl rfl))) _ q22
                                         have q24 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 9 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 9 3))))))) 9 rfl rfl
                                         have q28 := Tropic.spot_intro q6 q18 6 (Tropic.Op.sub q6 q7 q2) 9 rfl rfl
                                         have q29 := @Iff.mp (1 ≤ q2) (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 q2)) (Tropic.Op.leSub q6 q7 q2) (@And.left _ _ n)
                                         have q33 := fun (q26 : ¬Tropic.Cmp q6 q15 q7 q2) => have q27 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 5 q2 9 rfl rfl) q26 :); have q30 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q28 q29) :); have q31 := (Tropic.Lin.plus _ _ _ _ _
                                           (@Tropic.Lin.ofZero q6 q18 _ q7 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 6 _ 9 rfl rfl) q2 _ (Tropic.spot_intro q6 q18 5 q2 9 rfl rfl) q7 _
                                           (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) (@Tropic.Op.subRow q6 q7 q2))) _ q30 :);
                                           (Tropic.Lin.finish q6 q18 true q7 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 9 6)) (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 9 6))))) q31 0 (@Tropic.checked q6 q18 _ 9 rfl rfl) (Tropic.Step.pos_one q6) :)
                                         have q35 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 q9 (Scale.v G))
                                         have q43 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q16 _ (@Tropic.spot_intro q6 q18 0 q16 9 rfl rfl) q11 _
                                           (Tropic.spot_intro q6 q18 2 q11 9 rfl rfl) q2 _ (Tropic.spot_intro q6 q18 5 q2 9 rfl rfl) (@Tropic.Op.subRow q6 q2 q11)))
                                         have q46 := Tropic.spot_intro q6 q18 7 (Tropic.Step.cost q6 q9) 9 rfl rfl
                                         have q47 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 8 _ 9 rfl rfl) (Tropic.Mag.rootMark q6 q10)
                                         have q52 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q9 q7) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                         have q53 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q18 10 q9 9 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q6 q9) (Tropic.Step.cmp_z _ _ _ _ q52) q20
                                         have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q18 _ q9 _ q46 (Tropic.Mag.leftMark _ _ _ _ q35)) _ q53
                                         have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q18 _ _ (@Tropic.Mag.ofOne q6 q18 _ (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl))) _ q54
                                         have q64 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 11)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 9 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 9 10)))))) 9 rfl rfl
                                         have q72 := fun (q70 : Tropic.Good q6 true true q9) => have q71 := (Tropic.Step.sign_zero q6 q9 (trop_hnatCast (Clock.q c)) q70 :); (Tropic.Step.cmp_z _ _ _ _ q52 q71 :)
                                         have q79 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl)
                                         have q80 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q79)
                                         have q81 := Tropic.Step.cmp_link _ q15 _ _ (Tropic.Step.cost_lb q6 q9) (Tropic.Step.cmp_z _ _ _ _ q52)
                                         have q102 := fun (q1 : ¬Grow (Clock.d c) q3 1) => have q12 := (fun (q8 : Tropic.Cmp q6 q10 q11 q7) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ q3 _) q8) :); have q13 := (Tropic.Step.cmp_link q6
                                           (Scale.v G) q11 q7 (@Scale.R.mod G q3) (Tropic.Step.cmp_z _ _ _ _ q12) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q18 3
                                           (Scale.v G) 9 rfl rfl) q14 q13 _ q23 q24 :); have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q13 :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _
                                           (Tropic.spot_intro q6 q18 5 q2 9 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) (And.right n) q34 (Tropic.Mag.leftMark _ _ _ _ q35) :); have q39 := (fun (q4 : ¬Tropic.Cmp q6
                                           (Scale.v G) q2 q7) => have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q18 5 q2 9 rfl rfl) q4 q13 _ q36
                                           (@Tropic.checked q6 q18 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q37) :) :); have q40 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
                                           (Classical.byContradiction q39) :); have q41 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q16) (@Iff.refl _) q40 :); have q58 := (fun (q51 : ¬Tropic.Cmp q6 (Scale.v G) q9 q7) =>
                                           have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q18 10 q9 9 rfl rfl) q51 q13 _ q55 (@Tropic.checked q6 q18 _ 9 rfl rfl) :);
                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q56) :) :); have q59 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q9) (Classical.byContradiction q58) :); have q60 := (@Iff.mp _
                                           (¬Tropic.Cmp q6 (Scale.v G) q7 q17) (@Iff.refl _) q59 :); have q62 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) _ _
                                           (Tropic.spot_intro q6 q18 10 q9 9 rfl rfl) q52 q13 :); have q66 := (fun (q50 : Tropic.Promo q6 true q9 q17) => have q61 := (Tropic.Step.cmp_link _ q15 _ _ (Tropic.Step.promo_cmp _ _ _ _ q50)
                                           (Tropic.Step.cmp_z _ _ _ _ q52) :); have q63 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q18 10 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q18 11 q17 9 rfl rfl)
                                           (Tropic.Step.promo_cmp _ _ _ _ q50) (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q6 q18 11 q17 9 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) q60 q61 _ (Tropic.Mag.plus _ _ _ _ q62 _ q63) q64 :); (Tropic.Mag.finish _ _ q65 :) :);
                                           have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 11 q17 9 rfl rfl) q66 :); have q74 := (fun (q48 : ¬Tropic.Promo q6 true q9 q10) =>
                                           have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 9 q10 9 rfl rfl) q48 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9))) q49
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 11))) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q9 _ (@Tropic.Lin.radd q6 q18 q17 _
                                           (@Tropic.spot_intro q6 q18 11 q17 9 rfl rfl) q10 _ (Tropic.spot_intro q6 q18 9 q10 9 rfl rfl) q9 _ (Tropic.spot_intro q6 q18 10 q9 9 rfl rfl) (@Tropic.Op.subRow q6 q9 q10))) _ q68 :);
                                           (Tropic.Lin.finish q6 q18 true q9 true (Tropic.Pack.spot (Nat.pow 9 10)) (Tropic.spot_intro q6 q18 10 q9 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 9 11)) (Tropic.Pack.spot (Nat.pow 9 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 9 11))))) q69 0 (@Tropic.checked q6 q18 _ 9 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74) :);
                                           have q76 := (Tropic.Step.cmp_link _ q15 _ _ q75 (Tropic.Step.cmp_z _ _ _ _ q52) :); have q77 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q18 9 q10 9 rfl rfl) _ _
                                           (@Tropic.spot_intro q6 q18 8 _ 9 rfl rfl) (Tropic.Step.cost_lb q6 q10) q76 (Tropic.Mag.twoMark q6 q10) :); have q89 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q18 10 q9 9 rfl rfl) _ _
                                           (Tropic.spot_intro q6 q18 9 q10 9 rfl rfl) q75 (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q6 q10) :); have q94 := (fun (q44 : Tropic.Cmp q6 q15 q11 q2) =>
                                           have q45 := (Tropic.Step.cmp_link _ _ _ _ q44 (Tropic.Step.cmp_z _ _ _ _ q12) :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q11 9 rfl rfl) _ _
                                           (Tropic.spot_intro q6 q18 5 q2 9 rfl rfl) q44 (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q6 q10) :); have q87 := (fun (q78 : Tropic.Cmp q6 q15 (Tropic.Step.cost q6 q9) q7) =>
                                           have q82 := (Tropic.Mag.weak _ _ _ _ _ _ q46 _ _ (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) q78 q81 (Tropic.Mag.twoMark q6 q10) :); have q83 := (Tropic.Mag.forceMark _ _ _ _ _ q46 _
                                           (Tropic.Mag.plus _ _ _ _ q80 _ q82) (@Tropic.checked q6 q18 _ 9 rfl rfl) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q2 9 rfl rfl) _ _
                                           (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) (And.right n) q45 q83 :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) _ _
                                           (Tropic.spot_intro q6 q18 2 q11 9 rfl rfl) q12 q13 _ (Tropic.Mag.plus _ _ _ _ q84 _ q85) (@Tropic.checked q6 q18 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q86 :) :);
                                           have q88 := (Tropic.Mag.weak _ _ _ q15 _ _ q46 _ _ (Tropic.spot_intro q6 q18 10 q9 9 rfl rfl) (Tropic.Step.cost_ub _ _ q87) q81 (Tropic.Mag.twoMark q6 q10) :); have q90 := (Tropic.Mag.plus _ _ _ _
                                           (Tropic.Mag.plus _ _ _ _ q47 _ q77) _ (Tropic.Mag.plus _ _ _ _ q88 _ q89) :); have q91 := (Tropic.Mag.forceMark _ _ _ _ _ q46 _ q90 (@Tropic.checked q6 q18 _ 9 rfl rfl) :);
                                           have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q2 9 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) (And.right n) q45 q91 :);
                                           have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q18 2 q11 9 rfl rfl) q12 q13 _ (Tropic.Mag.plus _ _ _ _ q92 _ q85)
                                           (@Tropic.checked q6 q18 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :) :); have q95 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q18 5 q2 9 rfl rfl) q94 :); have q99 := (fun
                                           (q42 : ¬Tropic.Cmp q6 q15 q11 q16) => have q96 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q18 0 q16 9 rfl rfl) q42 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 9 5))) q95 (Tropic.Pack.spot (Nat.pow 9 0)) q96 :); (Tropic.Lin.finish q6 q18 false q11 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q6 q18 2 q11 9 rfl rfl)
                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))))
                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q97) 0 (@Tropic.checked q6 q18 _ 9 rfl rfl)
                                           (Tropic.Step.cmp_z _ _ _ _ q12) :) :); have q100 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) (Tropic.Step.cmp_z _ _ _ _ q12) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) q41 q100 _ (@Tropic.Mag.plus q6 q18 _ _ (@Tropic.Mag.strong q6 q18 _ q10 q7 _
                                           (Tropic.spot_intro q6 q18 1 q7 9 rfl rfl) q11 _ (Tropic.spot_intro q6 q18 2 q11 9 rfl rfl) q12 q13) _ (@Tropic.Mag.weak q6 q18 _ q15 q11 _ (Tropic.spot_intro q6 q18 2 q11 9 rfl rfl) q16 _
                                           (Tropic.spot_intro q6 q18 0 q16 9 rfl rfl) (Classical.byContradiction q99) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q6 (Scale.v G)))) (@Tropic.checked q6 q18 _ 9 rfl rfl) :);
                                           (Tropic.Mag.finish _ _ q101 :)
                                         exact Classical.byContradiction q102)
  let δ := ε / 2 / j
  obtain ⟨T,w⟩ := Can.run (c:=c) (ε:=δ) ⟨p2,pm⟩ ⟨ii,ni⟩ ⟨dd,nd⟩ (port.supply vol) vol
    (by unfold δ; positivity) (by unfold δ; (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q3 := ε / 2
                                             have q4 := @Scale.instIsStrictOrderedRingR G
                                             let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                             have q7 := Tropic.Op.flipMul q5 ε (Tropic.Op.inv q5 2) q3 (Tropic.Op.divRow q5 ε 2)
                                             have q8 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                                             let q9 := Tropic.Step.one q5
                                             let q10 := Tropic.Op.inv q5 j
                                             have q11 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q3 / j) (Tropic.fork q5 1 (fun h => q9) fun h => j)) (Tropic.fork q5 3 (fun h => q10)
                                               (Tropic.fork q5 4 (fun h => q3) fun h => ε)) }) 4 q3 15 rfl rfl
                                             have q12 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q3 / j) (Tropic.fork q5 1 (fun h => q9) fun h => j)) (Tropic.fork q5 3 (fun h => q10)
                                               (Tropic.fork q5 4 (fun h => q3) fun h => ε)) }) 5 ε 15 rfl rfl
                                             have q13 := Tropic.Lin.rscale _ _ _ _ q11 _ _ q12 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q7 q8)
                                             have q14 := Tropic.Lin.ofZero _ _ false ε _ (Tropic.Lin.rzNeg _ _ _ q13)
                                             have q20 := fun (q16 : Tropic.Good q5 false false j) => have q17 := (Iff.mpr (Tropic.Step.inv_good q5 j q10 rfl false false) q16 :); have q18 := (Iff.mp
                                               (Tropic.Step.inv_good q5 j q10 rfl true true) (Tropic.Step.of_zero _ _ true q17) :); (@Iff.mp (0 < j) (¬Tropic.Good q5 true true j) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) j) jp q18 :)
                                             let q21 := Scale.res G (hnatCast (Clock.q c))
                                             have q22 := Tropic.Step.cmp_link q5 q21 q9 ε low (Tropic.Step.cmp_link q5 q21 j q9 jm q20)
                                             have q24 := fun (q6 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) ε q3) => have q15 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q6) 2 :);
                                               (Tropic.Lin.finish q5 ({ base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q3 / j) (Tropic.fork q5 1 (fun h => q9) fun h => j)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4
                                                  (fun h => q3) fun h => ε)) }) false ε false (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro q5 _ 5 ε 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 1)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 2))
                                                  (Tropic.Lin.plus _ _ _ _ _ q14 _ q15) 0 (@Tropic.checked q5 _ _ 15 rfl rfl) q22 :)
                                             have q25 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q22
                                             have q28 := fun (q26 : Tropic.Good q5 false false q10) => @Iff.mp (0 < j) (¬Tropic.Good q5 true true j) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) j) jp (@Iff.mp _ _
                                               (Tropic.Step.inv_good q5 j q10 rfl true true) (@Tropic.Step.of_zero q5 q10 _ q26))
                                             have q29 := Tropic.Step.prod_nz _ q3 _ (q3 / j) (Tropic.Op.divRow q5 q3 j) q25 q28
                                             have q30 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q3 / j) (Tropic.fork q5 1 (fun h => q9) fun h => j)) (Tropic.fork q5 3 (fun h => q10)
                                               (Tropic.fork q5 4 (fun h => q3) fun h => ε)) }) 1 q9 15 rfl rfl
                                             have q31 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q30)
                                             have q32 := Tropic.Mag.ofUnit _ _ q21 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q3 _ q11 q10 _ (@Tropic.spot_intro q5 _ 3 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 0 _ 15 rfl rfl)
                                               (Tropic.Op.divRow q5 q3 j) q29))
                                             have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q21 _ (@Tropic.Mag.ofInv q5 _ j _ (@Tropic.spot_intro q5 _ 2 j 15 rfl rfl) q10 _
                                               (@Tropic.spot_intro q5 _ 3 q10 15 rfl rfl) rfl q20)) _ q32
                                             have q34 := Tropic.Mag.ofUnit q5 ({ base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q3 / j) (Tropic.fork q5 1 (fun h => q9) fun h => j)) (Tropic.fork q5 3 (fun h => q10)
                                               (Tropic.fork q5 4 (fun h => q3) fun h => ε)) }) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q31
                                             have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q21 q21 q9 _ q30 ε _ q12 low (Tropic.Step.cmp_link q5 q21 j q9 jm q20) (@Tropic.Mag.rootMark q5 q21)) _ (@Tropic.Mag.plus q5 _ q21 _
                                               (@Tropic.Mag.weak q5 _ q21 q21 j _ (@Tropic.spot_intro q5 _ 2 j 15 rfl rfl) q9 _ q30 jm q20 (@Tropic.Mag.rootMark q5 q21)) _ (@Tropic.Mag.weak q5 _ q21 _ ε _ q12 q3 _ q11
                                               (Classical.byContradiction q24) q22 (@Tropic.Mag.twoMark q5 q21)))
                                             have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q34 _ q33) _ q35
                                             have q37 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q3 / j) (Tropic.fork q5 1 (fun h => q9) fun h => j)) (Tropic.fork q5 3 (fun h => q10)
                                               (Tropic.fork q5 4 (fun h => q3) fun h => ε)) }) 0 (q3 / j) 15 rfl rfl
                                             have q38 := Tropic.checked q5 ({ base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q3 / j) (Tropic.fork q5 1 (fun h => q9) fun h => j)) (Tropic.fork q5 3 (fun h => q10)
                                               (Tropic.fork q5 4 (fun h => q3) fun h => ε)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))))) 15 rfl rfl
                                             have q40 := fun (q1 : ¬Grow (Clock.d c) 1 (q3 / j)) => have q39 := (Tropic.Mag.forceOut q5
                                               ({ base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q3 / j) (Tropic.fork q5 1 (fun h => q9) fun h => j)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h => q3) fun h =>
                                               ε)) }) q21 q21 (q3 / j) (Tropic.Pack.spot (Nat.pow 15 0)) q37 q9 (Tropic.Pack.spot (Nat.pow 15 1)) q30 q1 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 15 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) q36 q38 :); (Tropic.Mag.finish _ _ q39 :)
                                             exact Classical.byContradiction q40)) a
  refine ⟨⟨T.U, T.read⟩,?_⟩
  intro k _ X Z r p h L len f hf b nn sq
  change ∃ s, (r.run k (T.read s)).ker.dim ≤ j*h+b*X.dim+ε
  have cap : k < c.M := by (set_option backward.isDefEq.respectTransparency false in
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := Tropic.Step.two q4
                            have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q7 := Tropic.Step.one q4
                            have q9 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                            have q10 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q9 rfl
                            have q11 := Tropic.X.NF.scale q4 q7 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨2, 0, 0⟩)
                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) 0 2 1 0 rfl (Tropic.Op.castRow q4 2) (Tropic.X.NF.one q4) q10
                            have q14 := fun (q2 : ¬Tropic.Cmp q4 q5 2 q7) => have q8 := (Tropic.X.D.small _ false _ false q7 _ (Tropic.X.NF.one q4) q2 :); have q12 := (Tropic.X.D.donePos _ _ _ _
                              (Tropic.X.D.scale _ _ _ _ _ _ _ _ q8 q10) q11 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q12) :)
                            have q17 := fun (q15 : Tropic.Good q4 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q15)
                            have q18 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q17
                            let q19 : (Hy ℝ) := hnatCast (Clock.q c)
                            have q20 := @Iff.mp _ (¬Tropic.Cmp q4 q19 (hnatCast (Clock.S c)) q7) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                            let q21 : (Hy ℝ) := hnatCast (Clock.M c)
                            let q22 : (Hy ℝ) := hnatCast (Clock.q c ^ a)
                            let q23 := q19 ^ a
                            have q24 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => hnatCast (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c))))
                                                                  (Tropic.fork q4 3 (fun h => q21) (Tropic.fork q4 4 (fun h => q22) fun h => q23)) }) 1 (hnatCast (Clock.S c)) 9 rfl rfl
                            have q25 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => hnatCast (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c))))
                                                                  (Tropic.fork q4 3 (fun h => q21) (Tropic.fork q4 4 (fun h => q22) fun h => q23)) }) 2 (Tropic.Step.cost q4 (hnatCast (Clock.S c))) 9 rfl rfl
                            have q26 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q19 (hnatCast (Clock.S c)))
                            have q27 := Tropic.Mag.weak _ _ _ q5 _ _ q24 _ _ q25 (Tropic.Step.cost_lb q4 (hnatCast (Clock.S c))) (Tropic.Step.cmp_z _ _ _ _ q20) q26
                            have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 9 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q27
                            have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q7 9 rfl rfl))) _ q28
                            have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))) q18 _ q29
                              (@Tropic.checked q4 _ _ 9 rfl rfl)
                            let q33 := q19 ^ a
                            have q34 := @Cash.Rules.powFacts (Hy ℝ) (Tropic.X.NF.setup q4) q19 a
                            have q37 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q19 q7) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                            have q38 := fun (q32 : ¬0 < q33) => have q35 := (Tropic.Op.orElim _ _ (And.left (And.right q34)) q32 :); have q36 := (Tropic.Step.sign_zero q4 q19 (Cash.NSARules.nat_nonneg (Clock.q c)) q35 :);
                              (Tropic.Step.cmp_z _ _ _ _ q37 q36 :)
                            let q39 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                            let q40 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q39
                            have q41 := Tropic.Op.aliasEq q4 q22 q23 (Cash.NSARules.nat_pow (Clock.q c) a)
                            have q42 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q39
                            have q43 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                            have q44 := Tropic.X.NF.scale q4 q23 q22 q40 q40 0 1 0 0 rfl q41 (Tropic.X.NF.atom q4 q23) q43
                            have q48 := fun (q31 : ¬Tropic.Cmp q4 q5 q23 q22) => have q45 := (Tropic.X.D.small q4 false q23 false q22 q40 q44 q31 :); have q46 := (Tropic.X.D.donePos _ _ _ _ q45 (Tropic.X.NF.atom q4 q23) :);
                              (@Iff.mp (0 < q33) (¬Tropic.Good q4 true true q23) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q23) (Classical.byContradiction q38) (Tropic.Step.of_zero q4 q23 true q46) :)
                            have q51 := fun (q49 : Tropic.Good q4 false false q23) => @Iff.mp (0 < q33) (¬Tropic.Good q4 true true q23) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q23) (Classical.byContradiction q38)
                              (Tropic.Step.of_zero q4 q23 true q49)
                            have q52 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q51
                            have q53 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => hnatCast (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c))))
                                                                  (Tropic.fork q4 3 (fun h => q21) (Tropic.fork q4 4 (fun h => q22) fun h => q23)) }) 4 q22 9 rfl rfl
                            have q54 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => hnatCast (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c))))
                                                                  (Tropic.fork q4 3 (fun h => q21) (Tropic.fork q4 4 (fun h => q22) fun h => q23)) }) 0 q7 9 rfl rfl
                            have q55 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q19 (hnatCast (Clock.S c)))
                            have q56 := Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ q54 (And.right n) q52 (Tropic.Mag.leftMark _ _ _ _ q55)
                            have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast k) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q62 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                              (Tropic.X.NF.setup q4))))
                            have q63 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q61 q62
                            have q64 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q21 (hnatCast k)) (Tropic.X.NF.atom q4 q21) (Tropic.X.NF.atom q4 (hnatCast k)) q63
                            have q66 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q67 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                            have q68 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q61 q66 q67
                            have q70 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q71 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                              (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q39)
                            have q72 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast k) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                              (Tropic.X.NF.setup q4)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1)
                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q39))
                            have q73 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q71 q72
                            have q75 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) p _ _ _ 1 q42
                            have q76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
                            have q77 := Tropic.X.NF.mul q4 p q22 (p * q22) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) p (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                              (Tropic.X.NF.setup q4)))) q40 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) p (nat_lit 1) q39)) (@Eq.refl (Hy ℝ) (p * q22))
                              (Tropic.X.NF.atom q4 p) q44 q76
                            have q78 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast k) (nat_lit 1) (@Cash.Proof.eps
                              (Hy ℝ) (Tropic.X.NF.setup q4))))
                            have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) p (nat_lit 1) q39) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q80 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q79 q78
                            have q81 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (hnatCast k) (p * q22)) (Tropic.X.NF.atom q4 (hnatCast k)) q77 q80
                            have q82 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (hnatCast k) (p * q22))) (Tropic.Op.leSub q4 (hnatCast k) (p * q22)) len
                            have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast k) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q84 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q83 q79 q67
                            have q85 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q21 _ _ _ q81 q82) q84
                            have q86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q87 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) p (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                              (Tropic.X.NF.setup q4))))
                            have q88 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q86 q87
                            have q89 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 p q7) (Tropic.X.NF.atom q4 p) (Tropic.X.NF.one q4) q88
                            have q90 := @Iff.mp (p ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 p q7)) (Tropic.Op.leSub q4 p q7) (@Rig.Laser.le_one G kx C c X Z I D r P p h L)
                            have q91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) p (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q92 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q86 q91 q67
                            have q93 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q21 _ _ _ q89 q90) q92
                            have q94 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q4) q39
                            have q95 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                            have q96 := @Cash.Proof.preR _ (Tropic.X.NF.setup q4) p _ _ _ 1 q94
                            have q97 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q96 rfl
                            have q98 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) q40 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) p (nat_lit 1) q39))
                            have q99 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ q95 q97 q98
                            have q100 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q9 rfl
                            have q101 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) p (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                            have q102 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
                            have q103 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ)
                              (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) p (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                            have q104 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ q100 q102 q103
                            have q105 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ)
                              (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) p (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))))
                              (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) p (nat_lit 1) q39)) q40)
                            have q106 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ q104 q99 q105
                            have q107 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q4 (Tropic.Op.sub q4 q7 q22) (Tropic.Op.sub q4 p q7))
                            have q108 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q109 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                            have q110 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q108 q109
                            have q111 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q7 q22) (Tropic.X.NF.one q4) q44 q110
                            have q114 := Tropic.X.G.gap _ _ _ (XRTrop.hnat (Clock.q c)) rfl
                            have q117 := fun (q115 : Tropic.Good q4 true true q19) => have q116 := (Tropic.Step.sign_zero q4 q19 (Cash.NSARules.nat_nonneg (Clock.q c)) q115 :); (Tropic.Step.cmp_z _ _ _ _ q37 q116 :)
                            let q118 := Tropic.Op.sub q4 q7 q19
                            have q119 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                              (Tropic.X.NF.setup q4))))
                            have q120 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q86 q119
                            have q121 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q19 q7) (Tropic.X.NF.atom q4 q19) (Tropic.X.NF.one q4) q120
                            have q122 := Tropic.X.D.good _ true q118 false _ _ q121 (Tropic.X.Gap.pos _ _ q114 q117)
                            have q123 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q124 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q123 q109
                            have q125 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q7 q19) (Tropic.X.NF.one q4) (Tropic.X.NF.atom q4 q19) q124
                            have q126 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q127 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q86 q126 q67
                            have q128 := @Iff.mpr _ (Tropic.Good q4 true true q118) (Tropic.Op.leSub q4 q7 q19) (Tropic.X.D.doneNeg _ _ _ _ _ q122 q125 q127)
                            have q130 := fun (q112 : ¬1 ≤ q33) => have q113 := (Tropic.Op.orElim _ _ (@And.right _ _ (And.right q34)) q112 :); (@Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q4 q19 q7) q113 q128 :)
                            have q131 := @Iff.mp (1 ≤ q33) (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 q23)) (Tropic.Op.leSub q4 q7 q23) (Classical.byContradiction q130)
                            have q132 := Tropic.X.D.good _ _ (Tropic.Op.sub q4 q7 q22) _ _ _ (@Tropic.X.NF.sub q4 q7 q23 _ _ q40 _ (@Tropic.Op.subRow q4 q7 q23) (Tropic.X.NF.one q4) (Tropic.X.NF.atom q4 q23) q110) q131
                            have q133 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q134 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q133 q108 q67
                            have q135 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q86 q70 q67
                            have q136 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q132 q134) q111 q135
                            have q137 := Tropic.X.D.good _ _ q21 false _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ q107 q111 q89 q106) (Tropic.Step.prod_sign _ _ _ _ rfl _ _ q136 q90)
                            have q138 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) p (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q139 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q133 q138 q67
                            have q140 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                              (Tropic.X.NF.setup q4) p (nat_lit 1) q39)) q40)
                            have q141 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q139 q140
                            have q142 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast k) (nat_lit 1) (@Cash.Proof.eps
                              (Hy ℝ) (Tropic.X.NF.setup q4)))) q40
                            have q143 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q40
                            have q144 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) p (nat_lit 1) q39) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q145 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q144 q143
                            have q146 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q145 q142
                            have q147 := Tropic.X.D.plus _ _ _ _ _ _ q85 (Tropic.X.D.plus _ _ _ _ _ _ q93 q137 q141) q146
                            have q148 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                              (Tropic.X.NF.setup q4))))
                            have q149 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q108 q148
                            have q150 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                              (Tropic.X.NF.setup q4))))
                            have q151 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q83 q149 q150
                            have q152 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q155 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.S c)) q21 q7) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                            have q157 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => hnatCast (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c))))
                                                                   (Tropic.fork q4 3 (fun h => q21) (Tropic.fork q4 4 (fun h => q22) fun h => q23)) }) 3 q21 9 rfl rfl
                            have q158 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => hnatCast (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c))))
                                                                   (Tropic.fork q4 3 (fun h => q21) (Tropic.fork q4 4 (fun h => q22) fun h => q23)) }) 5 q23 9 rfl rfl
                            have q163 := fun (q1 : ¬k < Clock.M c) => have q60 := (fun (q58 : ¬Tropic.Good q4 true true (Tropic.Op.sub q4 q21 (hnatCast k))) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.strict q4 _ _ _ k) q58) :);
                              have q65 := (Tropic.X.D.good _ _ q21 _ _ _ q64 (Classical.byContradiction q60) :); have q156 := (fun (q57 : ¬Tropic.Cmp q4 q5 q21 q23) => have q69 := (Tropic.X.D.small q4 true q21 true q23 q40
                              (Tropic.X.NF.atom q4 q23) q57 :); have q74 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q65 q68) (Tropic.X.D.negate _ _ _ _ _ q69 q70) q73 :); have q153 := (Tropic.X.D.doneNeg _ _ _ _ _
                              (Tropic.X.D.plus _ _ _ _ _ _ q74 q147 q151) (Tropic.X.NF.atom q4 q21) q152 :); have q154 := (Tropic.Step.sign_zero q4 q21 (Cash.NSARules.nat_nonneg (Clock.M c)) q153 :);
                              (Tropic.Step.cmp_z _ _ _ _ q155 q154 :) :); have q159 := (Tropic.Mag.weak _ _ _ _ _ _ q157 _ _ q158 (Classical.byContradiction q156) (Tropic.Step.cmp_z _ _ _ _ q155) q26 :);
                              have q160 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ q5 q23 _ (@Tropic.spot_intro q4 _ 5 q23 9 rfl rfl) q22 _ q53 (Classical.byContradiction q48) q51 q26) _ q159 :);
                              have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q7 9 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 q21 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))) q18 _
                              (Tropic.Mag.plus _ _ _ _ q56 _ q160) (@Tropic.checked q4 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q161) :)
                            exact Classical.byContradiction q163)
  have t := Cue.cash r L.nonneg L.le_one len nn sq
    (w k cap ⟨f, Hom.ker_eq_bot_iff.mp hf⟩ r L)
  rw [mul_add, show j*δ = ε/2 by exact mul_div_cancel₀ _ jp.ne'] at t
  by_contra! bad
  have g : j*h+b*X.dim+ε ≤ ravg fun s => (r.run k (T.read s)).ker.dim := by
    (suffices q0 : ∀ (i : NSA.Obj.El T.U), j * h + b * dim X + ε ≤ Sub.dim (Hom.ker (Rig.run r k (ieval T.read i))) from (by
        rename_i qi1 qi2
        set_option backward.isDefEq.respectTransparency false in
        let q1 := Choir I D (Clock.q c ^ a)
        have q2 := @instHFiniteOfTestable _ (@instTestableU G c q1 T)
        have q3 := @instNonemptyElU G c q1 T
        have q4 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif T.U)) (@instTestableU G c q1 T)
        have q5 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q4) (j * h + b * dim X + ε) rfl
        have q15 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El T.U) (q8 : Plot q7) => have q9 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X k) q6 :); have q10 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage Z
          (Clock.q c ^ a) :) q6 :); have q11 := (Plot.app (Plot.app (@Hom.legal_ker G kx C q6) q9) q10 :); have q12 := (Plot.app (@legal_ieval_const T.U q1 T.read q6) q8 :); have q13 := (Plot.app
          (@Rig.legal_run _ kx C c X Z I D r _ qi1 _ qi2 q6) q12 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q6) q9) (Plot.app q11 q13) :)
        have q16 := @legal_fun (NSA.Obj.El T.U) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn T.U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (Hom.ker
          (Rig.run r k (ieval T.read i)))) q15
        have q17 := @instModMassMeasure T.U G (HDist.unif T.U)
        have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El T.U) ravg (instSummatorRElReval (HDist.measure (HDist.unif T.U))) (fun i => Sub.dim (Hom.ker (Rig.run r k (ieval T.read i)))) q16
        have q19 := @instSupportSupp T.U (HDist.measure (HDist.unif T.U))
        have q20 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q4 q17 _ q19
        have q21 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q5 q18 True.intro q0)); intro; exact (bad _).le
  unfold j at g
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Clock.q c ^ a
   have q6 := @instHFiniteOfTestable _ (@Ticketed._proof_1 G c I D q5 T)
   have q7 := @Ticketed._proof_2 G c I D q5 T
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q9 := @instHFiniteOfTestable _ (@instTestableU G c (Choir I D q5) T)
   have q10 := @instNonemptyElU G c (Choir I D q5) T
   have q11 := Tropic.spot_intro q4 ({ base := 53, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h_1 => max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
                                         (hnatCast q5) * h + ε / 2 + b * dim X)) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => ε)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h_1 => Scale.res G (hnatCast q5) * h) fun h =>
                                         b * dim X) (Tropic.fork q4 5 (fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X) fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X + ε))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h_1 =>
     Tropic.Op.sub q4 (Scale.res G (hnatCast q5) * h + b * dim X + ε) (ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s))))) (Tropic.fork q4 8 (fun h => ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s)))) fun h =>
     ε / 2)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2) fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X) (Tropic.fork q4 12 (fun h_1 => (ravg fun a => Sub.dim (Hom.ker (Rig.run r k
     (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) fun h_1 => Tropic.Op.sub q4 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0)
     ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X))))) }) 3 (Scale.res G (hnatCast q5) * h) 53 rfl rfl
   have q12 := Tropic.spot_intro q4 ({ base := 53, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h_1 => max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
                                         (hnatCast q5) * h + ε / 2 + b * dim X)) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => ε)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h_1 => Scale.res G (hnatCast q5) * h) fun h =>
                                         b * dim X) (Tropic.fork q4 5 (fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X) fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X + ε))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h_1 =>
     Tropic.Op.sub q4 (Scale.res G (hnatCast q5) * h + b * dim X + ε) (ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s))))) (Tropic.fork q4 8 (fun h => ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s)))) fun h =>
     ε / 2)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2) fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X) (Tropic.fork q4 12 (fun h_1 => (ravg fun a => Sub.dim (Hom.ker (Rig.run r k
     (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) fun h_1 => Tropic.Op.sub q4 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0)
     ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X))))) }) 4 (b * dim X) 53 rfl rfl
   have q13 := Tropic.spot_intro q4 ({ base := 53, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h_1 => max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
                                         (hnatCast q5) * h + ε / 2 + b * dim X)) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => ε)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h_1 => Scale.res G (hnatCast q5) * h) fun h =>
                                         b * dim X) (Tropic.fork q4 5 (fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X) fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X + ε))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h_1 =>
     Tropic.Op.sub q4 (Scale.res G (hnatCast q5) * h + b * dim X + ε) (ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s))))) (Tropic.fork q4 8 (fun h => ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s)))) fun h =>
     ε / 2)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2) fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X) (Tropic.fork q4 12 (fun h_1 => (ravg fun a => Sub.dim (Hom.ker (Rig.run r k
     (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) fun h_1 => Tropic.Op.sub q4 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0)
     ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X))))) }) 5 (Scale.res G (hnatCast q5) * h + b * dim X) 53 rfl rfl
   have q14 := @Eq.refl (Scale.R G) (Scale.res G (hnatCast q5) * h + b * dim X)
   have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q14)
   have q16 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ q13 ε _ (@Tropic.spot_intro q4 _ 2 ε 53 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 53 rfl rfl) rfl)) 2
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q15 2) _ q16
   have q18 := Tropic.Op.flipMul q4 ε (Tropic.Op.inv q4 2) (ε / 2) (Tropic.Op.divRow q4 ε 2)
   have q19 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
   have q20 := Tropic.spot_intro q4 ({ base := 53, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h_1 => max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
                                         (hnatCast q5) * h + ε / 2 + b * dim X)) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => ε)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h_1 => Scale.res G (hnatCast q5) * h) fun h =>
                                         b * dim X) (Tropic.fork q4 5 (fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X) fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X + ε))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h_1 =>
     Tropic.Op.sub q4 (Scale.res G (hnatCast q5) * h + b * dim X + ε) (ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s))))) (Tropic.fork q4 8 (fun h => ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s)))) fun h =>
     ε / 2)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2) fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X) (Tropic.fork q4 12 (fun h_1 => (ravg fun a => Sub.dim (Hom.ker (Rig.run r k
     (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) fun h_1 => Tropic.Op.sub q4 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0)
     ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X))))) }) 9 (ε / 2) 53 rfl rfl
   have q21 := Tropic.spot_intro q4 ({ base := 53, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h_1 => max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
                                         (hnatCast q5) * h + ε / 2 + b * dim X)) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => ε)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h_1 => Scale.res G (hnatCast q5) * h) fun h =>
                                         b * dim X) (Tropic.fork q4 5 (fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X) fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X + ε))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h_1 =>
     Tropic.Op.sub q4 (Scale.res G (hnatCast q5) * h + b * dim X + ε) (ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s))))) (Tropic.fork q4 8 (fun h => ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s)))) fun h =>
     ε / 2)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2) fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X) (Tropic.fork q4 12 (fun h_1 => (ravg fun a => Sub.dim (Hom.ker (Rig.run r k
     (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) fun h_1 => Tropic.Op.sub q4 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0)
     ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X))))) }) 2 ε 53 rfl rfl
   have q22 := Tropic.Lin.rscale _ _ _ _ q20 _ _ q21 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q18 q19)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 7 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 8 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 53 rfl rfl)
     (@Tropic.Op.subRow q4 _ _)) 2) _ (Tropic.Lin.rzNeg _ _ _ q22)
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 _ _ (@Tropic.Lin.radd q4 _ _ _ q11 _ _ q20 _ _ (@Tropic.spot_intro q4 _ 10 _ 53 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzTimes q4 _ _ (@Tropic.Lin.radd q4 _ _ _
     (@Tropic.spot_intro q4 _ 10 _ 53 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q4 _ 11 _ 53 rfl rfl) rfl) 2)
   have q25 := Tropic.spot_intro q4 ({ base := 53, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h_1 => max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
                                         (hnatCast q5) * h + ε / 2 + b * dim X)) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => ε)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h_1 => Scale.res G (hnatCast q5) * h) fun h =>
                                         b * dim X) (Tropic.fork q4 5 (fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X) fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X + ε))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h_1 =>
     Tropic.Op.sub q4 (Scale.res G (hnatCast q5) * h + b * dim X + ε) (ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s))))) (Tropic.fork q4 8 (fun h => ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s)))) fun h =>
     ε / 2)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2) fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X) (Tropic.fork q4 12 (fun h_1 => (ravg fun a => Sub.dim (Hom.ker (Rig.run r k
     (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) fun h_1 => Tropic.Op.sub q4 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0)
     ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X))))) }) 13 (Tropic.Op.sub q4 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
     (hnatCast q5) * h + ε / 2 + b * dim X)) 0) ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X))) 53 rfl rfl
   have q26 := Tropic.spot_intro q4 ({ base := 53, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h_1 => max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
                                         (hnatCast q5) * h + ε / 2 + b * dim X)) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => ε)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h_1 => Scale.res G (hnatCast q5) * h) fun h =>
                                         b * dim X) (Tropic.fork q4 5 (fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X) fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X + ε))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h_1 =>
     Tropic.Op.sub q4 (Scale.res G (hnatCast q5) * h + b * dim X + ε) (ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s))))) (Tropic.fork q4 8 (fun h => ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s)))) fun h =>
     ε / 2)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2) fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X) (Tropic.fork q4 12 (fun h_1 => (ravg fun a => Sub.dim (Hom.ker (Rig.run r k
     (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) fun h_1 => Tropic.Op.sub q4 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0)
     ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X))))) }) 12 ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
     (hnatCast q5) * h + ε / 2 + b * dim X)) 53 rfl rfl
   have q27 := Tropic.spot_intro q4 ({ base := 53, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h_1 => max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
                                         (hnatCast q5) * h + ε / 2 + b * dim X)) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => ε)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h_1 => Scale.res G (hnatCast q5) * h) fun h =>
                                         b * dim X) (Tropic.fork q4 5 (fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X) fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X + ε))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h_1 =>
     Tropic.Op.sub q4 (Scale.res G (hnatCast q5) * h + b * dim X + ε) (ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s))))) (Tropic.fork q4 8 (fun h => ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s)))) fun h =>
     ε / 2)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2) fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X) (Tropic.fork q4 12 (fun h_1 => (ravg fun a => Sub.dim (Hom.ker (Rig.run r k
     (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) fun h_1 => Tropic.Op.sub q4 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0)
     ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X))))) }) 0 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
     (hnatCast q5) * h + ε / 2 + b * dim X)) 0) 53 rfl rfl
   have q28 := Tropic.Op.subRow q4 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0) ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k
     (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X))
   have q29 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ q27 q28)
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 12 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 11 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 8 _ 53 rfl rfl)
     (@Tropic.Op.subRow q4 _ _)) 2) _ (Tropic.Lin.rzTimes _ _ _ q29 2)
   have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q23) _ (Tropic.Lin.rzPlus _ _ _ q24 _ q30)
   have q32 := Tropic.spot_intro q4 ({ base := 53, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h_1 => max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
                                         (hnatCast q5) * h + ε / 2 + b * dim X)) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => ε)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h_1 => Scale.res G (hnatCast q5) * h) fun h =>
                                         b * dim X) (Tropic.fork q4 5 (fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X) fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X + ε))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h_1 =>
     Tropic.Op.sub q4 (Scale.res G (hnatCast q5) * h + b * dim X + ε) (ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s))))) (Tropic.fork q4 8 (fun h => ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s)))) fun h =>
     ε / 2)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2) fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X) (Tropic.fork q4 12 (fun h_1 => (ravg fun a => Sub.dim (Hom.ker (Rig.run r k
     (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) fun h_1 => Tropic.Op.sub q4 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0)
     ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X))))) }) 7 (Tropic.Op.sub q4 (Scale.res G (hnatCast q5) * h + b * dim X + ε) (ravg fun s => Sub.dim (Hom.ker
     (Rig.run r k (ieval T.read s))))) 53 rfl rfl
   have q33 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Scale.res G (hnatCast q5) * h + b * dim X + ε) (ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s)))))) (@Tropic.Op.leSub q4 _ _) g
   have q34 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Lin.ofGood _ _ _ ε _ _ _ q32 q33) 2
   have q35 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true ε _ q31) _ q34
   have q37 := Tropic.Lin.ofGood _ _ true ε false _ _ q25 (@Tropic.Op.maxX q4 _ _)
   have q38 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 13)) q37 2
   have q40 := @Iff.mp (0 < ε) (¬Tropic.Good q4 true true ε) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) ε) pos
   have q42 := fun (q2 : ¬Tropic.Promo q4 true ε (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0)) => have q36 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 53 0))) (@Tropic.Lin.ofNotPromo q4 _ ε _ _ _ q27 q2) 2 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ q35 _ (Tropic.Lin.plus _ _ _ _ _ q36 _ q38) :);
     (Tropic.Lin.finish q4 ({ base := 53, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h_1 => max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
                                (hnatCast q5) * h + ε / 2 + b * dim X)) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => ε)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h_1 => Scale.res G (hnatCast q5) * h) fun h => b * dim X)
                                (Tropic.fork q4 5 (fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X) fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X + ε))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h_1 => Tropic.Op.sub q4
        (Scale.res G (hnatCast q5) * h + b * dim X + ε) (ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s))))) (Tropic.fork q4 8 (fun h => ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s)))) fun h => ε / 2))
        (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2) fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X) (Tropic.fork q4 12 (fun h_1 => (ravg fun a => Sub.dim (Hom.ker (Rig.run r k
        (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) fun h_1 => Tropic.Op.sub q4 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0)
        ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X))))) }) true ε true (Tropic.Pack.spot (Nat.pow 53 2)) (@Tropic.spot_intro q4 _ 2 ε 53 rfl rfl) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 4))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 53 5))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 5)) (Tropic.Pack.spot (Nat.pow 53 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 53 6))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 7)) (Tropic.Pack.spot (Nat.pow 53 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6)))) 2)
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 2)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 53 10)) (Tropic.Pack.spot (Nat.pow 53 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 11)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 53 12)) (Tropic.Pack.spot (Nat.pow 53 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 8)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 13))
        (Tropic.Pack.spot (Nat.pow 53 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0))))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 7))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 53 0))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 13)) 2))) q39 0 (@Tropic.checked q4 _ _ 53 rfl rfl) q40 :)
   have q43 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42)
   let q44 := Scale.res G (hnatCast (Clock.q c))
   have q45 := Tropic.Step.cmp_link q4 q44 (Tropic.Step.one q4) ε low (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) t))
   have q46 := Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q43 q45
   have q47 := Tropic.spot_intro q4 ({ base := 53, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h_1 => max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
                                         (hnatCast q5) * h + ε / 2 + b * dim X)) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => ε)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h_1 => Scale.res G (hnatCast q5) * h) fun h =>
                                         b * dim X) (Tropic.fork q4 5 (fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X) fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X + ε))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h_1 =>
     Tropic.Op.sub q4 (Scale.res G (hnatCast q5) * h + b * dim X + ε) (ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s))))) (Tropic.fork q4 8 (fun h => ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s)))) fun h =>
     ε / 2)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2) fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X) (Tropic.fork q4 12 (fun h_1 => (ravg fun a => Sub.dim (Hom.ker (Rig.run r k
     (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) fun h_1 => Tropic.Op.sub q4 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0)
     ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X))))) }) 1 (Tropic.Step.one q4) 53 rfl rfl
   have q48 := @Iff.mp _ (¬Tropic.Cmp q4 q44 (Tropic.Step.one q4) (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0)) (@Iff.refl _) t
   have q49 := Tropic.Mag.weak q4 ({ base := 53, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h_1 => max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
                                       (hnatCast q5) * h + ε / 2 + b * dim X)) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => ε)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h_1 => Scale.res G (hnatCast q5) * h) fun h =>
                                       b * dim X) (Tropic.fork q4 5 (fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X) fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X + ε))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h_1 =>
     Tropic.Op.sub q4 (Scale.res G (hnatCast q5) * h + b * dim X + ε) (ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s))))) (Tropic.fork q4 8 (fun h => ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s)))) fun h =>
     ε / 2)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2) fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X) (Tropic.fork q4 12 (fun h_1 => (ravg fun a => Sub.dim (Hom.ker (Rig.run r k
     (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) fun h_1 => Tropic.Op.sub q4 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0)
     ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X))))) }) q44 q44 (Tropic.Step.one q4) (Tropic.Pack.spot (Nat.pow 53 1)) q47 ε (Tropic.Pack.spot
     (Nat.pow 53 2)) q21 low (Tropic.Step.cmp_z _ _ _ _ q48) (Tropic.Mag.rootMark q4 q44)
   have q50 := Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.weak q4 _ q44 _ ε _ q21 _ _ q27 q43 q45 (@Tropic.Mag.twoMark q4 q44))
   have q51 := Tropic.checked q4 ({ base := 53, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h_1 => max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G
                                      (hnatCast q5) * h + ε / 2 + b * dim X)) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => ε)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h_1 => Scale.res G (hnatCast q5) * h) fun h => b * dim X)
                                      (Tropic.fork q4 5 (fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X) fun h_1 => Scale.res G (hnatCast q5) * h + b * dim X + ε))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h_1 => Tropic.Op.sub q4
     (Scale.res G (hnatCast q5) * h + b * dim X + ε) (ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s))))) (Tropic.fork q4 8 (fun h => ravg fun s => Sub.dim (Hom.ker (Rig.run r k (ieval T.read s)))) fun h => ε / 2))
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2) fun h_1 => Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X) (Tropic.fork q4 12 (fun h_1 => (ravg fun a => Sub.dim (Hom.ker (Rig.run r k
     (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) fun h_1 => Tropic.Op.sub q4 (max ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X)) 0)
     ((ravg fun a => Sub.dim (Hom.ker (Rig.run r k (ieval T.read a)))) - (Scale.res G (hnatCast q5) * h + ε / 2 + b * dim X))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 2)))))) 53 rfl rfl
   have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q47 q48 q46 _ q50 q51
   exact Classical.byContradiction (fun (q1 : ¬False) => Tropic.Mag.finish _ _ q52))

end OAI.NumberTheory.EllipticRank.SAM
