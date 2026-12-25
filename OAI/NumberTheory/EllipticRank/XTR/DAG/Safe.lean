-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Run
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Time
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Trim

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

open Coins Tally

variable {v} {m : ℤˢ} {mx : FitsZ G m} {n : ℕˢ} {I : NSA.Obj.{0}} [Testable I]
variable [Testable (Coins n)]
variable {a b : ℕˢ → I → I} {x : I → ℤˢ → V.Sector}
variable {y : ℕˢ → I → Coins n → ℤˢ → V.Sector}

theorem trail_bill (mn : G.Mod n) (h : v.Trail mx a b x y)
    (cx : ∀ i, v.clean (x i)) (t) (k : t ≤ n) (i) :
    ravg (fun s => v.bill (mx.add mx) (y t i s) m) ≤ₐ[H.res G.v] 0 := by
  let cap := mx.add mx
  let f t i s := v.bill cap (y t i s) m
  have ly : Legal y := h.leg
  have lf : Legal f := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_bill v J_2) (legal_auto (m + m) J_2)) (plot_proof fun i => cap))
                            (Plot.app (Plot.app (Plot.app (ly J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                            (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (legal_auto m J_2)
  refine descend_max (lf := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (Coins n) J_1)) (plot_proof fun i => ‹Testable (Coins n)›))
                                 (plot_proof fun i => instHFiniteCoins n)) (plot_proof fun i => instNonemptyElCoins n)) (Plot.app (Plot.app (lf J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
    (plot_id J_1)))) ‹Plot x_1›)) v.fine mn (f := fun t i => ravg (f t i)) ?_ ?_ t k i
  · intro j; (suffices q0 : ∀ (i : NSA.Obj.El (Coins n)), AlmostLE (Scale.res H (Scale.v G)) (f 0 j i) 0 from (by
                 set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 have q6 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Coins n)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q1 :); have q5 := (Plot.app (Plot.app (lf q1) q4)
                   (@legal_auto _ _ _ (NSA.instAllLegalEl I) j q1) :); (Plot.app q5 q3 :)
                 have q7 := @legal_fun (NSA.Obj.El (Coins n)) (fun x => Scale.R H) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Coins n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn H) (fun i =>
                   f 0 j i) q6
                 have q8 := instHFiniteCoins n
                 have q9 := instNonemptyElCoins n
                 let q10 := HDist.measure (HDist.unif (Coins n))
                 have q11 := @HMeasure.slim_of_testable _ q10 qi1
                 have q12 := @instModMassMeasure (Coins n) H (HDist.unif (Coins n))
                 have q13 := @Sums.self (Scale.R H) Scale.instFieldR (NSA.Obj.El (Coins n)) ravg (instSummatorRElReval q10) (fun i => f 0 j i) q7
                 have q14 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ H _ q11) 0 rfl
                 have q15 := @Grow.refl (Scale.R H) Scale.instFieldR Scale.instLinearOrderR (Scale.res H (Scale.v G)) 1
                 have q16 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q12 _ (@instSupportSupp (Coins n) q10)
                 have q17 := @Scale.instIsStrictOrderedRingR H
                 have q18 := @instDisplayRElRexpectOfNat _ H _ q11
                 exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Scale.res H (Scale.v G))) _ _ _ _ q13 q14 q15 q0)); intro s
    exact clean.bill (x := y 0 j s) (by rw [h.zero]; exact cx _) _ (by exact fun I_1 => Plot.app (Plot.app (Plot.app (ly I_1) (legal_auto 0 I_1)) (legal_auto j I_1)) (legal_auto s I_1)) _
  · intro j l u p hp
    have e : ravg (f (j+1) u) + ravg (fun s => f (j+1) u (flip j s)) ≤ₐ[H.res G.v]
        ravg (f j (a j u)) + ravg (f j (b j u)) := by
      (suffices q0 : ∀ (i : NSA.Obj.El (Coins n)), AlmostLE (Scale.res H (Scale.v G)) (f (j + 1) u i + f (j + 1) u (Coins.flip j i)) (f j (a j u) i + f j (b j u) i) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1
          let q4 := internalSpace Dyn
          have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Coins n)) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (j + 1) q1 :); have q6 := (Plot.app (Plot.app (lf q1) q5)
            (@legal_auto _ _ _ (NSA.instAllLegalEl I) u q1) :); (Plot.app q6 q3 :)
          let q8 := Space.witness q4
          have q9 := @legal_fun (NSA.Obj.El (Coins n)) (fun x => Scale.R H) q4 q8 (instLawElInternalSpaceDyn (Coins n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn H) (fun i => f (j + 1) u i) q7
          have q10 := instHFiniteCoins n
          have q11 := instNonemptyElCoins n
          let q12 := HDist.measure (HDist.unif (Coins n))
          have q13 := @HMeasure.slim_of_testable _ q12 qi1
          have q14 := @instModMassMeasure (Coins n) H (HDist.unif (Coins n))
          have q15 := @Sums.self (Scale.R H) Scale.instFieldR (NSA.Obj.El (Coins n)) ravg (instSummatorRElReval q12) (fun i => f (j + 1) u i) q9
          have q23 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)))
          have q27 := fun (q16 : Probe) (q17 : NSA.Obj.El q16.obj → NSA.Obj.El (Coins n)) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (j + 1) q16 :); have q20 := (Plot.app (Plot.app (lf q16) q19)
            (@legal_auto _ _ _ (NSA.instAllLegalEl I) u q16) :); have q22 := (fun (q21 : NSA.Obj.El q16.obj) => @flip._proof_1 n j (q17 q21) :); have q24 := (@legal_auto _ _ _ q23 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
            (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) j) q16 :); have q25 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.2 → Bool) q24 q18 :);
            (@Plot.app _ _ _ _ _ _ _ _ q20 (fun i => Coins.flip j (q17 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q25) :)
          have q28 := @legal_fun (NSA.Obj.El (Coins n)) (fun x => Scale.R H) q4 q8 (instLawElInternalSpaceDyn (Coins n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn H) (fun i => f (j + 1) u (Coins.flip j i)) q27
          have q29 := @Sums.self (Scale.R H) Scale.instFieldR (NSA.Obj.El (Coins n)) ravg (instSummatorRElReval q12) (fun i => f (j + 1) u (Coins.flip j i)) q28
          have q36 := fun (q30 : Probe) (q31 : NSA.Obj.El q30.obj → NSA.Obj.El (Coins n)) (q32 : Plot q31) => have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) j q30 :); have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl I)
            (a j u) q30 :); (Plot.app (Plot.app (Plot.app (lf q30) q33) q34) q32 :)
          have q37 := @legal_fun (NSA.Obj.El (Coins n)) (fun x => Scale.R H) q4 q8 (instLawElInternalSpaceDyn (Coins n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn H) (fun i => f j (a j u) i) q36
          have q38 := @Sums.self (Scale.R H) Scale.instFieldR (NSA.Obj.El (Coins n)) ravg (instSummatorRElReval q12) (fun i => f j (a j u) i) q37
          have q45 := fun (q39 : Probe) (q40 : NSA.Obj.El q39.obj → NSA.Obj.El (Coins n)) (q41 : Plot q40) => have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) j q39 :); have q43 := (@legal_auto _ _ _ (NSA.instAllLegalEl I)
            (b j u) q39 :); (Plot.app (Plot.app (Plot.app (lf q39) q42) q43) q41 :)
          have q46 := @legal_fun (NSA.Obj.El (Coins n)) (fun x => Scale.R H) q4 q8 (instLawElInternalSpaceDyn (Coins n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn H) (fun i => f j (b j u) i) q45
          have q47 := @Sums.self (Scale.R H) Scale.instFieldR (NSA.Obj.El (Coins n)) ravg (instSummatorRElReval q12) (fun i => f j (b j u) i) q46
          have q48 := @Grow.refl (Scale.R H) Scale.instFieldR Scale.instLinearOrderR (Scale.res H (Scale.v G)) 1
          have q49 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q14 _ (@instSupportSupp (Coins n) q12)
          have q50 := @Scale.instIsStrictOrderedRingR H
          have q51 := @instDisplayRElRexpectOfNat _ H _ q13
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Scale.res H (Scale.v G))) _ _ _ _ (Sums.add _ q15 q29) (Sums.add _ q38 q47) q48 q0))
      intro s
      unfold f
      rw [h.step j l, h.step j l, h.flip j l.le, h.flip j l.le, bit_flip s l]
      exact bill_round mx (h.ready ..) (h.ready ..) (choices ..)
    rw [ravg_reindex _ (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Bool)) (fun ρ => Fin ρ.1.1.2 → Bool) (fun ρ i => if ↑i = ρ.1.2 then !ρ.2 i else ρ.2 i)
                             (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
      (fixed ℕ) Transfer.Prog.empty n) j) J) ‹Plot x›)) (flip_bij j) (by exact fun I_1 => Plot.app (Plot.app (lf I_1) (legal_auto (j + 1) I_1)) (legal_auto u I_1))] at e
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := instHFiniteCoins n
     have q3 := instNonemptyElCoins n
     let q4 := ravg (f (j + 1) u)
     have q6 := @Scale.instIsStrictOrderedRingR H
     let q7 : Tropic.Kit := { K := Scale.R H, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
     let q8 := q4 - p
     let q9 := max q8 0
     let q10 := Tropic.Step.zero q7
     let q11 := Tropic.Op.sub q7 q9 q10
     let q12 : (Tropic.Basis q7) := { base := 47, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (q4 + q4 - (ravg (f j (a j u)) + ravg (f j (b j u)))) 0) fun h => Tropic.Step.one q7)
                                        (Tropic.fork q7 2 (fun h => q9) fun h => q11)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q8) fun h => p) (Tropic.fork q7 6 (fun h => q4) fun h => Tropic.Op.sub q7 q9 q8))) (Tropic.fork q7 11
       (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q10) fun h => q4 + q4) (Tropic.fork q7 10 (fun h => ravg (f j (a j u))) fun h => ravg (f j (b j u)))) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => ravg (f j (a j u)) + ravg (f j
       (b j u))) fun h => q4 + q4 - (ravg (f j (a j u)) + ravg (f j (b j u)))) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 (max (q4 + q4 - (ravg (f j (a j u)) + ravg (f j (b j u)))) 0) (q4 + q4 - (ravg (f j (a j u)) + ravg (f j
       (b j u))))) (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (ravg (f j (a j u))) p) fun h => Tropic.Op.sub q7 (ravg (f j (b j u))) p)))) }
     have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 4 q8 47 rfl rfl) _ _ (Tropic.spot_intro q7 q12 5 p 47 rfl rfl) _ _ (Tropic.spot_intro q7 q12 6 q4 47 rfl rfl) (Tropic.Op.subRow q7 q4 p)
     have q14 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) 2
     have q15 := Tropic.Lin.rzPlus _ _ _ q14 _ (@Tropic.Lin.rzTimes q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 7 _ 47 rfl rfl) q8 _ (Tropic.spot_intro q7 q12 4 q8 47 rfl rfl) q9 _
       (@Tropic.spot_intro q7 q12 2 q9 47 rfl rfl) (@Tropic.Op.subRow q7 q9 q8)) 2)
     have q16 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q11 _ (@Tropic.spot_intro q7 q12 3 q11 47 rfl rfl) q10 _ (@Tropic.spot_intro q7 q12 8 q10 47 rfl rfl) q9 _
       (@Tropic.spot_intro q7 q12 2 q9 47 rfl rfl) (@Tropic.Op.subRow q7 q9 q10))) 2
     have q17 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q4 _ (Tropic.spot_intro q7 q12 6 q4 47 rfl rfl) q4 _ (Tropic.spot_intro q7 q12 6 q4 47 rfl rfl) _ _
       (@Tropic.spot_intro q7 q12 9 _ 47 rfl rfl) rfl))
     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 14 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 13 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 0 _ 47 rfl rfl)
       (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.rzPlus q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 15 _ 47 rfl rfl) p _ (Tropic.spot_intro q7 q12 5 p 47 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 10 _ 47 rfl rfl)
       (@Tropic.Op.subRow q7 _ p)) _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 16 _ 47 rfl rfl) p _ (Tropic.spot_intro q7 q12 5 p 47 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 11 _ 47 rfl rfl) (@Tropic.Op.subRow q7 _ p)))
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 10 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 11 _ 47 rfl rfl) _ _
       (@Tropic.spot_intro q7 q12 12 _ 47 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 13 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 12 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 9 _ 47 rfl rfl)
       (@Tropic.Op.subRow q7 _ _))) _ q18
     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17) _ q19
     have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R H) q10)
     have q22 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q12 8 q10 47 rfl rfl) q21
     have q23 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 8)) q22 2
     let q26 := Tropic.Step.two q7
     have q27 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q11 _ (@Tropic.spot_intro q7 q12 3 q11 47 rfl rfl) q10 _ (Tropic.spot_intro q7 q12 8 q10 47 rfl rfl) q9 _
       (Tropic.spot_intro q7 q12 2 q9 47 rfl rfl) (@Tropic.Op.subRow q7 q9 q10)))
     have q28 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q7 q12 8 q10 47 rfl rfl) rfl
     have q43 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q7 q12 14 _ 47 rfl rfl) (@Tropic.Op.maxX q7 _ q10)
     have q45 := Tropic.spot_intro q7 q12 15 (Tropic.Op.sub q7 (ravg (f j (a j u))) p) 47 rfl rfl
     have q46 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (ravg (f j (a j u))) p)) (Tropic.Op.leSub q7 (ravg (f j (a j u))) p) (hp (a j u))
     have q47 := Tropic.spot_intro q7 q12 16 (Tropic.Op.sub q7 (ravg (f j (b j u))) p) 47 rfl rfl
     have q48 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (ravg (f j (b j u))) p)) (Tropic.Op.leSub q7 (ravg (f j (b j u))) p) (hp (b j u))
     have q49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q45 q46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q47 q48)
     have q59 := Tropic.spot_intro q7 q12 1 (Tropic.Step.one q7) 47 rfl rfl
     have q62 := Tropic.spot_intro q7 q12 0 (max (q4 + q4 - (ravg (f j (a j u)) + ravg (f j (b j u)))) 0) 47 rfl rfl
     have q63 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.res H (Scale.v G)) (Tropic.Step.one q7) (max (q4 + q4 - (ravg (f j (a j u)) + ravg (f j (b j u)))) 0)) (@Iff.refl _) e
     have q64 := Tropic.checked q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))))))) 47 rfl rfl
     have q66 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) q4 p) => have q32 := (fun (q31 : ¬Tropic.Cmp q7 (Scale.res H (Scale.v G)) (Tropic.Step.one q7) q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :);
       have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (@Tropic.Step.cmp_z q7 _ _ _ (@Iff.mp _ _ (@Iff.refl _) e)) :); have q35 := (fun (q25 : ¬Tropic.Cmp q7 q26 q9 q11) =>
       have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q12 3 q11 47 rfl rfl) q25 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 8)) q28 (Tropic.Pack.spot (Nat.pow 47 3)) q29 :);
       (Tropic.Lin.finish q7 q12 false q9 false (Tropic.Pack.spot (Nat.pow 47 2)) (Tropic.spot_intro q7 q12 2 q9 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3))
       (Tropic.Pack.spot (Nat.pow 47 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.spot (Nat.pow 47 3)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q30) 0
       (@Tropic.checked q7 q12 _ 47 rfl rfl) q33 :) :); have q37 := (fun (q24 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q9 q8)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 (Tropic.Op.maxComp q7 q8 q10 q24) :);
       have q38 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q37) :); have q39 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q7 q12 7 _ 47 rfl rfl) q38 :); have q40 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 7))) q39 2 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q20) _ (Tropic.Lin.plus _ _ _ _ _ q23 _ q40) :); have q54 := (fun (q51 : Tropic.Good q7 true true q11) =>
       have q52 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q7 q8 q10) q51 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 q52 :) :); have q56 := (fun (q5 : ¬Tropic.Promo q7 true q11 (max (q4 + q4 - (ravg (f j
       (a j u)) + ravg (f j (b j u)))) 0)) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q12 0 _ 47 rfl rfl) q5 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) q42
       (Tropic.Pack.spot (Nat.pow 47 14)) q43 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ q41 _ (Tropic.Lin.plus _ _ _ _ _ q44 _ q49) :); (Tropic.Lin.finish q7 q12 true q11 true (Tropic.Pack.spot (Nat.pow 47 3))
       (@Tropic.spot_intro q7 _ 3 q11 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 47 4)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot (Nat.pow 47 4)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 8)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.Pack.spot (Nat.pow 47 6))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 47 14)) (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.spot
       (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 16)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 11)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 8)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 0))) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16)))))) q50 1
       (@Tropic.checked q7 q12 _ 47 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 :);
       have q60 := (Tropic.Mag.weak _ _ _ _ _ _ q59 _ _ (Tropic.spot_intro q7 q12 2 q9 47 rfl rfl) (Classical.byContradiction q32) (@Tropic.Step.cmp_z q7 _ _ _ (@Iff.mp _ _ (@Iff.refl _) e)) (Tropic.Mag.rootMark q7 (Scale.res H
       (Scale.v G))) :); have q61 := (Tropic.Mag.plus _ _ _ _ q60 _ (@Tropic.Mag.plus q7 q12 _ _ (@Tropic.Mag.weak q7 q12 _ q26 q9 _ (Tropic.spot_intro q7 q12 2 q9 47 rfl rfl) q11 _ (Tropic.spot_intro q7 q12 3 q11 47 rfl rfl)
       (Classical.byContradiction q35) q33 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q12 _ q26 q11 _ (Tropic.spot_intro q7 q12 3 q11 47 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 0 _ 47 rfl rfl) q57 q58
       (@Tropic.Mag.twoMark q7 _))) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ q59 q63 (Tropic.Step.cmp_link _ q26 _ _ q57 q58) _ q61 q64 :); (Tropic.Mag.finish _ _ q65 :)
     exact Classical.byContradiction q66)

open Classical

theorem safe (mn : G.Mod n) (h : v.Trail mx a b x y)
    (cx : ∀ i, v.clean (x i)) :
    ∃ ok : ℕˢ → I → Coins n → Prop, Legal ok ∧
      (∀ t i, ravg (fun s => if ok t i s then 0 else (1 : G.R)) = 0) ∧
      ∀ t i s, ok t i s → v.clean (y (min t n) i s) := by
  have := stamp_test mn
  let cap := mx.add mx
  have ly : Legal y := h.leg
  obtain ⟨o,lo,e,r⟩ := typical (f := fun (p : HFin (n+1) ×ᵢ I) s =>
    v.bill cap (y (hval (ifst p)) (isnd p) s) m) (by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_bill v J_1) (legal_auto (m + m) J_1)) (plot_proof fun i => cap)) (Plot.app (Plot.app (Plot.app (ly J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (n + 1)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (n + 1))) I) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (n + 1))) I) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) ‹Plot x_1›)) (legal_auto m J_1))
    (fun _ _ => v.bill_nonneg cap (by (rename_i p4_1 p4_2 p4_3 p4_4; exact fun I_1 => Plot.app (Plot.app (Plot.app (ly I_1) (legal_auto (hval (ifst p4_3)) I_1)) (legal_auto (isnd p4_3) I_1)) (legal_auto p4_4 I_1))) m) v.fine
    (fun p => trail_bill mn h cx _ (by (suffices q0 : ∀ {x28 : ℕ}, ∀ {x29 : Type}, ∀ (x30 : @Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x28 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) x29), x30.1.val ≤ x28 from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           let q9 := n + 1
                                           let q12 := HFin q9
                                           have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std q1 ℕ 1) :);
                                             have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q2 i + 1)
                                             (@Transfer.Prog.models_empty q1) q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ q12 _ (fun i => Fin (q2 i + 1)) (@Transfer.Prog.models_empty q1) q11 :); have q38 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) =>
                                             have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 q13 q5 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :);
                                             have q36 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → Fin (q2 (q16.run i) + 1) × q4 (q16.run i)) (q18 : Rep q16.stage p q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                             (fixed ℕ) _ n _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q19
                                             (@Transfer.tr_std q16.stage ℕ 1) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                             (fixed ℕ) _ q9 _ (fun i => q2 (q16.run i) + 1) (@Transfer.Prog.models_empty q16.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i =>
                                             Fin (q2 (q16.run i) + 1)) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q22) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ I _ (fun i => q4 (q16.run i)) q23 (Rep.reidx q5 q16) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj q12 I) _ p _ q17 q24 q18 :);
                                             have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q12 I p) _ q25 :); have q27 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q12
                                             (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q9) (ifst p) (fun i => ⟨PUnit.unit, q2 (q16.run i) + 1⟩) (fun i => (q17 i).1) q22 q26 :);
                                             have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q9 (ifst p)) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (ifst p)) _ (fun i => (q17 i).1.val)
                                             (@Transfer.Prog.models_empty q16.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q16.run i)) q29 (Rep.reidx q3 q16) :);
                                             have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q34 := (fun (q32 : ShelfModel.Sample) => @q0 (q2 (q16.run q32)) (q4 (q16.run q32)) (q17 q32) :);
                                             (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q31 q34) :) :); (Transfer.discharge _ _ (ProdObj q12 I) _ _ q15 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                             (Type 1) Type) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q40 :)
                                           exact Transfer.doneClose _ _ q42); rename_i qc1 qc0; clear n I qc1 qc0 a b x y safe mn h cx this ly p; intro n I p); omega) _)
  refine ⟨fun t i => o (ipair (stamp n t) i), by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (lo J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
                                                   ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push
                                                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (n + 1))) I) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin
                                                   (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, Nat.lt_succ_of_le (Nat.min_le_right ρ.2 ρ.1.2)⟩) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                   (plot_id J_1)))))) ‹Plot x_1›)),fun _ _ => r _,fun t i s k =>
    (h.ready _ i s).clean_of cap (le_add_of_nonneg_right mx.nn) ?_⟩
  simpa using e _ s k

end OAI.NumberTheory.RankCircuits.XTR.Vertical
