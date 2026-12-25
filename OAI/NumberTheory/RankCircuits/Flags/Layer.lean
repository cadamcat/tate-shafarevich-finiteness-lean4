-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Piece

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Growth

namespace NSA.Piece

variable {G : Scale}

/-- Rectangular pulse on (a,b]. -/
def pulse (a b : ℝˢ) (ma : G.Mod a) (mb : G.Mod b) (y : G.R) :=
  make (fun t => if a < t ∧ t ≤ b then y else 0) (by exact fun I => plot_fun fun J r x a_1 => plot_ite (Plot.app (Plot.app (legal_and J) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 < ρ.2)
                                                       (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty a) J) a_1)))
                                                       (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                                       (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) a_1) (legal_auto b J)))) (legal_auto y J) (legal_auto 0 J)) a b ma mb
    (fun _ h => if_neg h)

set_option maxRecDepth 100000 in
theorem legal_pulse : Legal (@pulse G) := by unfold pulse; (set_option backward.isDefEq.respectTransparency false in
                                                                     let q5 := fixed ℝ
                                                                     let q7 := internalSpace Dyn
                                                                     let q24 := Space.witness q7
                                                                     have q48 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                                     have q100 := fun (q83 : Obj.El q5) (q84 : Obj.El q5) (q85 : Scale.R G) (q86 : Probe) => have q98 := (fun (q87 : Probe) (q88 : Obj.El (Arr q87.obj q86.obj))
                                                                       (q89 : Obj.El q87.obj → Obj.El q5) (q90 : Plot q89) => have q91 := (@legal_auto _ _ _ q48 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q5 Transfer.Prog.empty q83) q87 :);
                                                                       have q92 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q91 q90) :); have q93 := (@legal_auto _ _ _ (instAllLegalEl
                                                                       (fixed (Option Unit))) Transfer.Prog.empty q87 :); have q94 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q93 q90)
                                                                       (@legal_auto _ _ _ (instAllLegalEl q5) q84 q87) :); have q95 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q94 :); have q96 := (@legal_auto _ _ _
                                                                       (Scale.instAllLegalR G) q85 q87 :); (@plot_ite q87 (fun i => Scale.R G) q24 _ (fun i => q83 < q89 i ∧ q89 i ≤ q84) (fun i => instDecidableAnd) (fun i => q85) (fun i =>
                                                                       0) (Plot.app (Plot.app (legal_and q87) q92) q95) q96 (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q87) :) :);
                                                                       (@plot_fun q86 (fun i => Obj.El q5) (fun i x => Scale.R G) q7 q24 (fun i => instLawElInternalSpaceDyn q5) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                                                                          (fun i t => if q83 < t ∧ t ≤ q84 then q85 else 0) q98 :)
                                                                     have q107 := fun (q101 : Obj.El q5) (q102 : Obj.El q5) (q103 : Scale.R G) (q104 : Obj.El q5) (q105 : ¬(q101 < q104 ∧ q104 ≤ q102)) => @if_neg _ instDecidableAnd q105
                                                                       (Scale.R G) q103 0
                                                                     let q112 := Space.hom (trivialSpace Unit) (Space.hom q24 space)
                                                                     let q115 := Space.hom (trivialSpace Unit) q112
                                                                     exact fun (q1 : Probe) => have q117 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El q5) (q6 : Plot q4) => have q114 := (fun
                                                                       (q8 : Probe) (q9 : Obj.El (Arr q8.obj q2.obj)) (q10 : Obj.El q8.obj → Obj.El q5) (q11 : Plot q10) => have q111 := (fun (q12 : Probe) (q13 : Obj.El (Arr q12.obj q8.obj))
                                                                       (q14 : ∀ (j : Obj.El q12.obj), Scale.Mod G (q4 (ieval q9 (ieval q13 j)))) (q15 : Plot q14) => have q109 := (fun (q16 : Probe) (q17 : Obj.El (Arr q16.obj q12.obj))
                                                                       (q18 : ∀ (j : Obj.El q16.obj), Scale.Mod G (q10 (ieval q13 (ieval q17 j)))) (q19 : Plot q18) => have q82 := (fun (q20 : Probe) (q21 : Obj.El (Arr q20.obj q16.obj))
                                                                       (q22 : Obj.El q20.obj → Scale.R G) (q23 : Plot q22) => have q40 := (fun (q25 : Probe) (q26 : Obj.El (Arr q25.obj q20.obj)) (q27 : Obj.El q25.obj → Obj.El q5)
                                                                       (q28 : Plot q27) => have q29 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q25 :); have q30 := (Plot.app
                                                                       (@legal_ieval_const q25.obj q20.obj q26 q25) (plot_id q25) :); have q31 := (Plot.app (@legal_ieval_const q20.obj q16.obj q21 q25) q30 :); have q32 := (Plot.app
                                                                       (@legal_ieval_const q16.obj q12.obj q17 q25) q31 :); have q33 := (Plot.app (@legal_ieval_const q12.obj q8.obj q13 q25) q32 :); have q34 := (Plot.app
                                                                       (@legal_ieval_const q8.obj q2.obj q9 q25) q33 :); have q35 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q29 (Plot.app (Plot.asLegal q6 q25) q34) :);
                                                                       have q36 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q35 q28) :); have q37 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                       ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q29 q28) (Plot.app (Plot.asLegal q11 q25) q33) :); have q38 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q37 :);
                                                                       (@plot_ite q25 (fun i => Scale.R G) q24 _ (fun i => q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 (ieval q26 i))))) < q27 i ∧ q27 i ≤ q10 (ieval q13 (ieval q17
                                                                       (ieval q21 (ieval q26 i))))) (fun i => instDecidableAnd) (fun i => q22 (ieval q26 i)) (fun i => 0) (Plot.app (Plot.app (legal_and q25) q36) q38) (Plot.app
                                                                       (Plot.asLegal q23 q25) q30) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q25) :) :); have q41 := (@plot_fun q20 (fun i => Obj.El q5) (fun i x => Scale.R G) q7 q24
                                                                       (fun i => instLawElInternalSpaceDyn q5) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => if q4 (ieval q9 (ieval q13 (ieval q17
                                                                       (ieval q21 i)))) < t ∧ t ≤ q10 (ieval q13 (ieval q17 (ieval q21 i))) then q22 i else 0) q40 :);
                                                                       have q61 : (∀ (q42 : Obj.El q20.obj) (q43 : Probe), Plot fun (i : Obj.El q43.obj) (t : Obj.El q5) => if q4 (ieval q9 (ieval q13 (ieval q17
                                                                         (ieval q21 q42)))) < t ∧ t ≤ q10 (ieval q13 (ieval q17 (ieval q21 q42))) then q22 q42 else OfNat.ofNat (nat_lit 0)) := (fun (q42 : Obj.El q20.obj) =>
                                                                       let q49 := (ieval q13 (ieval q17 (ieval q21 q42)) :); (fun (q43 : Probe) => have q58 := (fun (q44 : Probe) (q45 : Obj.El (Arr q44.obj q43.obj))
                                                                       (q46 : Obj.El q44.obj → Obj.El q5) (q47 : Plot q46) => have q50 := (@legal_auto _ _ _ q48 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q5 Transfer.Prog.empty (q4
                                                                       (ieval q9 q49))) q44 :); have q51 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q50 q47) :);
                                                                       have q52 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q44 :); have q53 := (@legal_auto _ _ _ (instAllLegalEl q5) (q10 q49) q44 :);
                                                                       have q54 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q52 q47) q53 :); have q55 := (Transfer.Prog.plot_readProp _ (fun ρ =>
                                                                       ρ.1.2 ≤ ρ.2) q54 :); have q56 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (q22 q42) q44 :); (@plot_ite q44 (fun i => Scale.R G) q24 _ (fun i => q4
                                                                       (ieval q9 q49) < q46 i ∧ q46 i ≤ q10 q49) (fun i => instDecidableAnd) (fun i => q22 q42) (fun i => 0) (Plot.app (Plot.app (legal_and q44) q51) q55) q56
                                                                       (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q44) :) :); (@plot_fun q43 (fun i => Obj.El q5) (fun i x => Scale.R G) q7 q24 (fun i => instLawElInternalSpaceDyn q5)
                                                                       (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => if q4 (ieval q9 q49) < t ∧ t ≤ q10 q49 then q22 q42 else 0) q58 :) :) :);
                                                                       have q62 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_make G q20) q41) q61 (@plot_proof q20 _ q61) :); have q63 := (Plot.app
                                                                       (@legal_ieval_const q20.obj q16.obj q21 q20) (plot_id q20) :); have q64 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q20) q63 :); have q65 := (Plot.app
                                                                       (@legal_ieval_const q12.obj q8.obj q13 q20) q64 :); have q66 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q20) q65 :); have q67 := (Plot.app q62 (Plot.app
                                                                       (Plot.asLegal q6 q20) q66) :); have q68 := (Plot.app q67 (Plot.app (Plot.asLegal q11 q20) q65) :); have q70 := (fun (q69 : Obj.El q20.obj) => q14 (ieval q17
                                                                       (ieval q21 q69)) :); have q71 := (@Plot.app _ _ _ _ _ _ _ _ q68 q70 (@plot_proof q20 _ q70) :); have q73 := (fun (q72 : Obj.El q20.obj) => q18 (ieval q21 q72) :);
                                                                       have q74 := (@Plot.app _ _ _ _ _ _ _ _ q71 q73 (@plot_proof q20 _ q73) :); have q80 := (fun (q75 : Obj.El q20.obj) => fun (q76 : Obj.El q5) (q77 : ¬(q4 (ieval q9
                                                                       (ieval q13 (ieval q17 (ieval q21 q75)))) < q76 ∧ q76 ≤ q10 (ieval q13 (ieval q17 (ieval q21 q75))))) => @if_neg _ instDecidableAnd q77 (Scale.R G) (q22 q75) 0 :);
                                                                       (@Plot.app _ _ _ _ _ _ _ _ q74 q80 (@plot_proof q20 _ q80) :) :); (@plot_fun q16 (fun i => Scale.R G) (fun i x => Piece G) q24 space (fun i =>
                                                                       Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => instLawSpace) (fun i y => make (fun t => if q4 (ieval q9 (ieval q13 (ieval q17 i))) < t ∧ t ≤ q10 (ieval q13
                                                                       (ieval q17 i)) then y else 0) (q100 (q4 (ieval q9 (ieval q13 (ieval q17 i)))) (q10 (ieval q13 (ieval q17 i))) y) (q4 (ieval q9 (ieval q13 (ieval q17 i)))) (q10
                                                                       (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i) (q107 (q4 (ieval q9 (ieval q13 (ieval q17 i)))) (q10 (ieval q13 (ieval q17 i))) y)) q82 :) :); (@plot_fun q12
                                                                       (fun i => Scale.Mod G (q10 (ieval q13 i))) (fun i x => Scale.R G → Piece G) (trivialSpace Unit) (Space.hom q24 space) (fun i => instLawTrivialSpaceUnit (Scale.Mod G (q10
                                                                       (ieval q13 i)))) (fun i x => instLawForallHom) (fun i mb y => make (fun t => if q4 (ieval q9 (ieval q13 i)) < t ∧ t ≤ q10 (ieval q13 i) then y else 0) (q100 (q4
                                                                       (ieval q9 (ieval q13 i))) (q10 (ieval q13 i)) y) (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i)) (q14 i) mb (q107 (q4 (ieval q9 (ieval q13 i))) (q10
                                                                       (ieval q13 i)) y)) q109 :) :); (@plot_fun q8 (fun i => Scale.Mod G (q4 (ieval q9 i))) (fun i x => Scale.Mod G (q10 i) → Scale.R G → Piece G) (trivialSpace Unit) q112
                                                                       (fun i => instLawTrivialSpaceUnit (Scale.Mod G (q4 (ieval q9 i)))) (fun i x => instLawForallHom) (fun i ma mb y => make (fun t => if q4
                                                                       (ieval q9 i) < t ∧ t ≤ q10 i then y else 0) (q100 (q4 (ieval q9 i)) (q10 i) y) (q4 (ieval q9 i)) (q10 i) ma mb (q107 (q4 (ieval q9 i)) (q10 i) y)) q111 :) :);
                                                                       (@plot_fun q2 (fun i => Obj.El q5) (fun i x => Scale.Mod G (q4 i) → Scale.Mod G x → Scale.R G → Piece G) q7 q115 (fun i => instLawElInternalSpaceDyn q5) (fun i x =>
                                                                       instLawForallHom) (fun i b ma mb y => make (fun t => if q4 i < t ∧ t ≤ b then y else 0) (q100 (q4 i) b y) (q4 i) b ma mb (q107 (q4 i) b y)) q114 :) :);
                                                                       (@plot_fun q1 (fun i => Obj.El q5) (fun i x => (b : Obj.El q5) → Scale.Mod G x → Scale.Mod G b → Scale.R G → Piece G) q7 (Space.hom q7 q115) (fun i =>
                                                                          instLawElInternalSpaceDyn q5) (fun i x => instLawForallHom) (fun i a b ma mb y => make (fun t => if a < t ∧ t ≤ b then y else 0) (q100 a b y) a b ma mb
                                                                          (q107 a b y)) q117 :))

theorem pulse_val (a b ma mb) (y : G.R) (t) :
    pulse a b ma mb y t = if a < t ∧ t ≤ b then y else 0 := rfl

open Tally in
theorem integral_pulse (a b ma mb) (y : G.R) :
    (pulse a b ma mb y).integral = max (G.res b - G.res a) 0 * y := by
  rw [integral_eq ma mb (show (pulse a b ma mb y).On a b from fun _ h => if_neg h),
    ← Scale.reval_line_const ma mb y]
  (suffices q0 : ∀ i ∈ HMeasure.supp (Scale.line G a b ma mb), (pulse a b ma mb y).val i = y from (by
      set_option backward.isDefEq.respectTransparency false in
      have q5 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El (fixed ℝ)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@instAllLegal G) (pulse a b ma mb y) q1 :); (Plot.app (Plot.app (@legal_val G q1) q4) q3 :)
      have q6 := @legal_fun (Obj.El (fixed ℝ)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (fixed ℝ)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
        (pulse a b ma mb y).val i) q5
      let q7 := Scale.line G a b ma mb
      have q8 := Scale.instModMassLine ma mb
      let q9 : ((Obj.El (fixed ℝ) → Scale.R G) → Scale.R G) := reval q7
      have q10 := Scale.instSlimSupportLine ma mb
      have q11 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El (fixed ℝ)) q9 (instSummatorRElReval q7) (fun i => (pulse a b ma mb y).val i) q6
      have q15 := fun (q12 : Probe) (q13 : Obj.El q12.obj → Obj.El (fixed ℝ)) (q14 : Plot q13) => @legal_auto _ _ _ (Scale.instAllLegalR G) y q12
      have q16 := @legal_fun (Obj.El (fixed ℝ)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (fixed ℝ)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => y) q15
      have q17 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El (fixed ℝ)) q9 (instSummatorRElReval q7) (fun i => y) q16
      have q18 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q10 q8 _ (@instSupportSupp (fixed ℝ) q7)
      have q19 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.along _ _ _ _ _ Eq false (Attains.instAscendEq q9 false) _ _ _ _ q11 q17 True.intro q0))
  intro t ht; exact if_pos (Scale.line_supp ht)

theorem eq_zero_of_not_mod (F : Piece G) (t) (h : ¬ G.Mod t) : F t = 0 :=
  let ⟨_,_,s⟩ := F.support
  s _ (by (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1 qi2
           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
           let q5 := Tropic.Step.two q4
           let q7 := Tropic.Step.one q4
           have q9 := fun (q6 : Tropic.Good q4 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
           let q11 := Tropic.Op.sub q4 t (-qi1)
           let q12 := Tropic.Op.sub q4 t qi1
           let q13 := Tropic.Step.zero q4
           let q14 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => qi1) (Tropic.fork q4 1 (fun h => t) fun h => q12)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q7) fun h => -qi1)
             (Tropic.fork q4 5 (fun h => q13) fun h => q11)) }
           have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 6 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q14 4 (-qi1) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 t 15 rfl rfl) (Tropic.Op.subRow q4 t (-qi1))
           have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q14 0 qi1 15 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 t 15 rfl rfl) (Tropic.Op.subRow q4 t qi1)
           have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
           have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) qi1 _ (@Tropic.spot_intro q4 _ 0 qi1 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 15 rfl rfl)
             (@Tropic.Op.negRow q4 qi1)) _ q17
           have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q13)
           have q20 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q4 q14 5 q13 15 rfl rfl) q19
           have q21 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q18) (Tropic.Pack.spot (Nat.pow 15 5)) q20
           have q41 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) t q7) (Iff.refl (¬Scale.Mod G t)) h
           have q43 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
           have q51 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 1))) 15 rfl rfl
           have q63 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q14 5 q13 15 rfl rfl) q19
           have q64 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q14 _ q12 _ q18) (Tropic.Pack.spot (Nat.pow 15 5)) q63
           have q72 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
           have q74 := fun (q1 : ¬¬(-qi1 < t ∧ t ≤ qi1)) => have q26 := (fun (q24 : ¬(-qi1 < t ∧ t ≤ qi1)) => q1 (Iff.mpr (Iff.refl (¬(-qi1 < t ∧ t ≤ qi1))) q24) :); have q27 := (@Iff.mp _ (Tropic.Good q4 true true q12)
             (Tropic.Op.leSub q4 t qi1) (And.right (Classical.byContradiction q26)) :); have q28 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q4 q14 2 q12 15 rfl rfl) q27 :); have q32 := (fun
             (q30 : Tropic.Good q4 true true q11) => Iff.mp (Tropic.Op.ltNot q4 (-qi1) t) (And.left (Classical.byContradiction q26)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 t _) q30) :); have q34 := (fun (q10 : ¬Tropic.Promo q4 true q11 qi1) =>
             have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 qi1 15 rfl rfl) q10 :); have q23 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q22 2 :);
             have q29 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q28 :); (Tropic.Lin.finish q4 q14 true q11 true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro q4 _ 6 q11 15 rfl rfl)
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))
             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus
             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.times
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q29) 0 (@Tropic.checked q4 q14 _ 15 rfl rfl) q32 :) :);
             have q35 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34) :); have q39 := (fun (q36 : Tropic.Good q4 false false q11) => have q37 := (@Iff.mpr _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 t (-qi1))
             (Tropic.Step.of_zero _ _ true q36) :); (Iff.mp (Tropic.Op.ltNot q4 (-qi1) t) (And.left (Classical.byContradiction q26)) q37 :) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 qi1 15 rfl rfl) _ _
             (Tropic.spot_intro q4 q14 3 q7 15 rfl rfl) qi2 (Tropic.Step.cmp_link _ q5 _ _ q35 q39) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q45 := (fun (q2 : Tropic.Cmp q4 q5 t qi1) => have q42 := (Tropic.Mag.weak _ _ _ _ _ _
             (Tropic.spot_intro q4 q14 1 t 15 rfl rfl) _ _ (Tropic.spot_intro q4 q14 0 qi1 15 rfl rfl) q2 (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _
             (Tropic.spot_intro q4 q14 3 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 t 15 rfl rfl) q41 q9 _ (Tropic.Mag.plus _ _ _ _ q40 _ q42) q43 :); (Tropic.Mag.finish _ _ q44 :) :);
             have q47 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q14 0 qi1 15 rfl rfl) q45 :); have q53 := (fun (q46 : ¬Tropic.Cmp q4 q5 t q12) => have q48 := (Tropic.Lin.ofSmall _ _ false _ false _ _
             (Tropic.spot_intro q4 q14 2 q12 15 rfl rfl) q46 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q47 (Tropic.Pack.spot (Nat.pow 15 2)) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _
             (@Tropic.Lin.ofZero q4 q14 _ t _ (@Tropic.Lin.rzNeg q4 q14 _ q16)) _ q49 :); (Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q4 q14 1 t 15 rfl rfl) _ q50 0 q51 (Tropic.Step.cmp_z _ _ _ _ q41) :) :);
             have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 t 15 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q12 15 rfl rfl) (Classical.byContradiction q53) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.rootMark q4 q5) :);
             have q60 := (fun (q58 : ¬Tropic.Good q4 true false q11) => Iff.mp (Tropic.Op.ltNot q4 (-qi1) t) (And.left (Classical.byContradiction q26)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 t (-qi1)) (@Tropic.Step.sign_cover q4 q11 q58)) :);
             have q61 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q14 6 q11 15 rfl rfl) (Classical.byContradiction q60) :); have q67 := (fun (q65 : Tropic.Good q4 true false q12) => Tropic.Step.cmp_link _ _ _ _
             (Classical.byContradiction q53) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Step.sign_zero _ _ q65 q27) :); have q69 := (fun (q55 : ¬Tropic.Cmp q4 q5 q12 qi1) => have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _
             (Tropic.spot_intro q4 q14 0 qi1 15 rfl rfl) q55 :); have q57 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q56 2 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q57 (Tropic.Pack.spot
             (Nat.pow 15 6)) q61 :); (Tropic.Lin.finish q4 q14 true q12 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q4 q14 2 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
             (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot
             (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2) (Tropic.Pack.spot
             (Nat.pow 15 6)))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q62) 0 (@Tropic.checked q4 q14 _ 15 rfl rfl) q67 :) :); have q70 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) (Tropic.Step.cmp_z _ _ _ _ q41) :);
             have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q14 0 qi1 15 rfl rfl) (Classical.byContradiction q69) q70 (Tropic.Mag.rootMark q4 q5) :);
             have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 qi1 15 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 t 15 rfl rfl) q45 (Tropic.Step.cmp_link _ q5 _ _ q35 q39) _ (Tropic.Mag.plus _ _ _ _ q54 _ q71) q72 :);
             (Tropic.Mag.finish _ _ q73 :)
           exact Classical.byContradiction q74))

variable {F H : Piece G}

open HMeasure Tally in
set_option maxHeartbeats 4000000 in
theorem integral_ale {s : G.R}
    (h : ∀ t, F t ≤ H t ∨ (F t ≤ₐ[s] H t ∧ t ≼ₐ[s.val] 1)) :
    F.integral ≤ₐ[s] H.integral := by
  obtain ⟨b,mb,sF,sH⟩ := common F H
  let μ := G.line (-b) b mb.neg mb
  rcases em (∀ t ∈ supp μ, F t ≤ H t) with z|z
  · have : F.integral ≤ H.integral := by
      rw [integral_eq mb.neg mb sF,integral_eq mb.neg mb sH]
      (suffices q0 : ∀ i ∈ supp (Scale.line G (-b) b (Scale.Mod.neg mb) mb), F.val i ≤ H.val i from (by
          set_option backward.isDefEq.respectTransparency false in
          have q5 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El (fixed ℝ)) (q3 : Plot q2) => have q4 := (Plot.app (@legal_val G q1) (@legal_auto _ _ _ (@instAllLegal G) F q1) :); (Plot.app q4 q3 :)
          have q6 := @legal_fun (Obj.El (fixed ℝ)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (fixed ℝ)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => F.val i) q5
          have q7 := Scale.Mod.neg mb
          let q8 := Scale.line G (-b) b q7 mb
          have q9 := Scale.instModMassLine q7 mb
          let q10 : ((Obj.El (fixed ℝ) → Scale.R G) → Scale.R G) := reval q8
          have q11 := Scale.instSlimSupportLine q7 mb
          have q12 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El (fixed ℝ)) q10 (instSummatorRElReval q8) (fun i => F.val i) q6
          have q17 := fun (q13 : Probe) (q14 : Obj.El q13.obj → Obj.El (fixed ℝ)) (q15 : Plot q14) => have q16 := (Plot.app (@legal_val G q13) (@legal_auto _ _ _ (@instAllLegal G) H q13) :); (Plot.app q16 q15 :)
          have q18 := @legal_fun (Obj.El (fixed ℝ)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (fixed ℝ)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => H.val i) q17
          have q19 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El (fixed ℝ)) q10 (instSummatorRElReval q8) (fun i => H.val i) q18
          have q20 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q9 _ (@instSupportSupp (fixed ℝ) q8)
          have q21 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.along _ _ _ _ _ LE.le false (Attains.instAscendLe q10 false) _ _ _ _ q12 q19 True.intro q0)); exact z
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := integral F
     let q3 := integral H
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := @max (Obj.El (fixed ℝ)) _ (Scale.R.val (q2 - q3)) (@Scale.R.val G 0)
     let q7 := Scale.R.val q2 - Scale.R.val q3
     let q8 := Tropic.Op.sub q5 q6 q7
     let q9 := Tropic.Step.zero q5
     let q10 := Tropic.Op.sub q5 q6 q9
     let q11 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q7) (Tropic.fork q5 2 (fun h => q6) (Tropic.fork q5 3 (fun h => q10) fun h => q9)) }
     have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q6 11 rfl rfl) (Tropic.Op.subRow q5 q6 q7)
     have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q6 11 rfl rfl) (Tropic.Op.subRow q5 q6 q9)
     have q14 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q13)
     have q15 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q9)
     have q16 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q11 4 q9 11 rfl rfl) q15
     have q17 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q14) (Tropic.Pack.spot (Nat.pow 11 4)) q16
     have q18 := Tropic.Op.leSub q5 (Scale.R.val q2) (Scale.R.val q3)
     have q19 := @Iff.mp _ (Tropic.Good q5 true true q7) q18 (Iff.mp (@RTrop.le G q2 q3) this)
     have q20 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q11 1 q7 11 rfl rfl) q19
     let q25 := Tropic.Step.one q5
     have q29 := fun (q27 : Tropic.Good q5 false false q25) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q27)
     have q30 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q5 q11 4 q9 11 rfl rfl) rfl
     have q34 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
     have q47 := fun (q1 : ¬AlmostLE s q2 q3) => have q24 := (fun (q23 : ¬Grow s 1 (max (q2 - q3) 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q26 := (@Iff.mp _ (Tropic.Cmp q5 (Scale.R.val s) q25 q6) (@RTrop.grow G s _ _)
       (Classical.byContradiction q24) :); have q36 := (fun (q22 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q6 q10) => have q31 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 3 q10 11 rfl rfl) q22 :);
       have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q30 (Tropic.Pack.spot (Nat.pow 11 3)) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q13)) _ q32 :);
       (Tropic.Lin.finish q5 q11 false q6 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q11 2 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
       (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) q33 0 q34 (Tropic.Step.cmp_link _ _ _ _ q26 q29) :) :);
       have q38 := (fun (q21 : ¬Tropic.Good q5 false false q8) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) (Tropic.Step.cmp_link _ _ _ _ q26 q29) (Tropic.Op.maxComp q5 q7 q9 q21) :);
       have q39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q38) :); have q40 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q11 0 q8 11 rfl rfl) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 1))) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q40 :); have q45 := (fun (q42 : Tropic.Good q5 true true q10) => have q43 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q5 q7 q9) q42 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) (Tropic.Step.cmp_link _ _ _ _ q26 q29) q43 :) :);
       (Tropic.Lin.finish q5 q11 true q10 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))
          (Tropic.Lin.plus _ _ _ _ _ q17 _ q41) 0 (@Tropic.checked q5 q11 _ 11 rfl rfl) q45 :)
     exact Classical.byContradiction q47)
  push Not at z
  obtain ⟨x,hx,px⟩ := z
  have : Testable (SupportObj μ) := SlimSupport.test
  have : Nonempty (SupportObj μ) := ⟨isub x (HFinset.mem_pred.mpr hx)⟩
  obtain ⟨i,mx⟩ := Legal.exists_max (f := fun i : SupportObj μ => F (ival i) - H (ival i))
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (legal_val J) (legal_auto F J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ =>
          ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred (supp μ))) J) a)))) (Plot.app (Plot.app (legal_val J) (legal_auto H J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred (supp μ))) J) a))))
  let w := ival i
  let d := F w - H w
  have m (t) (ht : t ∈ supp μ) : F t - H t ≤ d := by
    simpa only [ival_isub] using mx (isub t (HFinset.mem_pred.mpr ht))
  have p : 0 < d := (sub_pos.mpr px).trans_le (m x hx)
  have t : d ≺ₐ[s] 1 := by unfold d at *; (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := F.val w - H.val w
                                           let q3 := Scale.R.val (F.val w) - Scale.R.val (H.val w)
                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                           let q6 := Scale.R.val q2
                                           let q7 := @max (Obj.El (fixed ℝ)) _ q6 (@Scale.R.val G 0)
                                           let q8 := Tropic.Step.one q5
                                           have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q7 q3) fun h => q3) (Tropic.fork q5 2 (fun h => q7) fun h => q8) }) 0
                                             (Tropic.Op.sub q5 q7 q3) 7 rfl rfl
                                           have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q7 q3) fun h => q3) (Tropic.fork q5 2 (fun h => q7) fun h =>
                                             q8) }) 1 q3 7 rfl rfl
                                           have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q7 q3) fun h => q3) (Tropic.fork q5 2 (fun h => q7) fun h =>
                                             q8) }) 2 q7 7 rfl rfl
                                           have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q5 q7 q3)
                                           have q13 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                           have q18 := fun (q16 : F.val w ≤ H.val w) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) (@Iff.mp _ _
                                             (@RTrop.lt G _ q2) p) (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ _) (@Iff.mp _ _ (@RTrop.le G _ _) q16))
                                           have q20 := fun (q15 : Tropic.Cmp q5 (Scale.R.val s) q8 q7) => Iff.mp (@Iff.refl _) (And.left (Tropic.Op.orElim _ _ (h w) q18)) (@Iff.mpr _ _ (@RTrop.grow G s _ _) q15)
                                           have q23 := fun (q21 : Tropic.Good q5 false false q3) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3)
                                             (@Iff.mp _ _ (@RTrop.lt G _ q2) p) (Tropic.Step.of_zero q5 q3 true q21)
                                           have q32 := Tropic.Lin.ofGood _ _ true q3 false _ _ q9 (Tropic.Op.maxX q5 q3 (Tropic.Step.zero q5))
                                           have q35 := fun (q1 : ¬Much s q2 1) => have q26 := (fun (q25 : ¬Grow s 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q27 := (@Iff.mp _ (Tropic.Cmp q5 (Scale.R.val s) q8 q3)
                                             (@RTrop.grow G s 1 q2) (Classical.byContradiction q26) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 q8 7 rfl rfl) _ _ q10 q27 (Tropic.Step.cmp_z _ _ _ _ q20)
                                             (Tropic.Mag.rootMark q5 (Scale.R.val s)) :); have q31 := (fun (q14 : Tropic.Promo q5 true q3 q7) => have q24 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _
                                             (Tropic.Step.promo_cmp _ _ _ _ q14) q23 :); have q29 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.weak q5 _ _ _ q3 _ q10 q7 _ q11 (Tropic.Step.promo_cmp _ _ _ _ q14) q23
                                             (@Tropic.Mag.twoMark q5 _)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q5 _ 3 q8 7 rfl rfl) q20 q24 _ q29 (@Tropic.checked q5 _ _ 7 rfl rfl) :);
                                             (Tropic.Mag.finish _ _ q30 :) :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q11 q31) (Tropic.Pack.spot
                                             (Nat.pow 7 0)) q32 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q7 q3) fun h => q3) (Tropic.fork q5 2 (fun h => q7) fun h =>
                                                                       q8) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q33) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (@Iff.mp _ _
                                             (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) (@Iff.mp _ _ (@RTrop.lt G _ q2) p)) :)
                                           exact Classical.byContradiction q35)
  let B := d.sqrt⁻¹
  have sp := d.sqrt_props
  have g : (1 : G.R) ≺ₐ[s] B := by unfold B; (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @Scale.instIsStrictOrderedRingR G
                                              let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
                                              let q4 := Tropic.Step.zero q3
                                              let q5 := Scale.R.sqrt d ^ 2
                                              let q6 : (Tropic.Basis q3) := { base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max d 0) d) fun h => d) (Tropic.fork q3 2 (fun h => max d 0)
                                                                                (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (max d 0) q4) fun h => q4))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 q5 (max d 0)) fun h =>
                                                q5) (Tropic.fork q3 7 (fun h => Tropic.Step.one q3) (Tropic.fork q3 8 (fun h => Scale.R.sqrt d) fun h => (Scale.R.sqrt d)⁻¹))) }
                                              have q7 := Tropic.spot_intro q3 q6 0 (Tropic.Op.sub q3 (max d 0) d) 19 rfl rfl
                                              have q8 := Tropic.Lin.radd _ _ _ _ q7 _ _ (Tropic.spot_intro q3 q6 1 d 19 rfl rfl) _ _ (Tropic.spot_intro q3 q6 2 (max d 0) 19 rfl rfl) (Tropic.Op.subRow q3 (max d 0) d)
                                              have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 q6 3 _ 19 rfl rfl) _ _ (Tropic.spot_intro q3 q6 4 q4 19 rfl rfl) _ _ (Tropic.spot_intro q3 q6 2 (max d 0) 19 rfl rfl)
                                                (Tropic.Op.subRow q3 (max d 0) q4)
                                              have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                              have q11 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) q4)
                                              have q12 := Tropic.Lin.ofGood _ _ _ d _ _ _ (Tropic.spot_intro q3 q6 4 q4 19 rfl rfl) q11
                                              have q13 := Tropic.Lin.ofZero _ _ true d _ q10
                                              have q14 := Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q12
                                              have q15 := Tropic.Lin.ofGood _ _ true d false _ _ q7 (Tropic.Op.maxX q3 d q4)
                                              let q17 := Tropic.Step.two q3
                                              have q18 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q3 q6 _ q8 _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 5 _ 19 rfl rfl) _ _ (Tropic.spot_intro q3 q6 2
                                                (max d 0) 19 rfl rfl) q5 _ (Tropic.spot_intro q3 q6 6 q5 19 rfl rfl) (@Tropic.Op.subRow q3 q5 _)))
                                              have q20 := Tropic.spot_intro q3 q6 7 (Tropic.Step.one q3) 19 rfl rfl
                                              have q23 := fun (q21 : Tropic.Good q3 false false d) => @Iff.mp (0 < d) (¬Tropic.Good q3 true true d) (Tropic.Op.ltNot q3 q4 d) p (Tropic.Step.of_zero q3 d true q21)
                                              have q24 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q20)
                                              have q25 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ s _ q24) 3
                                              have q26 := Tropic.spot_intro q3 q6 8 (Scale.R.sqrt d) 19 rfl rfl
                                              have q27 := Tropic.spot_intro q3 q6 9 ((Scale.R.sqrt d)⁻¹) 19 rfl rfl
                                              have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 5 _ 19 rfl rfl) _ _ (Tropic.spot_intro q3 q6 2
                                                (max d 0) 19 rfl rfl) q5 _ (Tropic.spot_intro q3 q6 6 q5 19 rfl rfl) (@Tropic.Op.subRow q3 q5 _)))
                                              have q32 := Tropic.Lin.ofZero _ _ true d _ q30
                                              have q34 := Tropic.spot_intro q3 q6 5 (Tropic.Op.sub q3 q5 (max d 0)) 19 rfl rfl
                                              have q35 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q5 _) (@And.right _ _ sp))
                                              have q36 := Tropic.Lin.ofGood q3 q6 true d false (Tropic.Op.sub q3 q5 (max d 0)) (Tropic.Pack.spot (Nat.pow 19 5)) q34 q35
                                              have q37 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q15 (Tropic.Pack.spot (Nat.pow 19 5)) q36
                                              have q38 := @Iff.mp (0 < d) (¬Tropic.Good q3 true true d) (Tropic.Op.ltNot q3 q4 d) p
                                              have q40 := fun (q29 : ¬Tropic.Cmp q3 q17 d q5) => have q31 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q6 6 q5 19 rfl rfl) q29 :);
                                                have q33 := (Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q31 :);
                                                (Tropic.Lin.finish q3 q6 true d true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q3 q6 1 d 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q37) 0
                                                   (@Tropic.checked q3 q6 _ 19 rfl rfl) q38 :)
                                              have q42 := fun (q28 : Tropic.Good q3 false false (Scale.R.sqrt d)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q23 (@Iff.mpr _ _
                                                (@Tropic.Step.pow_zero_link q3 _ q5 1 rfl) q28)
                                              have q43 := Tropic.Mag.ofUnit _ _ s _ (Tropic.Mag.ofInv _ _ _ _ q26 _ _ q27 rfl q42)
                                              have q44 := Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.times _ _ _ _ q43 2)
                                              have q49 := fun (q47 : Tropic.Good q3 false false (Scale.R.sqrt d)⁻¹) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q23 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q3 _ q5 1 rfl)
                                                (@Iff.mp _ _ (@Tropic.Step.inv_good q3 _ _ rfl _ _) q47))
                                              have q51 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q23
                                              have q59 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q5 _) (@And.right _ _ sp))
                                              have q61 := Tropic.Lin.ofGood q3 q6 true q5 true (Tropic.Op.sub q3 q5 (max d 0)) (Tropic.Pack.spot (Nat.pow 19 5)) q34 q59
                                              have q64 := Tropic.Step.pow_even q3 (Scale.R.sqrt d) q5 1 rfl
                                              have q66 := fun (q63 : Tropic.Good q3 true true q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q23 (Tropic.Step.sign_zero _ _ q64 q63)
                                              have q73 := Tropic.checked q3 q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                                (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                                                (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) 1))) 19 rfl rfl
                                              have q75 := fun (q1 : ¬Much s 1 (Scale.R.sqrt d)⁻¹) => have q46 := (fun (q45 : ¬Tropic.Cmp q3 s (Scale.R.sqrt d)⁻¹ (Tropic.Step.one q3)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q45) :);
                                                have q50 := (Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ q20 (Classical.byContradiction q46) q49 (Tropic.Mag.rootMark q3 s) :); have q56 := (fun (q19 : Tropic.Cmp q3 q17 q5 d) =>
                                                have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q6 6 q5 19 rfl rfl) _ _ (Tropic.spot_intro q3 q6 1 d 19 rfl rfl) q19 q51 (Tropic.Mag.twoMark q3 s) :);
                                                have q53 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q6 s _ (@Tropic.Mag.negUnit q3 q6 _ (@Tropic.Mag.ofPow q3 q6 _ _ q26 q5 _
                                                (Tropic.spot_intro q3 q6 6 q5 19 rfl rfl) 2 rfl q42))) _ q52 :); have q54 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q50 2) _ q53 :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro q3 q6 1 d 19 rfl rfl) _ _ q20 (@Iff.mp _ _ (@Iff.refl _) t) q23 _ (Tropic.Mag.plus _ _ _ _ q44 _ q54) (@Tropic.checked q3 q6 _ 19 rfl rfl) :);
                                                (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q6 1 d 19 rfl rfl) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ _ q18
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q57 :); have q68 := (fun (q16 : ¬Tropic.Cmp q3 q17 q5 (Tropic.Op.sub q3 (max d 0) d)) =>
                                                have q60 := (Tropic.Lin.ofSmall _ _ true _ true _ _ q7 q16 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q60 (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 19 5))) q61 :); (Tropic.Lin.finish q3 q6 true q5 true (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro q3 q6 6 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q62) 0
                                                (@Tropic.checked q3 q6 _ 19 rfl rfl) q66 :) :); have q69 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q68) q51 :); have q70 := (Tropic.Step.of_zero _ (Tropic.Op.sub q3
                                                (max d 0) q4) true (Tropic.Op.maxComp q3 d q4 q69) :); have q71 := (Tropic.Lin.ofGood _ _ _ d _ _ _ (@Tropic.spot_intro q3 q6 3 _ 19 rfl rfl) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.spot (Nat.pow 19 0)) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q71 :);
                                                (Tropic.Lin.finish q3 q6 true d true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q3 q6 1 d 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q72) 0 q73 q38 :)
                                              exact Classical.byContradiction q75)
  have n : 0 ≤ B := by unfold B; (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @Scale.instIsStrictOrderedRingR G
                                  have q3 := Tropic.Step.inv_good ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }) (Scale.R.sqrt d) ((Scale.R.sqrt d)⁻¹) rfl true false
                                  have q4 := fun (q1 : ¬0 ≤ (Scale.R.sqrt d)⁻¹) => q1 (Iff.mpr q3 (@And.left _ _ sp))
                                  exact Classical.byContradiction q4)
  have v : B*d ≺ₐ[s] 1 := by unfold B; (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := (Scale.R.sqrt d)⁻¹ * d
                                        have q4 := @Scale.instIsStrictOrderedRingR G
                                        let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                        let q6 := Tropic.Step.zero q5
                                        have q8 := fun (q3 : Tropic.Good q5 false false d) => @Iff.mp (0 < d) (¬Tropic.Good q5 true true d) (Tropic.Op.ltNot q5 q6 d) p (Tropic.Step.of_zero q5 d true q3)
                                        let q11 := Tropic.Step.one q5
                                        have q13 := @Iff.mp _ (¬Tropic.Cmp q5 s q11 d) (Iff.refl (¬Grow s 1 d)) t
                                        have q14 := Tropic.Step.inv_good q5 (Scale.R.sqrt d) ((Scale.R.sqrt d)⁻¹) rfl false false
                                        let q18 := Scale.R.sqrt d ^ 2
                                        let q19 := max d 0
                                        let q20 := Tropic.Op.sub q5 q19 d
                                        let q21 := Tropic.Op.sub q5 q18 q19
                                        let q22 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => d) fun h => q11) (Tropic.fork q5 2 (fun h => Scale.R.sqrt d) fun h =>
                                                                           (Scale.R.sqrt d)⁻¹)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q2) fun h => q18) (Tropic.fork q5 6 (fun h => q20) (Tropic.fork q5 7 (fun h => q19) fun h =>
                                          q21))) }
                                        have q23 := Tropic.spot_intro q5 q22 2 (Scale.R.sqrt d) 23 rfl rfl
                                        have q24 := Tropic.spot_intro q5 q22 3 ((Scale.R.sqrt d)⁻¹) 23 rfl rfl
                                        let q31 := Tropic.Step.two q5
                                        have q32 := Tropic.Lin.radd q5 q22 q20 (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q5 q22 6 q20 23 rfl rfl) d (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro q5 q22 0 d 23 rfl rfl) q19
                                          (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q5 q22 7 q19 23 rfl rfl) (Tropic.Op.subRow q5 q19 d)
                                        have q33 := Tropic.Lin.rzNeg q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) q32
                                        have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q22 8 q21 23 rfl rfl) _ _ (Tropic.spot_intro q5 q22 7 q19 23 rfl rfl) _ _ (Tropic.spot_intro q5 q22 5 q18 23 rfl rfl)
                                          (Tropic.Op.subRow q5 q18 q19)
                                        have q35 := Tropic.Lin.rzPlus _ _ _ q33 _ (Tropic.Lin.rzNeg _ _ _ q34)
                                        have q37 := Tropic.Lin.ofZero _ _ true d _ q35
                                        have q39 := Tropic.Lin.ofGood _ _ true d false _ _ (Tropic.spot_intro q5 q22 6 q20 23 rfl rfl) (Tropic.Op.maxX q5 d q6)
                                        have q40 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q18 q19) (@And.right _ _ sp))
                                        have q41 := Tropic.Lin.ofGood q5 q22 true d false q21 (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q5 q22 8 q21 23 rfl rfl) q40
                                        have q42 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) q39 (Tropic.Pack.spot (Nat.pow 23 8)) q41
                                        have q43 := @Iff.mp (0 < d) (¬Tropic.Good q5 true true d) (Tropic.Op.ltNot q5 q6 d) p
                                        have q45 := fun (q30 : ¬Tropic.Cmp q5 q31 d q18) => have q36 := (Tropic.Lin.ofSmall q5 q22 true d true q18 (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q5 q22 5 q18 23 rfl rfl) q30 :);
                                          have q38 := (Tropic.Lin.plus _ _ _ _ _ q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q36 :);
                                          (Tropic.Lin.finish q5 q22 true d true (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro q5 q22 0 d 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q42) 0 (@Tropic.checked q5 q22 _ 23 rfl rfl) q43 :)
                                        have q46 := Tropic.Mag.weak q5 q22 s q31 d (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro q5 q22 0 d 23 rfl rfl) q18 (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q5 q22 5 q18 23 rfl rfl)
                                          (Classical.byContradiction q45) q8 (Tropic.Mag.twoMark q5 s)
                                        have q51 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3)))) 2) (Tropic.Pack.times
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) 2))) (Tropic.Pack.plus
                                          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                          (Tropic.Pack.spot (Nat.pow 23 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 23 0)))))))) 23 rfl rfl
                                        have q53 := fun (q1 : ¬Much s q2 1) => have q12 := (fun (q10 : ¬Tropic.Cmp q5 s q11 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q17 := (fun (q9 : Tropic.Good q5 false false
                                          (Scale.R.sqrt d)) => have q15 := (Tropic.Step.prod_left q5 ((Scale.R.sqrt d)⁻¹) d q2 (@Eq.refl (Scale.R G) q2) (Iff.mpr q14 q9) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12)
                                          (Tropic.Step.cmp_z _ _ _ _ q13) q15 :) :); have q25 := (Tropic.Mag.ofInv _ _ _ _ q23 _ _ q24 (@Eq.refl (Scale.R G) ((Scale.R.sqrt d)⁻¹)) q17 :); have q26 := (Tropic.Mag.ofUnit _ _ s _
                                          (Tropic.Mag.negUnit _ _ _ q25) :); have q27 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 s _ (@Tropic.Mag.ofMul q5 q22 _ _ q24 d _ (@Tropic.spot_intro q5 q22 0 d 23 rfl rfl) q2 _
                                          (@Tropic.spot_intro q5 q22 4 q2 23 (@Eq.refl (Scale.R G) q2) rfl) (@Eq.refl (Scale.R G) q2) (@Tropic.Step.cmp_link q5 s q11 q2 (Classical.byContradiction q12)
                                          (Tropic.Step.cmp_z _ _ _ _ q13)))) 2 :); have q28 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q26 2) _ q27 :); have q29 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ s _
                                          (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 _ 23 rfl rfl))) _ q28 :); have q47 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 s _ (@Tropic.Mag.ofPow q5 q22 _ _ q23 q18 _
                                          (@Tropic.spot_intro q5 q22 5 q18 23 rfl rfl) 2 rfl q17)) _ q46 :); have q48 := (Tropic.Mag.weak q5 q22 s s q11 (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q5 q22 1 q11 23 rfl rfl) q2
                                          (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q5 q22 4 q2 23 rfl rfl) (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rootMark q5 s) :);
                                          have q49 := (Tropic.Mag.times q5 q22 s (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) q48 2 :); have q50 := (Tropic.Mag.plus _ _ _ _ q29 _
                                          (Tropic.Mag.plus _ _ _ _ q49 _ q47) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 d 23 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q11 23 rfl rfl) q13 q8 _ q50 q51 :);
                                          (Tropic.Mag.finish _ _ q52 :)
                                        exact Classical.byContradiction q53)
  let c := min b B.val
  have mc : G.Mod c := mb.min B.mod
  let K := pulse (-c) c mc.neg mc d
  have cb : c ≤ b := min_le_left ..
  have sK : K.On (-b) b := fun x hx => if_neg (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                   let q4 := Tropic.Op.sub q3 x b
                                                   let q5 := Tropic.Op.sub q3 x (-c)
                                                   let q6 : (Tropic.Basis q3) := { base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 x c) fun h => c) (Tropic.fork q3 2 (fun h => x)
                                                                                     (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 c b) fun h => b))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => q4) (Tropic.fork q3 6 (fun h => -c) fun h =>
                                                     Tropic.Step.zero q3)) (Tropic.fork q3 8 (fun h => q5) (Tropic.fork q3 9 (fun h => -b) fun h => Tropic.Op.sub q3 x (-b)))) }
                                                   have q7 := Tropic.spot_intro q3 q6 3 (Tropic.Op.sub q3 c b) 19 rfl rfl
                                                   have q8 := Tropic.Lin.radd _ _ _ _ q7 _ _ (Tropic.spot_intro q3 q6 4 b 19 rfl rfl) _ _ (Tropic.spot_intro q3 q6 1 c 19 rfl rfl) (Tropic.Op.subRow q3 c b)
                                                   have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q6 5 q4 19 rfl rfl) _ _ (Tropic.spot_intro q3 q6 4 b 19 rfl rfl) _ _ (Tropic.spot_intro q3 q6 2 x 19 rfl rfl)
                                                     (Tropic.Op.subRow q3 x b)
                                                   have q10 := Tropic.Lin.rzPlus _ _ _ q8 _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                   have q11 := Tropic.spot_intro q3 q6 0 (Tropic.Op.sub q3 x c) 19 rfl rfl
                                                   have q12 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro q3 q6 1 c 19 rfl rfl) _ _ (Tropic.spot_intro q3 q6 2 x 19 rfl rfl) (Tropic.Op.subRow q3 x c)
                                                   have q13 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q10)
                                                   have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 c b)) (Tropic.Op.leSub q3 c b) cb
                                                   have q22 := Tropic.spot_intro q3 q6 7 (Tropic.Step.zero q3) 19 rfl rfl
                                                   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q6 6 (-c) 19 rfl rfl) _ _ (Tropic.spot_intro q3 q6 1 c 19 rfl rfl) _ _ q22 (Tropic.Op.negRow q3 c)
                                                   have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 q5 _ (Tropic.spot_intro q3 q6 8 q5 19 rfl rfl) _ _ (Tropic.spot_intro q3 q6 6
                                                     (-c) 19 rfl rfl) x _ (Tropic.spot_intro q3 q6 2 x 19 rfl rfl) (@Tropic.Op.subRow q3 x _)))
                                                   have q25 := Tropic.spot_intro q3 q6 10 (Tropic.Op.sub q3 x (-b)) 19 rfl rfl
                                                   have q26 := Tropic.Lin.radd _ _ _ _ q25 _ _ (Tropic.spot_intro q3 q6 9 (-b) 19 rfl rfl) _ _ (Tropic.spot_intro q3 q6 2 x 19 rfl rfl) (Tropic.Op.subRow q3 x (-b))
                                                   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 9 _ 19 rfl rfl) b _ (Tropic.spot_intro q3 q6 4 b 19 rfl rfl) _ _ q22
                                                     (@Tropic.Op.negRow q3 b))) _ q26
                                                   have q28 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q27)
                                                   have q41 := fun (q1 : ¬¬(-c < x ∧ x ≤ c)) => have q15 := (fun (q14 : ¬(-c < x ∧ x ≤ c)) => q1 (Iff.mpr (Iff.refl (¬(-c < x ∧ x ≤ c))) q14) :); have q16 := (@Iff.mp _
                                                     (Tropic.Good q3 true true (Tropic.Op.sub q3 x c)) (Tropic.Op.leSub q3 x c) (And.right (Classical.byContradiction q15)) :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q11 q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q7 q17) :);
                                                     have q33 := (fun (q31 : Tropic.Good q3 true true q5) => Iff.mp (Tropic.Op.ltNot q3 (-c) x) (And.left (Classical.byContradiction q15)) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 x _) q31) :);
                                                     have q35 := (fun (q21 : ¬Tropic.Promo q3 true q5 (Tropic.Op.sub q3 x (-b))) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))
                                                     (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q7 q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q25 q21) :); have q30 := (Tropic.Lin.plus _ _ _ _ _
                                                     (Tropic.Lin.ofZero _ _ true q5 _ q28) _ q29 :); (Tropic.Lin.finish q3 q6 true q5 true (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q3 q6 8 q5 19 rfl rfl) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 19 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 19 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 19 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) q30 0
                                                     (@Tropic.checked q3 q6 _ 19 rfl rfl) q33 :) :); have q37 := (fun (q20 : Tropic.Op.le q3 x (-b)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q35) (@Iff.mp _ _
                                                     (@Tropic.Op.leSub q3 x _) q20) :); have q39 := (fun (q19 : Tropic.Good q3 true true q4) => have q38 := (And.intro (Iff.mpr (Tropic.Op.ltNot q3 (-b) x) q37) (@Iff.mpr _ _
                                                     (@Tropic.Op.leSub q3 x b) q19) :); (Iff.mp (Iff.refl (¬(-b < x ∧ x ≤ b))) hx q38 :) :);
                                                     (Tropic.Lin.finish q3 q6 true q4 true (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.spot_intro _ _ 5 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q3 q6 _ 19 rfl rfl) q39 :)
                                                   exact Classical.byContradiction q41))
  have e : K.integral ≺ₐ[s] 1 := by
    rw [integral_pulse,Scale.res_neg]
    have : G.res c ≤ B := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                              let q4 := Scale.R.val (Scale.res G c)
                              let q5 := Tropic.Op.sub q3 q4 (Scale.R.val B)
                              let q6 := Tropic.Op.sub q3 c (Scale.R.val B)
                              let q7 := c - q4
                              let q8 := Tropic.Step.one q3
                              let q9 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => Scale.R.val B) fun h => q4)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => q6)
                                fun h => c) (Tropic.fork q3 5 (fun h => q7) fun h => q8)) }
                              have q10 := Tropic.spot_intro q3 q9 1 (Scale.R.val B) 13 rfl rfl
                              have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q9 3 q6 13 rfl rfl) _ _ q10 _ _ (Tropic.spot_intro q3 q9 4 c 13 rfl rfl) (Tropic.Op.subRow q3 c (Scale.R.val B))
                              have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q9 5 q7 13 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q9 4 c 13 rfl rfl) (Tropic.Op.subRow q3 c q4)
                              have q13 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzNeg _ _ _ q12)
                              have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q9 0 q5 13 rfl rfl) _ _ q10 _ _ (Tropic.spot_intro q3 q9 2 q4 13 rfl rfl) (Tropic.Op.subRow q3 q4 (Scale.R.val B))
                              have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q13
                              have q16 := @min_le_right (Obj.El (fixed ℝ)) instLinearOrderHy b (Scale.R.val B)
                              have q17 := @Iff.mp _ (Tropic.Good q3 true true q6) (Tropic.Op.leSub q3 c (Scale.R.val B)) q16
                              have q18 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q3 q9 3 q6 13 rfl rfl) q17
                              have q32 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q8 q7) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx G c) mc)
                              have q44 := fun (q1 : ¬Scale.res G c ≤ B) => have q22 := (fun (q20 : Tropic.Good q3 false false q5) => have q21 := (@Iff.mpr _ (Tropic.Good q3 true true q5) (Tropic.Op.leSub q3 q4 (Scale.R.val B))
                                (Tropic.Step.of_zero _ _ true q20) :); (q1 (Iff.mpr (@RTrop.le G (Scale.res G c) B) q21) :) :); have q28 := (fun (q25 : q4 = Scale.R.val B) => have q26 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
                                (@Tropic.Op.eqSub q3 q4 _) q25) :); have q27 := (@Iff.mpr _ (Tropic.Good q3 true true q5) (Tropic.Op.leSub q3 q4 (Scale.R.val B)) q26 :); (q1 (Iff.mpr (@RTrop.le G (Scale.res G c) B) q27) :) :);
                                have q29 := (Tropic.Op.impApp _ _ (@Scale.R.gap G (Scale.res G c) B) (Iff.mpr (Iff.refl (¬q4 = Scale.R.val B)) q28) :); have q31 := (fun (q24 : ¬Tropic.Cmp q3 (Scale.v G) q8 q5) => @Iff.mp _ (¬¬Grow
                                (Scale.v G) 1 (q4 - Scale.R.val B)) (@Iff.refl _) q29 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q33 := (Tropic.Mag.weak q3 q9 (Scale.v G) (Scale.v G) q8 (Tropic.Pack.spot (Nat.pow 13 6))
                                (Tropic.spot_intro q3 q9 6 q8 13 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q3 q9 0 q5 13 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.rootMark q3
                                (Scale.v G)) :); have q36 := (fun (q19 : Tropic.Promo q3 false q5 q7) => have q23 := (Tropic.Step.cmp_link _ (Tropic.Step.two q3) _ _ (Tropic.Step.promo_cmp _ _ _ _ q19) q22 :);
                                have q34 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ (Tropic.spot_intro q3 q9 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q9 5 q7 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q19) q22
                                (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q9 5 q7 13 rfl rfl) _ _ (Tropic.spot_intro q3 q9 6 q8 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                (@Tropic.Op.impApp _ _ (@Scale.res_approx G c) mc)) q23 _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) (@Tropic.checked q3 q9 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :);
                                have q37 := (Tropic.Lin.ofNotPromo q3 q9 q5 false q7 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q3 q9 5 q7 13 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 13 3))) q18 (Tropic.Pack.spot (Nat.pow 13 5)) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q15) _ q38 :); have q42 := (fun
                                (q40 : Tropic.Good q3 true true q5) => have q41 := (Iff.mpr (@RTrop.le G (Scale.res G c) B) (@Iff.mpr _ _ (Tropic.Op.leSub q3 q4 (Scale.R.val B)) q40) :); (q1 q41 :) :);
                                (Tropic.Lin.finish q3 q9 true q5 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                   (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.spot (Nat.pow 13 5)))) q39 0
                                   (@Tropic.checked q3 q9 _ 13 rfl rfl) q42 :)
                              exact Classical.byContradiction q44)
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.res G c
     let q3 := q2 - -q2
     let q4 := max q3 0
     let q5 := q4 * d
     have q7 := @Scale.instIsStrictOrderedRingR G
     let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
     let q9 := Tropic.Step.two q8
     let q10 := Tropic.Step.zero q8
     let q11 := Tropic.Op.sub q8 q4 q10
     let q12 := Tropic.Step.one q8
     let q13 := Tropic.Op.sub q8 q2 B
     let q14 : (Tropic.Basis q8) := { base := 27, env := Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => B * d) (Tropic.fork q8 1 (fun h => q12) fun h => q4)) (Tropic.fork q8 3 (fun h => d) (Tropic.fork q8 4 (fun h => q5)
                                        fun h => B))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q11) (Tropic.fork q8 7 (fun h => -q2) fun h => q2)) (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => q10) fun h => q3) (Tropic.fork q8 11
       (fun h => Tropic.Op.sub q8 q4 q3) fun h => q13))) }
     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 7 (-q2) 27 rfl rfl) _ _ (Tropic.spot_intro q8 q14 8 q2 27 rfl rfl) _ _ (Tropic.spot_intro q8 q14 9 q10 27 rfl rfl) (Tropic.Op.negRow q8 q2)
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 10 q3 27 rfl rfl) _ _ (Tropic.spot_intro q8 q14 7 (-q2) 27 rfl rfl) _ _ (Tropic.spot_intro q8 q14 8 q2 27 rfl rfl) (Tropic.Op.subRow q8 q2 (-q2))
     have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 q11 _ (@Tropic.spot_intro q8 q14 6 q11 27 rfl rfl) q10 _ (Tropic.spot_intro q8 q14 9 q10 27 rfl rfl) q4 _
       (@Tropic.spot_intro q8 q14 2 q4 27 rfl rfl) (@Tropic.Op.subRow q8 q4 q10))) _ (@Tropic.Lin.rzTimes q8 q14 _ (@Tropic.Lin.radd q8 q14 q13 _ (@Tropic.spot_intro q8 q14 12 q13 27 rfl rfl) B _
       (@Tropic.spot_intro q8 q14 5 B 27 rfl rfl) q2 _ (Tropic.spot_intro q8 q14 8 q2 27 rfl rfl) (@Tropic.Op.subRow q8 q2 B)) 2)
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q14 _ _ (@Tropic.spot_intro q8 q14 11 _ 27 rfl rfl) q3 _ (Tropic.spot_intro q8 q14 10 q3 27 rfl rfl) q4 _ (@Tropic.spot_intro q8 q14 2 q4 27 rfl rfl)
       (@Tropic.Op.subRow q8 q4 q3)) _ q18
     have q20 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
     have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q10)
     have q22 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q14 9 q10 27 rfl rfl) q21
     have q23 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q22 2
     have q26 := Tropic.Lin.ofZero _ _ false q4 _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 q11 _ (@Tropic.spot_intro q8 q14 6 q11 27 rfl rfl) q10 _ (Tropic.spot_intro q8 q14 9 q10 27 rfl rfl) q4 _
       (Tropic.spot_intro q8 q14 2 q4 27 rfl rfl) (@Tropic.Op.subRow q8 q4 q10)))
     have q27 := Tropic.Lin.ofGood _ _ false q4 false _ _ (Tropic.spot_intro q8 q14 9 q10 27 rfl rfl) rfl
     have q33 := @Iff.mp _ (¬Tropic.Cmp q8 s q12 (B * d)) (Iff.refl (¬Grow s 1 (B * d))) v
     have q44 := @Iff.mp _ (Tropic.Good q8 true true q13) (Tropic.Op.leSub q8 q2 B) this
     have q45 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q14 12 q13 27 rfl rfl) q44
     have q46 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q45 2
     have q59 := fun (q57 : Tropic.Good q8 false false d) => @Iff.mp (0 < d) (¬Tropic.Good q8 true true d) (Tropic.Op.ltNot q8 q10 d) p (Tropic.Step.of_zero q8 d true q57)
     have q64 := Tropic.checked q8 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))))) 27 rfl rfl
     have q66 := fun (q1 : ¬Much s q5 1) => have q32 := (fun (q31 : ¬Tropic.Cmp q8 s q12 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q35 := (fun (q30 : Tropic.Good q8 false false q4) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Step.prod_left q8 q4 d q5 rfl q30) :); have q37 := (fun (q25 : ¬Tropic.Cmp q8 q9 q4 q11) => have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q8 q14 6 q11 27 rfl rfl) q25 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q27 (Tropic.Pack.spot (Nat.pow 27 6)) q28 :); (Tropic.Lin.finish q8 q14 false q4 false (Tropic.Pack.spot
       (Nat.pow 27 2)) (Tropic.spot_intro q8 q14 2 q4 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0 (@Tropic.checked q8 q14 _ 27 rfl rfl) q35 :) :); have q39 := (fun
       (q24 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q4 q3)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 (Tropic.Op.maxComp q8 q3 q10 q24) :); have q40 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q8 q14 11 _ 27 rfl rfl) q40 :); have q52 := (fun (q49 : Tropic.Good q8 true true q11) => have q50 := (Tropic.Step.sign_zero _ q11
       (Tropic.Op.maxY q8 q3 q10) q49 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 q50 :) :); have q54 := (fun (q6 : ¬Tropic.Cmp q8 q9 q11 B) => have q42 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q8 q14 5 B 27 rfl rfl) q6 :); have q43 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q42 2 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 11))) q41 _ (Tropic.Lin.plus _ _ _ _ _ q43 _ q46) :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) _ q47 :); (Tropic.Lin.finish q8 q14 true q11 true (Tropic.Pack.spot (Nat.pow 27 6))
       (@Tropic.spot_intro q8 _ 6 q11 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12))
       (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) 2)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) 2)))) q48 0 (@Tropic.checked q8 q14 _ 27 rfl rfl) q52 :) :);
       have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 :); have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q55 :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q8 q14 1 q12 27 rfl rfl) _ _ (Tropic.spot_intro q8 q14 4 q5 27 rfl rfl) (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.rootMark q8 s) :); have q61 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q8 q14 s _ (@Tropic.Mag.ofMul q8 q14 q4 _ (Tropic.spot_intro q8 q14 2 q4 27 rfl rfl) d _ (@Tropic.spot_intro q8 q14 3 d 27 rfl rfl) q5 _ (@Tropic.spot_intro q8 q14 4 q5 27 rfl rfl) rfl
       (@Tropic.Step.cmp_link q8 s q12 q5 (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33)))) _ q60 :); have q62 := (Tropic.Mag.ofUnit _ _ s _ (@Tropic.Mag.negUnit q8 q14 _ (@Tropic.Mag.ofMul q8 q14 B _
       (Tropic.spot_intro q8 q14 5 B 27 rfl rfl) d _ (@Tropic.spot_intro q8 q14 3 d 27 rfl rfl) _ _ (@Tropic.spot_intro q8 q14 0 _ 27 rfl rfl) rfl (Tropic.Step.prod_nz q8 B d (B * d) rfl q56 q59))) :);
       have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.plus q8 q14 s _ (@Tropic.Mag.weak q8 q14 s q9 q4 _ (Tropic.spot_intro q8 q14 2 q4 27 rfl rfl) q11 _ (Tropic.spot_intro q8 q14 6 q11 27 rfl rfl)
       (Classical.byContradiction q37) q35 (@Tropic.Mag.twoMark q8 s)) _ (@Tropic.Mag.weak q8 q14 s q9 q11 _ (Tropic.spot_intro q8 q14 6 q11 27 rfl rfl) B _ (Tropic.spot_intro q8 q14 5 B 27 rfl rfl) (Classical.byContradiction q54) q55
       (@Tropic.Mag.twoMark q8 s))) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q14 0 (B * d) 27 rfl rfl) _ _ (Tropic.spot_intro q8 q14 1 q12 27 rfl rfl) q33 (Tropic.Step.prod_nz q8 B d (B * d) rfl q56 q59) _
       (Tropic.Mag.plus _ _ _ _ q61 _ q63) q64 :); (Tropic.Mag.finish _ _ q65 :)
     exact Classical.byContradiction q66)
  have l : F.integral ≤ H.integral + K.integral := by
    rw [integral_eq mb.neg mb sF,integral_eq mb.neg mb sH,integral_eq mb.neg mb sK]
    (suffices q0 : ∀ i ∈ supp (Scale.line G (-b) b (Scale.Mod.neg mb) mb), F.val i ≤ H.val i + K.val i from (by
        set_option backward.isDefEq.respectTransparency false in
        let q3 := fixed ℝ
        have q6 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@legal_val G q1) (@legal_auto _ _ _ (@instAllLegal G) F q1) :); (Plot.app q5 q4 :)
        let q7 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q8 := @legal_fun (Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q7 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => F.val i) q6
        have q9 := Scale.Mod.neg mb
        let q10 := Scale.line G (-b) b q9 mb
        have q11 := Scale.instModMassLine q9 mb
        let q12 : ((Obj.El q3 → Scale.R G) → Scale.R G) := reval q10
        have q13 := Scale.instSlimSupportLine q9 mb
        have q14 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El q3) q12 (instSummatorRElReval q10) (fun i => F.val i) q8
        have q19 := fun (q15 : Probe) (q16 : Obj.El q15.obj → Obj.El q3) (q17 : Plot q16) => have q18 := (Plot.app (@legal_val G q15) (@legal_auto _ _ _ (@instAllLegal G) H q15) :); (Plot.app q18 q17 :)
        have q20 := @legal_fun (Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q7 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => H.val i) q19
        have q21 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El q3) q12 (instSummatorRElReval q10) (fun i => H.val i) q20
        have q26 := fun (q22 : Probe) (q23 : Obj.El q22.obj → Obj.El q3) (q24 : Plot q23) => have q25 := (Plot.app (@legal_val G q22) (@legal_auto _ _ _ (@instAllLegal G) K q22) :); (Plot.app q25 q24 :)
        have q27 := @legal_fun (Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q7 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => K.val i) q26
        have q28 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El q3) q12 (instSummatorRElReval q10) (fun i => K.val i) q27
        have q29 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q11 _ (@instSupportSupp q3 q10)
        have q30 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.along _ _ _ _ _ LE.le false (Attains.instAscendLe q12 false) _ _ _ _ q14 (Sums.add _ q21 q28) True.intro q0))
    intro y hy
    rw [pulse_val]
    split
    · exact (sub_le_iff_le_add'.mp (m y hy))
    · rename_i z
      unfold c at z
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
       let q4 := -min b (Scale.R.val B)
       let q5 := Tropic.Op.sub q3 y q4
       let q6 := Tropic.Step.one q3
       let q7 := @Tropic.Op.sub q3 (Scale.R.val (F.val y)) (@HAdd.hAdd (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val (H.val y)) (@Scale.R.val G 0))
       let q8 := Tropic.Op.sub q3 y (min b (Scale.R.val B))
       let q9 := Tropic.Op.sub q3 y (-b)
       let q10 := @Tropic.Basis.mk q3 19 (@Tropic.fork q3 8 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Scale.R.val B) (min b (Scale.R.val B))) fun h => min b (Scale.R.val B)) (Tropic.fork q3 2
         (fun h => Scale.R.val B) fun h => q4)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Tropic.Step.zero q3) fun h => q5) (Tropic.fork q3 6 (fun h => y) (Tropic.fork q3 7 (fun h => q6) fun h => Scale.R.val (H.val y)))))
         (@Tropic.fork q3 13 (@Tropic.fork q3 10 (@Tropic.fork q3 9 (fun (x45 : ℕ) => @HAdd.hAdd (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val (H.val y)) (@Scale.R.val G 0)) (fun h => q7)) (Tropic.fork q3 11
         (fun h => Scale.R.val (F.val y)) (Tropic.fork q3 12 (fun h => Tropic.Op.sub q3 (Scale.R.val (F.val y)) (Scale.R.val (H.val y))) fun h => Tropic.Op.sub q3 y b))) (Tropic.fork q3 15 (Tropic.fork q3 14 (fun h => b) fun h =>
         Tropic.Op.sub q3 b (min b (Scale.R.val B))) (Tropic.fork q3 16 (fun h => q8) (Tropic.fork q3 17 (fun h => -b) fun h => q9)))))
       have q11 := Tropic.spot_intro q3 q10 1 (min b (Scale.R.val B)) 19 rfl rfl
       have q12 := Tropic.spot_intro q3 q10 4 (Tropic.Step.zero q3) 19 rfl rfl
       have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q10 3 q4 19 rfl rfl) _ _ q11 _ _ q12 (Tropic.Op.negRow q3 (min b (Scale.R.val B)))
       have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q10 5 q5 19 rfl rfl) _ _ (Tropic.spot_intro q3 q10 3 q4 19 rfl rfl) _ _ (Tropic.spot_intro q3 q10 6 y 19 rfl rfl) (Tropic.Op.subRow q3 y q4)
       have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
       have q16 := Tropic.spot_intro q3 q10 0 (Tropic.Op.sub q3 (Scale.R.val B) (min b (Scale.R.val B))) 19 rfl rfl
       have q17 := Tropic.spot_intro q3 q10 2 (Scale.R.val B) 19 rfl rfl
       have q18 := Tropic.Op.subRow q3 (Scale.R.val B) (min b (Scale.R.val B))
       have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q11 _ _ q17 q18) _ q15
       have q20 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
       have q21 := Tropic.Lin.ofGood _ _ _ (Scale.R.val B) _ _ _ q12 q20
       have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Scale.R.val B) _ q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q21
       have q26 := fun (q24 : Tropic.Cmp q3 (Scale.R.val s) (Scale.R.val B) q6) => Iff.mp (Iff.refl (¬Grow s B 1)) g (@Iff.mpr _ _ (@RTrop.grow G s B _) q24)
       have q27 := Tropic.Step.cmp_link q3 (Scale.v G) (Scale.R.val B) q6 (@Scale.R.mod G B) (Tropic.Step.cmp_z _ _ _ _ q26)
       have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q10 _ (@Tropic.Lin.radd q3 q10 q7 _ (Tropic.spot_intro q3 q10 10 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q10 9 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q10 11 _ 19 rfl rfl)
         (@Tropic.Op.subRow q3 _ _))) _ (@Tropic.Lin.radd q3 q10 _ _ (@Tropic.spot_intro q3 q10 12 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q10 8 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q10 11 _ 19 rfl rfl) (@Tropic.Op.subRow q3 _ _))
       have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q10 _ (@Tropic.Lin.radd q3 q10 _ _ (@Tropic.spot_intro q3 q10 8 _ 19 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q3 q10 9 _ 19 rfl rfl) rfl)) _ q30
       have q32 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
       have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q10 17 (-b) 19 rfl rfl) _ _ (Tropic.spot_intro q3 q10 14 b 19 rfl rfl) _ _ q12 (Tropic.Op.negRow q3 b)
       have q50 := Tropic.Lin.rzPlus _ _ _ q49 _ (@Tropic.Lin.rzNeg q3 q10 _ (@Tropic.Lin.radd q3 q10 q9 _ (Tropic.spot_intro q3 q10 18 q9 19 rfl rfl) _ _ (Tropic.spot_intro q3 q10 17 (-b) 19 rfl rfl) y _
         (Tropic.spot_intro q3 q10 6 y 19 rfl rfl) (@Tropic.Op.subRow q3 y _)))
       have q51 := Tropic.Lin.rzPlus _ _ _ q50 _ (@Tropic.Lin.rzPlus q3 q10 _ (@Tropic.Lin.radd q3 q10 _ _ (@Tropic.spot_intro q3 q10 15 _ 19 rfl rfl) _ _ q11 b _ (Tropic.spot_intro q3 q10 14 b 19 rfl rfl) (@Tropic.Op.subRow q3 b _)) _ q15)
       have q52 := Tropic.spot_intro q3 q10 15 (Tropic.Op.sub q3 b (min b (Scale.R.val B))) 19 rfl rfl
       have q56 := Tropic.spot_intro q3 q10 13 (Tropic.Op.sub q3 y b) 19 rfl rfl
       have q57 := Tropic.Lin.radd _ _ _ _ q56 _ _ (Tropic.spot_intro q3 q10 14 b 19 rfl rfl) _ _ (Tropic.spot_intro q3 q10 6 y 19 rfl rfl) (Tropic.Op.subRow q3 y b)
       have q58 := Tropic.Lin.radd _ _ _ _ q52 _ _ q11 _ _ (Tropic.spot_intro q3 q10 14 b 19 rfl rfl) (Tropic.Op.subRow q3 b (min b (Scale.R.val B)))
       have q59 := Tropic.Lin.rzPlus _ _ _ q58 _ (@Tropic.Lin.rzNeg q3 q10 _ (@Tropic.Lin.radd q3 q10 q8 _ (Tropic.spot_intro q3 q10 16 q8 19 rfl rfl) _ _ q11 y _ (Tropic.spot_intro q3 q10 6 y 19 rfl rfl) (@Tropic.Op.subRow q3 y _)))
       have q60 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q57 _ q59)
       have q61 := @Scale.line_supp _ _ _ (Scale.Mod.neg mb) mb _ hy
       have q62 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 y b)) (Tropic.Op.leSub q3 y b) (And.right q61)
       have q76 := fun (q74 : Tropic.Good q3 true true q9) => Iff.mp (Tropic.Op.ltNot q3 (-b) y) (And.left q61) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 y _) q74)
       have q78 := fun (q48 : Tropic.Good q3 false false (Tropic.Op.sub q3 b (min b (Scale.R.val B)))) => have q53 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q52 (Tropic.Step.of_zero _ _ true q48) :);
         have q63 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q52 (Tropic.Step.of_zero _ _ true q48) :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q56 q62)
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) q63 :); have q66 := (fun (q55 : ¬Tropic.Good q3 true true q8) => Tropic.Lin.finish q3 q10 true q8 true (Tropic.Pack.spot (Nat.pow 19 16))
         (Tropic.spot_intro q3 q10 16 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))) (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q64) 0 (@Tropic.checked q3 q10 _ 19 rfl rfl) q55 :); have q67 := (@Iff.mpr _ (Tropic.Good q3 true true q8)
         (Tropic.Op.leSub q3 y (min b (Scale.R.val B))) (Classical.byContradiction q66) :); have q69 := (fun (q54 : ¬Tropic.Op.le q3 y q4) => have q68 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 q4 y) q54) q67 :); (Iff.mp
         (@Iff.refl _) z q68 :) :); have q70 := (@Iff.mp _ (Tropic.Good q3 true true q5) (Tropic.Op.leSub q3 y q4) (Classical.byContradiction q69) :); have q71 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
         (Tropic.spot_intro q3 q10 5 q5 19 rfl rfl) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q71 :);
         have q73 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q51) _ q72 :); (Tropic.Lin.finish q3 q10 true q9 true (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.spot_intro q3 q10 18 q9 19 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot
                                                                                                   (Nat.pow 19 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 19 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                   (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))))
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) q73 0
                                                                                                   (@Tropic.checked q3 q10 _ 19 rfl rfl) q76 :)
       have q79 := Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q3 b (Scale.R.val B) q78)
       have q80 := Tropic.Lin.ofGood _ _ _ (Scale.R.val B) _ _ _ q16 q79
       have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q11 _ _ q17 q18) _ (@Tropic.Lin.rzNeg q3 q10 _ (@Tropic.Lin.radd q3 q10 q8 _ (Tropic.spot_intro q3 q10 16 q8 19 rfl rfl) _ _ q11 y _
         (Tropic.spot_intro q3 q10 6 y 19 rfl rfl) (@Tropic.Op.subRow q3 y _)))
       have q96 := @Iff.mp _ (Tropic.Good q3 true false (Scale.R.val B)) (@RTrop.le G 0 B) n
       have q98 := fun (q95 : Tropic.Good q3 true true (Scale.R.val B)) => Tropic.Step.cmp_z _ _ _ _ q26 (Tropic.Step.sign_zero _ _ q96 q95)
       have q110 := fun (q1 : ¬F.val y ≤ H.val y + 0) => have q37 := (fun (q35 : Tropic.Good q3 true true q7) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q35)) :); have q39 := (fun
         (q29 : ¬Tropic.Promo q3 true q7 (Tropic.Op.sub q3 (Scale.R.val (F.val y)) (Scale.R.val (H.val y)))) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q12 q32)
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (@Tropic.Lin.ofNotPromo q3 q10 q7 _ _ _ (@Tropic.spot_intro q3 q10 12 _ 19 rfl rfl) q29) :); have q34 := (Tropic.Lin.plus _ _ _ _ _
         (Tropic.Lin.ofZero _ _ true q7 _ q31) _ q33 :); (Tropic.Lin.finish q3 q10 true q7 true (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.spot_intro q3 q10 10 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 8)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) q34 0 (@Tropic.checked q3 q10 _ 19 rfl rfl) q37 :) :);
         have q41 := (fun (q28 : F.val y ≤ H.val y) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q39) (@Iff.mp _ _ (@Tropic.Op.leSub q3 _ _) (@Iff.mp _ _ (@RTrop.le G _ _) q28)) :); have q46 := (fun
         (q23 : Tropic.Promo q3 false (Scale.R.val B) y) => have q42 := (Tropic.Step.cmp_link _ (Tropic.Step.two q3) _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) (Tropic.Step.cmp_z _ _ _ _ q26) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q3 q10 6 y 19 rfl rfl) _ _ (Tropic.spot_intro q3 q10 7 q6 19 rfl rfl) (And.right (Tropic.Op.orElim _ _ (h y) q41)) q42 (Tropic.Mag.rootMark q3 (Scale.R.val s)) :); have q44 := (Tropic.Mag.weak _ _ _
         (Tropic.Step.two q3) _ _ q17 _ _ (Tropic.spot_intro q3 q10 6 y 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q23) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q3 (Scale.R.val s)) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q3 q10 7 q6 19 rfl rfl) _ _ q17 q26 q27 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) (@Tropic.checked q3 q10 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q3 q10 6 y 19 rfl rfl) q46 :); have q90 := (fun (q85 : Tropic.Promo q3 true (Scale.R.val B) y) => have q86 := (Tropic.Step.cmp_link _ (Tropic.Step.two q3) _ _ (Tropic.Step.promo_cmp _ _ _ _ q85)
         (Tropic.Step.cmp_z _ _ _ _ q26) :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q10 6 y 19 rfl rfl) _ _ (Tropic.spot_intro q3 q10 7 q6 19 rfl rfl) (And.right (Tropic.Op.orElim _ _ (h y) q41)) q86
         (Tropic.Mag.rootMark q3 (Scale.R.val s)) :); have q88 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q17 _ _ (Tropic.spot_intro q3 q10 6 y 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q85) (Tropic.Step.cmp_z _ _ _ _ q26)
         (Tropic.Mag.twoMark q3 (Scale.R.val s)) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q10 7 q6 19 rfl rfl) _ _ q17 q26 q27 _ (Tropic.Mag.plus _ _ _ _ q87 _ q88) (@Tropic.checked q3 q10 _ 19 rfl rfl) :);
         (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q10 6 y 19 rfl rfl) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Scale.R.val B) _ q84)
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q91 :); have q100 := (fun (q83 : Tropic.Good q3 true false q8) => have q93 := (Tropic.Lin.ofGood _ _ _ (Scale.R.val B) _ _ _ (Tropic.spot_intro q3 q10 16 q8 19 rfl rfl) q83 :);
         have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q80 (Tropic.Pack.spot (Nat.pow 19 16)) q93 :); (Tropic.Lin.finish q3 q10 true (Scale.R.val B) true (Tropic.Pack.spot (Nat.pow 19 2)) q17
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.spot (Nat.pow 19 16)))) (Tropic.Lin.plus _ _ _ _ _ q92 _ q94) 0 (@Tropic.checked q3 q10 _ 19 rfl rfl) q98 :) :); have q101 := (@Iff.mpr _
         (Tropic.Good q3 true true q8) (Tropic.Op.leSub q3 y (min b (Scale.R.val B))) (Tropic.Step.sign_cover _ _ q100) :); have q103 := (fun (q82 : ¬Tropic.Op.le q3 y q4) => have q102 := (And.intro (@Iff.mpr _ _
         (@Tropic.Op.ltNot q3 q4 y) q82) q101 :); (Iff.mp (@Iff.refl _) z q102 :) :); have q104 := (@Iff.mp _ (Tropic.Good q3 true true q5) (Tropic.Op.leSub q3 y q4) (Classical.byContradiction q103) :); have q105 := (fun
         (q81 : Tropic.Promo q3 true (Scale.R.val B) q5) => Tropic.Step.promo_sign _ _ _ _ q81 q104 :); have q106 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q10 5 q5 19 rfl rfl) q105 :);
         have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
         (Nat.pow 19 6)) q47 _ q107 :); (Tropic.Lin.finish q3 q10 true (Scale.R.val B) true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro _ _ 2 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 19 6)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q108) 0
                                           (@Tropic.checked q3 q10 _ 19 rfl rfl) q98 :)
       exact Classical.byContradiction q110)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := integral F
   let q3 := integral H
   have q5 := @Scale.instIsStrictOrderedRingR G
   let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
   let q7 := q2 - q3
   let q8 := max q7 0
   let q9 := Tropic.Step.zero q6
   let q10 := Tropic.Op.sub q6 q8 q9
   let q11 := integral K
   let q12 := Tropic.Step.one q6
   let q13 := Tropic.Op.sub q6 q2 (q3 + q11)
   let q14 : (Tropic.Basis q6) := { base := 21, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q11) fun h => q12) (Tropic.fork q6 2 (fun h => q8) (Tropic.fork q6 3 (fun h => q10) fun h => q7))) (Tropic.fork q6 7
     (Tropic.fork q6 5 (fun h => q3) (Tropic.fork q6 6 (fun h => q2) fun h => Tropic.Op.sub q6 q8 q7)) (Tropic.fork q6 8 (fun h => q9) (Tropic.fork q6 9 (fun h => q3 + q11) fun h => q13))) }
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 4 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 q3 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 6 q2 21 rfl rfl) (Tropic.Op.subRow q6 q2 q3)
   have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q14 7 _ 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q8 21 rfl rfl) (Tropic.Op.subRow q6 q8 q7)
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q10 _ (@Tropic.spot_intro q6 q14 3 q10 21 rfl rfl) q9 _ (@Tropic.spot_intro q6 q14 8 q9 21 rfl rfl) q8 _ (Tropic.spot_intro q6 q14 2 q8 21 rfl rfl)
     (@Tropic.Op.subRow q6 q8 q9))) _ (@Tropic.Lin.rzPlus q6 q14 _ (@Tropic.Lin.radd q6 q14 q3 _ (Tropic.spot_intro q6 q14 5 q3 21 rfl rfl) q11 _ (@Tropic.spot_intro q6 q14 0 q11 21 rfl rfl) _ _
     (@Tropic.spot_intro q6 q14 9 _ 21 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q14 q13 _ (@Tropic.spot_intro q6 q14 10 q13 21 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 9 _ 21 rfl rfl) q2 _ (Tropic.spot_intro q6 q14 6 q2 21 rfl rfl)
     (@Tropic.Op.subRow q6 q2 _)))
   have q19 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
   have q20 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q9)
   have q21 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q14 8 q9 21 rfl rfl) q20
   have q22 := Tropic.Lin.plus _ _ _ _ _ q19 (Tropic.Pack.spot (Nat.pow 21 8)) q21
   let q25 := Tropic.Step.two q6
   have q26 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q10 _ (@Tropic.spot_intro q6 q14 3 q10 21 rfl rfl) q9 _ (Tropic.spot_intro q6 q14 8 q9 21 rfl rfl) q8 _
     (Tropic.spot_intro q6 q14 2 q8 21 rfl rfl) (@Tropic.Op.subRow q6 q8 q9)))
   have q27 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q14 8 q9 21 rfl rfl) rfl
   have q32 := @Iff.mp _ (¬Tropic.Cmp q6 s q12 q11) (Iff.refl (¬Grow s 1 q11)) e
   have q41 := @Iff.mp _ (Tropic.Good q6 true true q13) (Tropic.Op.leSub q6 q2 (q3 + q11)) l
   have q42 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q14 10 q13 21 rfl rfl) q41
   have q55 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have q57 := fun (q1 : ¬AlmostLE s q2 q3) => have q31 := (fun (q30 : ¬Tropic.Cmp q6 s q12 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31)
     (Tropic.Step.cmp_z _ _ _ _ q32) :); have q35 := (fun (q24 : ¬Tropic.Cmp q6 q25 q8 q10) => have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q14 3 q10 21 rfl rfl) q24 :); have q29 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 21 8)) q27 (Tropic.Pack.spot (Nat.pow 21 3)) q28 :); (Tropic.Lin.finish q6 q14 false q8 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q6 q14 2 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot
     (Nat.pow 21 3)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0 (@Tropic.checked q6 q14 _ 21 rfl rfl) q33 :) :); have q37 := (fun (q23 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q35) q33 (Tropic.Op.maxComp q6 q7 q9 q23) :); have q38 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q37) :); have q39 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
     (@Tropic.spot_intro q6 q14 7 _ 21 rfl rfl) q38 :); have q48 := (fun (q45 : Tropic.Good q6 true true q10) => have q46 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q6 q7 q9) q45 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q35) q33 q46 :) :); have q50 := (fun (q4 : ¬Tropic.Promo q6 true q10 q11) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q11 21 rfl rfl) q4 :);
     have q43 := (Tropic.Lin.plus q6 q14 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 7))) q39 _ q43 :); (Tropic.Lin.finish q6 q14 true q10 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro q6 _ 3 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
     (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))))) (Tropic.Pack.spot (Nat.pow 21 8)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))))
     (Tropic.Lin.plus _ _ _ _ _ q22 _ q44) 0 (@Tropic.checked q6 q14 _ 21 rfl rfl) q48 :) :); have q51 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50) :); have q52 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q35) q33 :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q8 21 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32)
     (Tropic.Mag.rootMark q6 s) :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q14 s _ (@Tropic.Mag.weak q6 q14 s q25 q8 _ (Tropic.spot_intro q6 q14 2 q8 21 rfl rfl) q10 _ (Tropic.spot_intro q6 q14 3 q10 21 rfl rfl)
     (Classical.byContradiction q35) q33 (@Tropic.Mag.twoMark q6 s)) _ (@Tropic.Mag.weak q6 q14 s q25 q10 _ (Tropic.spot_intro q6 q14 3 q10 21 rfl rfl) q11 _ (Tropic.spot_intro q6 q14 0 q11 21 rfl rfl) q51 q52
     (@Tropic.Mag.twoMark q6 s))) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q12 21 rfl rfl) q32 (Tropic.Step.cmp_link _ q25 _ _ q51 q52) _ q54 q55 :);
     (Tropic.Mag.finish _ _ q56 :)
   exact Classical.byContradiction q57)

namespace Layer

class Rule (R : G.R → G.R → Prop) where
  Goal : ℝˢ → G.R → G.R → Prop
  at_zero (t) : Goal t 0 0
  up {F H : Piece G} :
    (∀ t, Goal t (F t) (H t)) → R F.integral H.integral

instance : Rule (G := G) (· ≤ ·) := ⟨fun _ => (· ≤ ·), fun _ => le_rfl, integral_le⟩
instance : Rule (G := G) Eq :=
  ⟨fun _ => Eq, fun _ => rfl, fun h => congrArg integral (ext h)⟩

instance (s : G.R) : Rule (AlmostLE s) :=
  ⟨fun t x y => x ≤ y ∨ (x ≤ₐ[s] y ∧ t ≼ₐ[s.val] 1),
   fun _ => Or.inl le_rfl, integral_ale⟩

set_option maxHeartbeats 4000000 in
instance (s : G.R) : Rule (AlmostEq s) where
  Goal t x y := x = y ∨ (x =ₐ[s] y ∧ t ≼ₐ[s.val] 1)
  at_zero _ := Or.inl rfl
  up h := AlmostLE.antisymm
    (integral_ale fun t => by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 qi2
                               let q2 := qi1.val t
                               let q3 := qi2.val t
                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                               let q6 := @max (Obj.El (fixed ℝ)) _ (Scale.R.val (q2 - q3)) (@Scale.R.val G 0)
                               let q7 := Tropic.Op.sub q5 (Scale.R.val q2) (Scale.R.val q3)
                               let q8 := Tropic.Op.sub q5 q6 q7
                               let q9 := Tropic.Step.zero q5
                               let q10 := Tropic.Op.sub q5 q6 q9
                               let q11 := Tropic.Step.one q5
                               let q12 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q7) fun h => q6)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h =>
                                 q9) fun h => q11)) }
                               have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q6 11 rfl rfl) (Tropic.Op.subRow q5 q6 q7)
                               have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 3 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q6 11 rfl rfl) (Tropic.Op.subRow q5 q6 q9)
                               have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                               have q16 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q9)
                               have q17 := Tropic.Lin.ofGood q5 q12 true q7 true q9 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q12 4 q9 11 rfl rfl) q16
                               have q18 := Tropic.Lin.plus q5 q12 true q7 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                 (Tropic.Lin.ofZero _ _ true q7 _ q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q17
                               have q19 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q5 q12 0 q8 11 rfl rfl) (Tropic.Op.maxX q5 q7 q9)
                               let q21 := Tropic.Step.two q5
                               have q25 := Tropic.Op.leSub q5 (Scale.R.val q2) (Scale.R.val q3)
                               have q59 := fun (q1 : ¬(q2 ≤ q3 ∨ AlmostLE s q2 q3 ∧ Grow (Scale.R.val s) t 1)) => have q29 := (fun (q24 : q2 = q3) => have q26 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _)
                                 (@Iff.mp _ _ (@RTrop.eq G q2 q3) q24)) :); have q27 := (Iff.mpr (@RTrop.le G q2 q3) (@Iff.mpr _ (Tropic.Good q5 true true q7) q25 q26) :); have q28 := (@Or.inl _ (AlmostLE s q2 q3 ∧ Grow
                                 (Scale.R.val s) t 1) q27 :); (q1 q28 :) :); have q31 := (fun (q23 : Tropic.Cmp q5 (Scale.R.val s) q11 q7) => Iff.mp (@Iff.refl _) (And.left (Tropic.Op.orElim _ _ (h t) q29)) (@Iff.mpr _ _
                                 (@RTrop.grow G s _ _) q23) :); have q35 := (fun (q32 : Tropic.Good q5 false false q7) => have q33 := (@Iff.mpr _ (Tropic.Good q5 true true q7) q25 (Tropic.Step.of_zero _ _ true q32) :);
                                 have q34 := (@Or.inl _ (AlmostLE s q2 q3 ∧ Grow (Scale.R.val s) t 1) (Iff.mpr (@RTrop.le G q2 q3) q33) :); (q1 q34 :) :); have q38 := (fun (q36 : ¬Grow s 1 (max (q2 - q3) 0)) => have q37 := (@And.intro
                                 (AlmostLE s q2 q3) _ (@Iff.mpr _ _ (@Iff.refl _) q36) (And.right (Tropic.Op.orElim _ _ (h t) q29)) :); (q1 (@Or.inr (q2 ≤ q3) _ q37) :) :); have q39 := (@Iff.mp _ (Tropic.Cmp q5 (Scale.R.val s) q11 q6)
                                 (@RTrop.grow G s _ _) (Classical.byContradiction q38) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 5 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q6 11 rfl rfl) q39
                                 (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q5 (Scale.R.val s)) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ q39 (Tropic.Step.cmp_z _ _ _ _ q31) :); have q44 := (fun
                                 (q22 : Tropic.Cmp q5 q21 q6 q7) => have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q7 11 rfl rfl) q22 q41 (Tropic.Mag.twoMark q5
                                 (Scale.R.val s)) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 5 q11 11 rfl rfl) q31 q35 _ (Tropic.Mag.plus _ _ _ _ q40 _ q42)
                                 (@Tropic.checked q5 q12 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 1 q7 11 rfl rfl) q44 :); have q50 := (fun
                                 (q20 : ¬Tropic.Cmp q5 q21 q6 q8) => have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 0 q8 11 rfl rfl) q20 :); have q47 := (Tropic.Lin.plus q5 q12 false q6 (Tropic.Pack.spot
                                 (Nat.pow 11 1)) q45 (Tropic.Pack.spot (Nat.pow 11 0)) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q13)) _ q47 :);
                                 (Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q5 q12 2 q6 11 rfl rfl) _ q48 0 (@Tropic.checked q5 q12 _ 11 rfl rfl) q41 :) :); have q51 := (Tropic.Step.cmp_link _ _ _ _
                                 (Classical.byContradiction q50) q41 :); have q52 := (Tropic.Step.of_zero _ q10 true (Tropic.Op.maxComp q5 q7 q9 q51) :); have q53 := (Tropic.Lin.ofGood q5 q12 true q7 true q10 (Tropic.Pack.spot
                                 (Nat.pow 11 3)) (Tropic.spot_intro q5 q12 3 q10 11 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus q5 q12 true q7 (Tropic.Pack.spot (Nat.pow 11 0)) q19 (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 11 3))) q53 :); have q57 := (fun (q55 : Tropic.Good q5 true true q7) => q1 (@Or.inl _ _ (@Iff.mpr _ _ (@RTrop.le G q2 q3) (@Iff.mpr _ _ q25 q55))) :);
                                 (Tropic.Lin.finish q5 q12 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q54) 0 (@Tropic.checked q5 q12 _ 11 rfl rfl) q57 :)
                               exact Classical.byContradiction q59))
    (integral_ale fun t => by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 qi2
                               let q2 := qi2.val t
                               let q3 := qi1.val t
                               let q5 := q2 - q3
                               have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                               let q9 := Tropic.Step.one q8
                               let q10 := Scale.R.val q3
                               let q11 := Scale.R.val q2
                               let q12 := Tropic.Op.sub q8 q10 q11
                               let q15 := Tropic.Op.sub q8 q11 q10
                               let q16 := @max (Obj.El (fixed ℝ)) _ (Scale.R.val q5) (@Scale.R.val G 0)
                               let q17 := Tropic.Op.sub q8 q16 q15
                               let q18 := Tropic.Step.zero q8
                               let q19 := Tropic.Op.sub q8 q16 q18
                               let q20 : (Tropic.Basis q8) := { base := 11, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q15) fun h => q10) (Tropic.fork q8 2 (fun h => q11) fun h => q12)) (Tropic.fork q8 5
                                 (Tropic.fork q8 4 (fun h => q9) fun h => q16) (Tropic.fork q8 6 (fun h => q17) (Tropic.fork q8 7 (fun h => q19) fun h => q18))) }
                               have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 0 q15 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 2 q11 11 rfl rfl) (Tropic.Op.subRow q8 q11 q10)
                               have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 2 q11 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q10 11 rfl rfl) (Tropic.Op.subRow q8 q10 q11)
                               have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ (Tropic.Lin.rzNeg _ _ _ q22)
                               let q37 := Tropic.Step.two q8
                               have q49 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q17 _ (Tropic.spot_intro q8 q20 6 q17 11 rfl rfl) q15 _ (Tropic.spot_intro q8 q20 0 q15 11 rfl rfl) q16 _
                                 (Tropic.spot_intro q8 q20 5 q16 11 rfl rfl) (@Tropic.Op.subRow q8 q16 q15)))
                               have q51 := Tropic.Lin.ofGood _ _ true q15 false _ _ (Tropic.spot_intro q8 q20 6 q17 11 rfl rfl) (Tropic.Op.maxX q8 q15 q18)
                               have q57 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 7 q19 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 8 q18 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 5 q16 11 rfl rfl) (Tropic.Op.subRow q8 q16 q18)
                               have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q17 _ (Tropic.spot_intro q8 q20 6 q17 11 rfl rfl) q15 _ (Tropic.spot_intro q8 q20 0 q15 11 rfl rfl) q16 _
                                 (Tropic.spot_intro q8 q20 5 q16 11 rfl rfl) (@Tropic.Op.subRow q8 q16 q15))) _ q57
                               have q59 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q18)
                               have q60 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q20 8 q18 11 rfl rfl) q59
                               have q61 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q60
                               have q77 := Tropic.checked q8 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
                               have q81 := fun (q1 : ¬(q2 ≤ q3 ∨ AlmostLE s q2 q3 ∧ Grow (Scale.R.val s) t 1)) => have q29 := (fun (q26 : Tropic.Good q8 true true q15) => have q27 := (Iff.mpr (@RTrop.le G q2 q3) (@Iff.mpr _ _
                                 (@Tropic.Op.leSub q8 q11 q10) q26) :); have q28 := (@Or.inl _ (AlmostLE s q2 q3 ∧ Grow (Scale.R.val s) t 1) q27 :); (q1 q28 :) :); have q31 := (fun (q14 : ¬Tropic.Promo q8 false q15 q12) =>
                                 have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q20 3 q12 11 rfl rfl) q14 :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q23) (Tropic.Pack.spot
                                 (Nat.pow 11 3)) q24 :); (Tropic.Lin.finish q8 q20 true q15 true (Tropic.Pack.spot (Nat.pow 11 0)) (@Tropic.spot_intro q8 _ 0 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.spot (Nat.pow 11 3))) q25 0
                                 (@Tropic.checked q8 q20 _ 11 rfl rfl) q29 :) :); have q32 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31) :); have q36 := (fun (q33 : Tropic.Good q8 false false q15) =>
                                 have q34 := (@Iff.mpr _ (Tropic.Good q8 true true q15) (Tropic.Op.leSub q8 q11 q10) (Tropic.Step.of_zero _ _ true q33) :); have q35 := (@Or.inl _ (AlmostLE s q2 q3 ∧ Grow (Scale.R.val s) t 1) (Iff.mpr
                                 (@RTrop.le G q2 q3) q34) :); (q1 q35 :) :); have q39 := (fun (q13 : q3 = q2) => Tropic.Step.cmp_link _ q37 _ _ q32 q36 (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q10 q11) (@Iff.mp _ _ (@RTrop.eq G q3 q2) q13)) :);
                                 have q41 := (fun (q6 : Tropic.Cmp q8 (Scale.R.val s) q9 q12) => Iff.mp (@Iff.refl _) (And.left (Tropic.Op.orElim _ _ (h t) q39)) (@Iff.mpr _ _ (@RTrop.grow G s _ _) q6) :);
                                 have q42 := (Tropic.Step.cmp_link q8 (Scale.v G) q15 q9 (@Scale.R.mod G q5) q36 :); have q44 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q8 q20 0 q15 11 rfl rfl) _ _
                                 (Tropic.spot_intro q8 q20 3 q12 11 rfl rfl) q32 q36 (Tropic.Mag.twoMark q8 (Scale.R.val s)) :); have q54 := (fun (q48 : ¬Tropic.Promo q8 true q15 q16) => have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                 (Tropic.spot_intro q8 q20 5 q16 11 rfl rfl) q48 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q50 (Tropic.Pack.spot (Nat.pow 11 6)) q51 :);
                                 (Tropic.Lin.finish q8 q20 true q15 true (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q8 q20 0 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.spot
                                 (Nat.pow 11 6)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q52) 0 (@Tropic.checked q8 q20 _ 11 rfl rfl) q29 :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :); have q66 := (fun
                                 (q56 : ¬Tropic.Good q8 false false q17) => have q62 := (Tropic.Step.of_zero _ q19 true (Tropic.Op.maxComp q8 q15 q18 q56) :); have q63 := (Tropic.Lin.ofGood q8 q20 true q15 true q19 (Tropic.Pack.spot
                                 (Nat.pow 11 7)) (Tropic.spot_intro q8 q20 7 q19 11 rfl rfl) q62 :); have q64 := (Tropic.Lin.plus q8 q20 true q15 (Tropic.Pack.spot (Nat.pow 11 6)) q51 (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 11 7))) q63 :); (Tropic.Lin.finish q8 q20 true q15 true (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q8 q20 0 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) 0 (@Tropic.checked q8 q20 _ 11 rfl rfl) q29 :) :);
                                 have q68 := (fun (q47 : Tropic.Cmp q8 q37 q16 q17) => Tropic.Step.cmp_link _ _ _ _ q47 (Tropic.Step.cmp_link _ q37 _ _ q55 q36) (Classical.byContradiction q66) :);
                                 have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q20 6 q17 11 rfl rfl) q68 :); have q72 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q54) :); have q74 := (fun
                                 (q45 : ¬Tropic.Cmp q8 q37 q16 q15) => have q46 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q20 0 q15 11 rfl rfl) q45 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 11 0))) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q20 _ q16 _ (@Tropic.Lin.radd q8 q20 q17 _
                                 (@Tropic.spot_intro q8 q20 6 q17 11 rfl rfl) q15 _ (Tropic.spot_intro q8 q20 0 q15 11 rfl rfl) q16 _ (Tropic.spot_intro q8 q20 5 q16 11 rfl rfl) (@Tropic.Op.subRow q8 q16 q15))) _ q70 :);
                                 (Tropic.Lin.finish q8 q20 true q16 true (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q8 q20 5 q16 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                                 (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 11 6))))) q71 0 (@Tropic.checked q8 q20 _ 11 rfl rfl) q72 :) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 5 q16 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 0 q15 11 rfl rfl)
                                 (Classical.byContradiction q74) (Tropic.Step.cmp_link _ q37 _ _ q55 q36) (Tropic.Mag.twoMark q8 (Scale.R.val s)) :); have q79 := (fun (q4 : Grow s 1 (max q5 0)) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                                 (Tropic.spot_intro q8 q20 4 q9 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 5 q16 11 rfl rfl) (@Iff.mp _ _ (@RTrop.grow G s _ _) q4) q42 (Tropic.Mag.rootMark q8 (Scale.R.val s)) :);
                                 have q76 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q44 _ q75) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 3 q12 11 rfl rfl) _ _
                                 (Tropic.spot_intro q8 q20 4 q9 11 rfl rfl) q41 (Tropic.Step.cmp_link _ q37 _ _ q32 q36) _ q76 q77 :); (Tropic.Mag.finish _ _ q78 :) :); have q80 := (@And.intro (AlmostLE s q2 q3) _ (Iff.mpr
                                 (@Iff.refl _) q79) (And.right (Tropic.Op.orElim _ _ (h t) q39)) :); (q1 (@Or.inr (q2 ≤ q3) _ q80) :)
                               exact Classical.byContradiction q81))

def Check (R : G.R → G.R → Prop) [q : Rule R] (F H : Piece G) : Prop :=
  ∀ t, q.Goal t (F t) (H t)

variable {R : G.R → G.R → Prop} [q : Rule R]

theorem withMod (h : ∀ t, G.Mod t → q.Goal t (F t) (H t)) : Check R F H := by
  intro t
  by_cases m : G.Mod t
  · exact h t m
  rw [eq_zero_of_not_mod _ _ m,eq_zero_of_not_mod _ _ m]
  exact q.at_zero t

theorem both (h : Check R F H) : R F.integral H.integral := q.up h
theorem right (h : Check R 0 H) : R 0 H.integral := integral_zero ▸ q.up h
theorem left (h : Check R F 0) : R F.integral 0 := integral_zero ▸ q.up h

universe u
variable {I : Obj.{u}}

theorem mix_val (μ : HMeasure I) [G.ModMass μ] [HMeasure.SlimSupport μ]
    (x : I → Piece G) (lx : Legal x) (t) :
    mix μ x lx t = reval μ (fun i => x i t) := rfl


end Layer
end NSA.Piece

open NSA Piece






end OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.RankCircuits.NSA.Piece

variable {G : Scale}

/-- Signed interval from 0 to b. -/
def stair (b : ℝˢ) (mb : G.Mod b) (y : G.R) :=
  pulse 0 b G.mod_zero mb y - pulse b 0 mb G.mod_zero y

theorem legal_stair : Legal (@stair G) := by unfold stair; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (legal_sub J_2) (Plot.app (Plot.app (Plot.app (Plot.app
                                               (Plot.app (legal_pulse J_2) (legal_auto 0 J_2)) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun i =>
                                               Scale.mod_zero G)) (plot_proof fun i => x_1 (ieval r_1 i))) a_2)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pulse J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (legal_auto 0 J_2)) (plot_proof fun i => x_1 (ieval r_1 i))) (plot_proof fun i => Scale.mod_zero G)) a_2)

theorem stair_val (b mb) (y : G.R) (t) :
    stair b mb y t = (if t ≤ b then y else 0) - (if t ≤ 0 then y else 0) := by
  rw [stair,sub_val,pulse_val,pulse_val]
  by_cases h : t ≤ b <;> by_cases k : t ≤ 0 <;> simp [h,k,← not_le]

theorem integral_stair (b mb) (y : G.R) :
    (stair b mb y).integral = G.res b * y := by
  rw [stair,integral_sub,integral_pulse,integral_pulse,Scale.res_zero,← sub_mul]
  congr 1; (set_option backward.isDefEq.respectTransparency false in
            let q2 := Scale.res G b
            let q3 := q2 - 0
            let q4 := max q3 0
            let q5 := 0 - q2
            let q6 := max q5 0
            let q7 := q4 - q6
            have q9 := @Scale.instIsStrictOrderedRingR G
            let q10 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q9 }
            let q11 := Cash.Proof.pre q6 1 Cash.Proof.eps
            have q12 := @Cash.Proof.cLeaf (Scale.R G) q10 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
            have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q6) q12
            let q14 := Cash.Proof.pre q4 1 Cash.Proof.eps
            let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
            let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
            have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q4) q13 (@Cash.Proof.ajs (Scale.R G) q10 q15 q16)
            have q18 := @Cash.Proof.cLeaf (Scale.R G) q10 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
            have q19 := @Cash.Proof.cLeaf (Scale.R G) q10 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
            have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
            have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q2) (Cash.Proof.normNeg _ _ _ q17 q20) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
            have q22 := fun (q8 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q2) => Cash.Proof.certify _ _ _ _ q21 q8
            let q24 := Cash.Proof.pre q2 1 Cash.Proof.eps
            have q25 := @Cash.Proof.cLeaf (Scale.R G) q10 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
            have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q2) q25
            have q27 := @Cash.Proof.ajs (Scale.R G) q10 q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
            let q28 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) q16
            have q29 := Cash.Proof.left0 _ _ _ _ _ q27 (@Cash.Proof.aj (Scale.R G) q10 q28 q15)
            have q31 := fun (q23 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q7) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q17 q26 q29) q23
            let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
            let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
            have q37 := fun (q35 : max q5 0 = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q5 q6 _ q16 q28 (@Cash.Proof.normSub _ _ _ q2 _ _ _ (@Cash.Proof.normZero _ _) q26 (@Cash.Proof.azl _ _ _)) q13
              (@Cash.Proof.aj _ _ _ q16)) q35
            have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q10) q13 (@Cash.Proof.azl (Scale.R G) q10 q16)
            have q41 := fun (q38 : max q5 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q39 q38
            have q42 := And.right (@Cash.Rules.max_rule (Scale.R G) q10 q5 0)
            have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q10) (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
            have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q4) q44 (@Cash.Proof.azr (Scale.R G) q10 q15)
            have q46 := And.right (@Cash.Rules.max_rule (Scale.R G) q10 q3 0)
            have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q45 (And.left q46)
            have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q4) (@Cash.Proof.normNeg _ _ q3 _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q2) q44 (@Cash.Proof.azr _ _ _)) q25)
              (@Cash.Proof.ajs _ _ q15 _)
            have q52 := And.left (@Cash.Rules.max_rule (Scale.R G) q10 q3 0)
            have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q51 q52
            have q57 := fun (q32 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) q33) q34)) => have q49 := (fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.eq q28) =>
              have q48 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q47 (@Cash.Proof.hadd _ _ _ _ _ q28 q34 q32 q43 (@Cash.Proof.left0 _ _ _ q34 q28 _ q34 (@Cash.Proof.both _ _ _ q33 _ q16 _ _ _ q25 q12 (@Cash.Proof.azl
              (Scale.R G) q10 Cash.Proof.z)) (@Cash.Proof.azl _ _ q34))) q19 :); (Cash.Proof.hfalse q48 :) :); have q56 := (fun (q50 : Cash.Proof.Holds Cash.Proof.Kind.eq q16) => have q54 := (Cash.Proof.hadd _ _ _ _ _ q32 q50
              (@Cash.Proof.left0 _ _ _ q34 q16 _ _ (@Cash.Proof.left1 _ _ _ q33 q16 _ _ q12 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ q34)) :); have q55 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q53 q54
              (@Cash.Proof.both _ _ _ q15 _ q34 _ _ _ (@Cash.Proof.cLeaf _ _ q24 _ _ rfl) q19 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q55 :) :); (Or.elim (Or.imp q37 q41 (And.right q42)) q49 q56 :)
            have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q6) q44 (@Cash.Proof.azr (Scale.R G) q10 q33)
            have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 (And.left q42)
            have q63 := fun (q61 : max q3 0 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q3 q4 _ q34 _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q2) q44
              (@Cash.Proof.azr _ _ _)) (@Cash.Proof.normNeg _ _ q4 q15 q34 (@Cash.Proof.normAtom (Scale.R G) q10 q4) q19) (@Cash.Proof.aj _ _ _ q34)) q61
            have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q4) q19
            have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q10) q65 (@Cash.Proof.azl (Scale.R G) q10 q34)
            have q68 := fun (q64 : max q3 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q66 q64
            have q70 := @Cash.Proof.cLeaf (Scale.R G) q10 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
            have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ _ q2 _ _ _ (@Cash.Proof.normZero (Scale.R G) q10) q26 (@Cash.Proof.azl _ _ _)) q70
            have q72 := @Cash.Proof.ajs (Scale.R G) q10 q33 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24)
            have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q6) q71 q72
            have q74 := And.left (@Cash.Rules.max_rule (Scale.R G) q10 q5 0)
            have q75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 q74
            have q77 := @Cash.Proof.cLeaf (Scale.R G) q10 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
            have q83 := fun (q58 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q28 q15)) => have q76 := (Cash.Proof.hadd _ _ _ _ _ q58 q75 (@Cash.Proof.left0 _ _ q28 q15 _ _ q15 (@Cash.Proof.both _ _ _ q16 _ q33 _ _ _ q70 q18
              (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)) (@Cash.Proof.azl _ _ q15)) :); have q79 := (fun (q69 : Cash.Proof.Holds Cash.Proof.Kind.eq q34) => have q78 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q69 q76 q77 :);
              (Cash.Proof.hfalse q78 :) :); have q80 := (Or.resolve_right (Or.imp q63 q68 (And.right q46)) q79 :); have q81 := (Cash.Proof.hadd _ _ _ _ _ q80 q58 (@Cash.Proof.both _ _ _ q34 q28 q15 q16 _ q16
              (@Cash.Proof.right0 _ _ _ q16 _ _ q16 q25 (@Cash.Proof.azl (Scale.R G) q10 q16)) q77 (@Cash.Proof.azr _ _ q16)) :); have q82 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q81 q12 :); (Cash.Proof.hfalse q82 :)
            have q85 := fun (q1 : ¬q7 = q2) => Or.elim (Or.imp q22 q31 (Cash.Proof.neCases _ _ _ q1)) q57 q83
            exact Classical.byContradiction q85)

theorem make_val (f : ℝˢ → G.R) (l a b ma mb s t) :
    make f l a b ma mb s t = f t := rfl

end OAI.NumberTheory.RankCircuits.NSA.Piece
