-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Cube
public import OAI.NumberTheory.RankCircuits.Flags.Pi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Flag
variable {I : NSA.Obj.{0}} [G.Small I] {A : I → C.Obj}
variable {x y : ∀ i, (A i).Flag} {l : Legal A} {lx : Legal x} {ly : Legal y}

theorem d_sq_pi : (pi x l lx).d (pi y l ly)^2 = Scale.sum fun i => (x i).d (y i)^2 := by
  rw [d_sq_pair,pair_pi,pair_pi,pair_pi]
  (suffices q0 : ∀ (i : NSA.Obj.El I), pair (x i) (x i) + pair (y i) (y i) - 2 * pair (x i) (y i) = d (x i) (y i) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := internalSpace Dyn
      have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (Plot.app (@legal_pair G κ C q1) (Plot.app (l q1) q3) :); (Plot.app (Plot.app q5 (Plot.app (lx q1) q3)) (Plot.app (lx q1) q3) :)
      let q8 := Space.witness q4
      have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => pair (x i) (x i)) q7
      have q10 := @Scale.small_hFinite _ _ qi1
      let q11 := @HMeasure.count I (@HFinset.univ I q10)
      have q12 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I q10)) (@Scale.Small.testable _ _ qi1)
      have q13 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q12
      have q14 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
      have q15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (instSummatorRElReval q11) (fun i => pair (x i) (x i)) q9
      have q21 := fun (q16 : Probe) (q17 : NSA.Obj.El q16.obj → NSA.Obj.El I) (q18 : Plot q17) => have q19 := (Plot.app (@legal_pair G κ C q16) (Plot.app (l q16) q18) :); (Plot.app (Plot.app q19 (Plot.app (ly q16) q18)) (Plot.app
        (ly q16) q18) :)
      have q22 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => pair (y i) (y i)) q21
      have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (instSummatorRElReval q11) (fun i => pair (y i) (y i)) q22
      have q29 := fun (q24 : Probe) (q25 : NSA.Obj.El q24.obj → NSA.Obj.El I) (q26 : Plot q25) => have q27 := (Plot.app (@legal_pair G κ C q24) (Plot.app (l q24) q26) :); (Plot.app (Plot.app q27 (Plot.app (lx q24) q26)) (Plot.app
        (ly q24) q26) :)
      have q30 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => pair (x i) (y i)) q29
      have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (instSummatorRElReval q11) (fun i => pair (x i) (y i)) q30
      have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q33 := Sums.sub _ (Sums.add _ q15 q23) (Sums.mul_left _ 2 q31)
      have q39 := fun (q34 : Probe) (q35 : NSA.Obj.El q34.obj → NSA.Obj.El I) (q36 : Plot q35) => have q37 := (Plot.app (@legal_d G κ C q34) (Plot.app (l q34) q36) :); have q38 := (Plot.app (Plot.app q37 (Plot.app (lx q34) q36)) (Plot.app
        (ly q34) q36) :); (Plot.app (@Scale.legal_pow G 2 q34) q38 :)
      have q40 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d (x i) (y i) ^ 2 :) q39
      have q41 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (instSummatorRElReval q11) (fun i => d (x i) (y i) ^ 2 :) q40
      have q42 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q14 _ (@instSupportCount I (@HFinset.univ I q10))
      have q43 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q33 q41 True.intro q0)); intro; rw [d_sq_pair]

theorem pi_const (a ma) :
    pi (lx := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (legal_const J) (Plot.app (l J) ‹Plot x›)) (legal_auto a J)) (plot_proof fun i => ma)) (fun i => (A i).const a ma) l = (Obj.pi A).const a ma := by
  ext1 t
  simp only [cut_pi,cut_const]
  by_cases h : t ≤ a <;> (first
                          | (suffices q0 : Eq (α := Obj.Sub (G := G) (kx := κ) (C := C) (Obj.pi (I := I) fun (i : NSA.Obj.El I) => A i)) (Sub.pi fun (i : NSA.Obj.El I) => ⊤) ⊤ from (by
                                rename_i qi1
                                set_option backward.isDefEq.respectTransparency false in
                                have q3 := fun (q1 : NSA.Obj.El I) => @ite_cond_eq_true (Obj.Sub (A q1)) _ (LinearOrder.toDecidableLE t a) ⊤ ⊥ (eq_true h)
                                have q4 := @congrArg _ (Obj.Sub (Obj.pi fun i => A i)) _ _ Sub.pi (funext q3)
                                have q5 := @congrArg _ (Obj.Sub (Obj.pi fun i => A i) → Prop) _ _ Eq q4
                                have q6 := @ite_cond_eq_true (Obj.Sub (Obj.pi fun i => A i)) _ (LinearOrder.toDecidableLE t a) ⊤ ⊥ (eq_true h)
                                exact Eq.mpr (id (congr q5 q6)) q0))
                          | (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1
                             have q3 := fun (q1 : NSA.Obj.El I) => @ite_cond_eq_false (Obj.Sub (A q1)) _ (LinearOrder.toDecidableLE t a) ⊤ ⊥ (eq_false h)
                             have q4 := @congrArg _ (Obj.Sub (Obj.pi fun i => A i)) _ _ Sub.pi (funext q3)
                             have q5 := @congrArg _ (Obj.Sub (Obj.pi fun i => A i) → Prop) _ _ Eq (Eq.trans q4 (@Sub.pi_bot _ κ C _ qi1 A))
                             have q6 := @ite_cond_eq_false (Obj.Sub (Obj.pi fun i => A i)) _ (LinearOrder.toDecidableLE t a) ⊤ ⊥ (eq_false h)
                             have q7 := Eq.trans (congr q5 q6) (@eq_self (Obj.Sub (Obj.pi fun i => A i)) ⊥)
                             exact of_eq_true q7))
  exact Sub.pi_top l
theorem pi_zero : pi (lx := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_zero J) (Plot.app (l J) ‹Plot x›)) (A:=A) (fun _ => 0) l = 0 := pi_const ..

theorem shift_pi (a ma) :
    (pi x l lx).shift a ma = pi (lx := by exact fun I_1 => plot_fun fun J r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (legal_shift J) (Plot.app (l J) ‹Plot x_1›)) (Plot.app (lx J) ‹Plot x_1›)) (legal_auto a J)) (plot_proof fun i =>
      ma)) (fun i => (x i).shift a ma) l := by ext1 t; simp

theorem sup_pi : pi x l lx ⊔ pi y l ly = pi (lx := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (legal_sup J) (Plot.app (l J) ‹Plot x_1›)) (Plot.app (lx J) ‹Plot x_1›)) (Plot.app (ly J) ‹Plot x_1›)) (fun i =>
  x i ⊔ y i) l := by
  ext1 t; simp only [cut_pi,cut_sup]; exact (Sub.pi_sup (hA := by exact fun I => l I) (hU := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (legal_cut J) (Plot.app (l J) ‹Plot x_1›)) (Plot.app (lx J) ‹Plot x_1›))
                                                                                                  (legal_auto t J))
    (hV := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_cut J) (Plot.app (l J) ‹Plot x›)) (Plot.app (ly J) ‹Plot x›)) (legal_auto t J)) ..).symm

theorem tail_sq_pi (r) :
    (pi x l lx).tail (pi y l ly) r ^ 2 = Scale.sum fun i => (x i).tail (y i) r ^ 2 := by
  simp only [tail_eq_val,shift_pi,sup_pi,d_sq_pi]

theorem excess_pi (r) :
    (pi x l lx).excess (pi y l ly) r = Scale.sum fun i => (x i).excess (y i) r := by
  unfold excess
  rw [tail_sq_pi,tail_sq_pi]
  (suffices q0 : ∀ (i : NSA.Obj.El I), tail (x i) (y i) (-r) ^ 2 + tail (y i) (x i) (-r) ^ 2 = tail (x i) (y i) (-r) ^ 2 + tail (y i) (x i) (-r) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@legal_tail G κ C q1) (Plot.app (l q1) q3) :); have q5 := (Plot.app (Plot.app q4 (Plot.app (lx q1) q3)) (Plot.app
        (ly q1) q3) :); have q6 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (-r) q1 :); (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app q5 q6) :)
      let q9 := Space.witness (internalSpace Dyn)
      have q10 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => tail (x i) (y i) (-r) ^ 2 :) q8
      have q11 := @Scale.small_hFinite _ _ qi1
      have q12 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I q11)) (@Scale.Small.testable _ _ qi1)
      have q13 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q12
      have q14 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
      have q15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q11)) _ _) (fun i => tail (x i) (y i) (-r) ^ 2 :) q10
      have q23 := fun (q16 : Probe) (q17 : NSA.Obj.El q16.obj → NSA.Obj.El I) (q18 : Plot q17) => have q19 := (Plot.app (@legal_tail G κ C q16) (Plot.app (l q16) q18) :); have q20 := (Plot.app (Plot.app q19 (Plot.app (ly q16) q18))
        (Plot.app (lx q16) q18) :); have q21 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (-r) q16 :); (Plot.app (@Scale.legal_pow G 2 q16) (Plot.app q20 q21) :)
      have q24 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => tail (y i) (x i) (-r) ^ 2 :) q23
      have q25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q11)) _ _) (fun i => tail (y i) (x i) (-r) ^ 2 :) q24
      have q35 := fun (q26 : Probe) (q27 : NSA.Obj.El q26.obj → NSA.Obj.El I) (q28 : Plot q27) => have q29 := (Plot.app (@legal_tail G κ C q26) (Plot.app (l q26) q28) :); have q30 := (Plot.app (Plot.app q29 (Plot.app (lx q26) q28))
        (Plot.app (ly q26) q28) :); have q31 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (-r) q26 :); have q32 := (Plot.app (@Scale.legal_pow G 2 q26) (Plot.app q30 q31) :); have q33 := (Plot.app (@Plot.app q26 _ _ _ _ _ _ _
        (@Plot.app q26 _ _ _ _ _ _ _ q29 _ (Plot.app (ly q26) q28)) _ (Plot.app (lx q26) q28)) q31 :); (Plot.app (Plot.app (@Scale.legal_add G q26) q32) (Plot.app (@Scale.legal_pow G 2 q26) q33) :)
      have q36 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => tail (x i) (y i) (-r) ^ 2 + tail (y i) (x i) (-r) ^ 2 :) q35
      have q37 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q11)) _ _) (fun i => tail (x i) (y i) (-r) ^ 2 + tail (y i) (x i) (-r) ^ 2 :) q36
      have q38 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q14 _ (@instSupportCount I (@HFinset.univ I q11))
      have q39 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.add _ q15 q25) q37 True.intro q0)); intro; rfl

variable {z w : ∀ i, (A i).Flag} {lz : Legal z} {lw : Legal w}
theorem quadGap_pi :
    (pi x l lx).quadGap (pi y l ly) (pi z l lz) (pi w l lw) =
      Scale.sum fun i => (x i).quadGap (y i) (z i) (w i) := by
  simp only [quadGap,d_sq_pi]
  (suffices qqq0 : ∀ (i : NSA.Obj.El I), d (x i) (y i) ^ 2 + d (y i) (z i) ^ 2 + d (z i) (w i) ^ 2 + d (w i) (x i) ^ 2 - d (x i) (z i) ^ 2 - d (y i) (w i) ^ 2 = d (x i) (y i) ^ 2 + d (y i) (z i) ^ 2 + d (z i) (w i) ^ 2 + d (w i)
     (x i) ^ 2 - d (x i) (z i) ^ 2 - d (y i) (w i) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1
      let qq4 := internalSpace Dyn
      have qq7 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El I) (qq3 : Plot qq2) => have qq5 := (Plot.app (@legal_d G κ C qq1) (Plot.app (l qq1) qq3) :); have qq6 := (Plot.app (Plot.app qq5 (Plot.app (lx qq1) qq3)) (Plot.app
        (ly qq1) qq3) :); (Plot.app (@Scale.legal_pow G 2 qq1) qq6 :)
      let qq8 := Space.witness qq4
      have qq9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) qq4 qq8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d (x i) (y i) ^ 2 :) qq7
      have qq10 := @Scale.small_hFinite _ _ qqi1
      let qq11 := @HMeasure.count I (@HFinset.univ I qq10)
      have qq12 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I qq10)) (@Scale.Small.testable _ _ qqi1)
      have qq13 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq12
      have qq14 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qqi1)
      have qq15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (instSummatorRElReval qq11) (fun i => d (x i) (y i) ^ 2 :) qq9
      have qq21 := fun (qq16 : Probe) (qq17 : NSA.Obj.El qq16.obj → NSA.Obj.El I) (qq18 : Plot qq17) => have qq19 := (Plot.app (@legal_d G κ C qq16) (Plot.app (l qq16) qq18) :); have qq20 := (Plot.app (Plot.app qq19 (Plot.app
        (ly qq16) qq18)) (Plot.app (lz qq16) qq18) :); (Plot.app (@Scale.legal_pow G 2 qq16) qq20 :)
      have qq22 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) qq4 qq8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d (y i) (z i) ^ 2 :) qq21
      have qq23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (instSummatorRElReval qq11) (fun i => d (y i) (z i) ^ 2 :) qq22
      have qq29 := fun (qq24 : Probe) (qq25 : NSA.Obj.El qq24.obj → NSA.Obj.El I) (qq26 : Plot qq25) => have qq27 := (Plot.app (@legal_d G κ C qq24) (Plot.app (l qq24) qq26) :); have qq28 := (Plot.app (Plot.app qq27 (Plot.app
        (lz qq24) qq26)) (Plot.app (lw qq24) qq26) :); (Plot.app (@Scale.legal_pow G 2 qq24) qq28 :)
      have qq30 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) qq4 qq8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d (z i) (w i) ^ 2 :) qq29
      have qq31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (instSummatorRElReval qq11) (fun i => d (z i) (w i) ^ 2 :) qq30
      have qq37 := fun (qq32 : Probe) (qq33 : NSA.Obj.El qq32.obj → NSA.Obj.El I) (qq34 : Plot qq33) => have qq35 := (Plot.app (@legal_d G κ C qq32) (Plot.app (l qq32) qq34) :); have qq36 := (Plot.app (Plot.app qq35 (Plot.app
        (lw qq32) qq34)) (Plot.app (lx qq32) qq34) :); (Plot.app (@Scale.legal_pow G 2 qq32) qq36 :)
      have qq38 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) qq4 qq8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d (w i) (x i) ^ 2 :) qq37
      have qq39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (instSummatorRElReval qq11) (fun i => d (w i) (x i) ^ 2 :) qq38
      have qq40 := Sums.add _ (Sums.add _ (Sums.add _ qq15 qq23) qq31) qq39
      have qq46 := fun (qq41 : Probe) (qq42 : NSA.Obj.El qq41.obj → NSA.Obj.El I) (qq43 : Plot qq42) => have qq44 := (Plot.app (@legal_d G κ C qq41) (Plot.app (l qq41) qq43) :); have qq45 := (Plot.app (Plot.app qq44 (Plot.app
        (lx qq41) qq43)) (Plot.app (lz qq41) qq43) :); (Plot.app (@Scale.legal_pow G 2 qq41) qq45 :)
      have qq47 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) qq4 qq8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d (x i) (z i) ^ 2 :) qq46
      have qq48 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (instSummatorRElReval qq11) (fun i => d (x i) (z i) ^ 2 :) qq47
      have qq54 := fun (qq49 : Probe) (qq50 : NSA.Obj.El qq49.obj → NSA.Obj.El I) (qq51 : Plot qq50) => have qq52 := (Plot.app (@legal_d G κ C qq49) (Plot.app (l qq49) qq51) :); have qq53 := (Plot.app (Plot.app qq52 (Plot.app
        (ly qq49) qq51)) (Plot.app (lw qq49) qq51) :); (Plot.app (@Scale.legal_pow G 2 qq49) qq53 :)
      have qq55 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) qq4 qq8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d (y i) (w i) ^ 2 :) qq54
      have qq56 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (instSummatorRElReval qq11) (fun i => d (y i) (w i) ^ 2 :) qq55
      have qq73 := fun (qq57 : Probe) (qq58 : NSA.Obj.El qq57.obj → NSA.Obj.El I) (qq59 : Plot qq58) => have qq60 := (Plot.app (@legal_d G κ C qq57) (Plot.app (l qq57) qq59) :); have qq61 := (Plot.app (Plot.app qq60 (Plot.app
        (lx qq57) qq59)) (Plot.app (ly qq57) qq59) :); have qq62 := (Plot.app (@Scale.legal_add G qq57) (Plot.app (@Scale.legal_pow G 2 qq57) qq61) :); have qq63 := (Plot.app (@Plot.app qq57 _ _ _ _ _ _ _ qq60 _ (Plot.app (ly qq57) qq59))
        (Plot.app (lz qq57) qq59) :); have qq64 := (Plot.app qq62 (Plot.app (@Scale.legal_pow G 2 qq57) qq63) :); have qq65 := (Plot.app (@Plot.app qq57 _ _ _ _ _ _ _ qq60 _ (Plot.app (lz qq57) qq59)) (Plot.app (lw qq57) qq59) :);
        have qq66 := (Plot.app (Plot.app (@Scale.legal_add G qq57) qq64) (Plot.app (@Scale.legal_pow G 2 qq57) qq65) :); have qq67 := (Plot.app (@Plot.app qq57 _ _ _ _ _ _ _ qq60 _ (Plot.app (lw qq57) qq59)) (Plot.app (lx qq57) qq59) :);
        have qq68 := (Plot.app (Plot.app (@Scale.legal_add G qq57) qq66) (Plot.app (@Scale.legal_pow G 2 qq57) qq67) :); have qq69 := (Plot.app (Plot.app qq60 (Plot.app (lx qq57) qq59)) (Plot.app (lz qq57) qq59) :); have qq70 := (Plot.app
        (Plot.app (@Scale.legal_sub G qq57) qq68) (Plot.app (@Scale.legal_pow G 2 qq57) qq69) :); have qq71 := (Plot.app (@Plot.app qq57 _ _ _ _ _ _ _ qq60 _ (Plot.app (ly qq57) qq59)) (Plot.app (lw qq57) qq59) :);
        (Plot.app (Plot.app (@Scale.legal_sub G qq57) qq70) (Plot.app (@Scale.legal_pow G 2 qq57) qq71) :)
      have qq74 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) qq4 qq8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d (x i) (y i) ^ 2 + d (y i) (z i) ^ 2 + d (z i) (w i) ^ 2 + d (w i)
        (x i) ^ 2 - d (x i) (z i) ^ 2 - d (y i) (w i) ^ 2 :) qq73
      have qq75 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (instSummatorRElReval qq11) (fun i => d (x i) (y i) ^ 2 + d (y i) (z i) ^ 2 + d (z i) (w i) ^ 2 + d (w i) (x i) ^ 2 - d (x i) (z i) ^ 2 - d (y i)
        (w i) ^ 2 :) qq74
      have qq76 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq13 qq14 _ (@instSupportCount I (@HFinset.univ I qq10))
      have qq77 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.sub _ (Sums.sub _ qq40 qq48) qq56) qq75 True.intro qqq0)); intro; rfl

end Flag
end OAI.NumberTheory.RankCircuits.HX.Obj
