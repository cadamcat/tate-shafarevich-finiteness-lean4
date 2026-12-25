-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Roll

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

/-- After stacking pivot sectors. Mass now comparable to length
(within distortions moderate at pebble), ready to reset empty to zero. -/
structure Dock (f : Menu A) (X : Board A V) (m : G.R) (s : HFinset A) : Prop where
  surf : Surf beach f X m
  ground : Ground X
  weight : Mild pebble m V.dim
  heavy : ¬ Small pebble m V.dim
  signal : ∃ i : A, ¬ Small pebble m (d2 (X {i}) (X ∅))
  flat : ∀ a b c d, Away s a b c d → Small beach m (gap (X a) (X b) (X c) (X d))

variable {s : HFinset A} {i : A} {K : NSA.Obj.{0}} [ledgerD.Small K] [G.Small K]
variable [Nonempty K] {t : K → V.Sector}

set_option maxHeartbeats 4000000 in
theorem Roll.dock {O} (st : Stack O V) (h : Surf wave f X m) (b : Ground X)
    (r : Roll X m s i t) :
    ∃ (W : C.Obj) (Y : Board A W) (n : G.R), Stack O W ∧ Dock f Y n s := by
  have lx : Legal X := h.legal
  have lt : Legal t := r.legal
  let W := Πₕ j, (t j).obj
  let F (x : V.Flag) : W.Flag := Flag.pi (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sector.legal_obj J) (legal_auto V J)) (Plot.app (lt J) ‹Plot x›))
    (lx := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app (lt J) ‹Plot x_1›)) (legal_auto x J)) (fun j => (t j).see x)
  let Y a x := F (X a x)
  let p := G.res (hcard K)
  have dim : W.dim = p * ravg (fun j => wt (t j)) :=
    (dim_pi _ (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sector.legal_obj J) (legal_auto V J)) (Plot.app (lt J) ‹Plot x›))).trans (sum_card
      (lf := by exact fun I => plot_fun fun J r x a => Plot.app (legal_dim J) (Plot.app (Plot.app (Sector.legal_obj J) (legal_auto V J)) (Plot.app (lt J) ‹Plot x›))) _)
  have within {c : ℝˢ} {x : V.Flag} (w : x.Within (-c) c) : (F x).Within (-c) c :=
    Flag.within_pi (fun _ => w.map _)
  have ge : 1 ≤ p := one_copies
  have pn : 0 < p := by positivity
  have fl : Float F p := by
    refine ⟨by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_pi J) (legal_auto K J)) (plot_proof fun i => ‹Scale.Small G K›)) (plot_fun fun J_1 r x a => Plot.app (Plot.app
                 (Sector.legal_obj J_1) (legal_auto V J_1)) (Plot.app (lt J_1) ‹Plot x›))) (plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Sector.legal_see J_1) (legal_auto V J_1)) (Plot.app (lt J_1) ‹Plot x_1›)) (Plot.app
                 (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (plot_proof fun i I => plot_fun fun J r x a => Plot.app (Plot.app (Sector.legal_obj J) (legal_auto V J)) (Plot.app (lt J) ‹Plot x›)))
                 (plot_proof fun i I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app (lt J) ‹Plot x_1›)) (legal_auto (x i) J)),?_,ge,?_,?_,fun a ma na => ⟨a,ma,na,fun _ => within⟩⟩
    · unfold p; (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1 _ _
                 let q2 : (Hy ℝ) := hnatCast (hcard K)
                 let q3 := Scale.R.val (Scale.res G q2)
                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                 let q7 := Tropic.Step.one q6
                 let q9 := Q 510000000
                 have q11 := fun (q8 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q9 true q8)
                 have q12 := Tropic.Step.cmp_link q6 (Scale.v ledgerD) q9 q7 (@And.right _ _ (@QS_cmp _)) q11
                 let q13 := q2 - q3
                 have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q7) (Tropic.fork q6 2 (fun h => q3) fun h => q2) }) 1 q7 7 rfl rfl
                 have q15 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q7) (Tropic.fork q6 2 (fun h => q3) fun h => q2) }) 3 q2 7 rfl rfl
                 have q16 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v G) (Scale.v ledgerD))
                 have q18 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q7) (Tropic.fork q6 2 (fun h => q3) fun h => q2) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                 let q25 := Tropic.Step.two q6
                 have q26 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q13 _ (@Tropic.spot_intro q6 _ 0 q13 7 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) q2 _ q15
                   (@Tropic.Op.subRow q6 q2 q3)))
                 have q31 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q7) (Tropic.fork q6 2 (fun h => q3) fun h => q2) }) 0 q13 7 rfl rfl
                 have q38 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q7) (Tropic.fork q6 2 (fun h => q3) fun h => q2) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                 have q40 := fun (q1 : ¬Scale.Mod ledgerD q3) => have q21 := (fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q17 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q14 (@Scale.small_mod _ _ qi1) (Tropic.Step.cmp_z _ _ _ _ q4)
                   (Tropic.Mag.rightMark _ _ _ _ q16) :); have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q15 q4 q12 _ q17 q18 :); have q20 := (Tropic.Mag.joinOut _ _ _ _ q19 (@Tropic.Mag.forceOut q6 _ _ _ q7 _ q14 q3 _
                   (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) q1 q12 _ (@Tropic.Mag.weak q6 _ _ _ q3 _ (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) q7 _ q14 (@Scale.R.mod G _) (@Tropic.Step.cmp_z q6 _ q3 q7 q1)
                   (@Tropic.Mag.leftMark q6 _ _ _ q16)) (@Tropic.checked q6 _ _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q20 :) :); have q22 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q21) :);
                   have q23 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q13) (@Iff.refl _) q22 :); have q30 := (fun (q27 : Tropic.Cmp q6 q25 q3 q2) => have q28 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ _ q2 _ q15 q7 _ q14
                   (@Scale.small_mod _ _ qi1) (@Tropic.Step.cmp_link q6 q25 q3 q2 q27 (@Tropic.Step.cmp_z q6 _ q3 q7 q1)) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q25 q3 _ (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) q2 _ q15 q27
                   (@Tropic.Step.cmp_z q6 _ q3 q7 q1) (@Tropic.Mag.twoMark q6 _)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) q1 q12 _ q28 (@Tropic.checked q6 _ _ 7 rfl rfl) :);
                   (Tropic.Mag.finish _ _ q29 :) :); have q34 := (fun (q24 : ¬Tropic.Cmp q6 q25 q3 q13) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
                   (Tropic.Lin.ofSmall _ _ false _ true _ _ q15 q30) (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q31 q24) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) _
                   (Tropic.Lin.plus _ _ _ _ _ q26 _ q32) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v ledgerD) q3 q7 q1) :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34)
                   (Tropic.Step.cmp_z q6 (Scale.v ledgerD) q3 q7 q1) :); have q36 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q14 _ _ (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) q1 q12 :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _
                   (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) _ _ q31 (Classical.byContradiction q34) (Tropic.Step.cmp_z q6 (Scale.v ledgerD) q3 q7 q1) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                   have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q14 q23 q35 _ (Tropic.Mag.plus _ _ _ _ q36 _ q37) q38 :); (Tropic.Mag.finish _ _ q39 :)
                 exact Classical.byContradiction q40)
    · rw [dim]; apply mul_le_mul_of_nonneg_left _ pn.le
      (suffices q0 : ∀ (i : NSA.Obj.El K), wt (t i) ≤ Obj.dim V from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2
          have q5 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El K) (q3 : Plot q2) => have q4 := (Plot.app (@legal_wt G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); (Plot.app q4 (Plot.app (lt q1) q3) :)
          have q6 := @legal_fun (NSA.Obj.El K) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn K) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => wt (t i)) q5
          have q7 := @instHFiniteOfTestable _ (@Scale.Small.testable _ _ qi1)
          have q8 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif K)) (@Scale.Small.testable _ _ qi1)
          have q9 := @instModMassMeasure K G (HDist.unif K)
          have q10 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El K) ravg (instSummatorRElReval (HDist.measure (HDist.unif K))) (fun i => wt (t i)) q6
          have q11 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q8) (Obj.dim V) rfl
          have q12 := @instSupportSupp K (HDist.measure (HDist.unif K))
          have q13 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q8 q9 _ q12
          have q14 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q10 q11 True.intro q0)); intro; exact sector_dim _
    intro x y u; unfold F p
    rw [Flag.excess_pi,sum_card (lf := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_excess J) (Plot.app (Plot.app (Sector.legal_obj J) (legal_auto V J)) (Plot.app (lt J) ‹Plot x_1›)))
                                            (Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app (lt J) ‹Plot x_1›)) (legal_auto x J))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app
                                            (lt J) ‹Plot x_1›)) (legal_auto y J))) (legal_auto u J)) _]; apply mul_le_mul_of_nonneg_left _ pn.le
    (suffices q0 : ∀ (i : NSA.Obj.El K), Flag.excess (Sector.see (t i) x) (Sector.see (t i) y) u ≤ Flag.excess x y u from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        have q12 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El K) (q3 : Plot q2) => have q4 := (Plot.app (@Sector.legal_obj G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (Plot.app
          (@Flag.legal_excess G κ C q1) (Plot.app q4 (Plot.app (lt q1) q3)) :); have q6 := (Plot.app (@Sector.legal_see G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q7 := (@legal_auto _ _ _
          (@Flag.instAllLegal G κ C V) x q1 :); have q8 := (Plot.app q5 (Plot.app (Plot.app q6 (Plot.app (lt q1) q3)) q7) :); have q9 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) y q1 :); have q10 := (Plot.app q8 (Plot.app
          (Plot.app q6 (Plot.app (lt q1) q3)) q9) :); (Plot.app q10 (@legal_auto _ _ _ (Scale.instAllLegalR G) u q1) :)
        have q13 := @legal_fun (NSA.Obj.El K) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn K) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (Sector.see
          (t i) x) (Sector.see (t i) y) u) q12
        have q14 := @instHFiniteOfTestable _ (@Scale.Small.testable _ _ qi1)
        have q15 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif K)) (@Scale.Small.testable _ _ qi1)
        have q16 := @instModMassMeasure K G (HDist.unif K)
        have q17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El K) ravg (instSummatorRElReval (HDist.measure (HDist.unif K))) (fun i => Flag.excess (Sector.see (t i) x) (Sector.see (t i) y) u) q13
        have q18 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q15) (Flag.excess x y u) rfl
        have q19 := @instSupportSupp K (HDist.measure (HDist.unif K))
        have q20 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q15 q16 _ q19
        have q21 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q17 q18 True.intro q0)); intro; exact r.tight ..
  refine ⟨W,Y,p*m,st.sectors (hs := by exact fun I => lt I) t,fl.surf h (by (set_option backward.isDefEq.respectTransparency false in
                                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                             let q5 := Q 509999930
                                                                             have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                               (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
                                                                             have q8 := Tropic.Step.cmp_link q4 (Scale.v beach) q5 (Tropic.Step.one q4) (@And.right _ _ (@QS_cmp _)) q7
                                                                             have q9 := @Nat.le_of_ble_eq_true (Nat.succ 509999930) 509999960 rfl
                                                                             have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 509999960) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q9)
                                                                             have q11 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Q 509999960) fun h =>
                                                                               Scale.v beach) }) 1 (Q 509999960) 5 rfl rfl
                                                                             have q12 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Q 509999960) fun h =>
                                                                               Scale.v beach) }) 0 (Tropic.Step.one q4) 5 rfl rfl
                                                                             have q13 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q5 (Scale.v wave))
                                                                             have q14 := Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 (And.right (QS_cmp 509999960)) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.rightMark _ _ _ _ q13)
                                                                             have q15 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Q 509999960) fun h =>
                                                                               Scale.v beach) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus
                                                                               (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                                             have q16 := Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q11 q10 q8 _ q14 q15
                                                                             have q19 := fun (q1 : ¬beach ≤ wave) => have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) q1 q8 _
                                                                               (@Tropic.Mag.weak q4 _ _ q5 _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) _ _ q12 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_z q4 _ _ _ q1)
                                                                               (@Tropic.Mag.leftMark q4 _ q5 _ q13)) (@Tropic.checked q4 _ _ 5 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q17) :)
                                                                             exact Classical.byContradiction q19)),fun x => within (b x),
    ?_,?_,⟨i,?_⟩,?_⟩

  · unfold Mild; rw [dim,mul_div_mul_left _ _ pn.ne']; exact r.weight
  · unfold Small; rw [dim,mul_div_mul_left _ _ pn.ne']; exact r.heavy
  · have eq : d2 (Y {i}) (Y ∅) = p * ravg (fun j => tick X i (t j)) := by
      unfold tick; rw [ravg_swap (hf := by exact fun I => plot_fun (α := fun i => NSA.Obj.El K) (β := fun i x => NSA.Obj.El (Sea A) → Scale.R G) fun J r x a => plot_fun (α := fun i => NSA.Obj.El (Sea A)) (β := fun i x => Scale.R G)
                                             fun J_1 r x_1 a => Plot.app (α := fun i => Obj.Flag (Sector.obj (t (x (ieval r i))))) (β := fun i x => Scale.R G) (f := fun i_1 => e (Sector.see (t (x (ieval r i_1))) (X {i} (x_1 i_1))))
                                             (Plot.app (α := fun i => Obj.Flag (Sector.obj (t (x (ieval r i))))) (β := fun i x_2 => Obj.Flag (Sector.obj (t (x (ieval r i)))) → Scale.R G) (Plot.app (α := fun i => HX.Obj C) (β := fun i x =>
                                             Obj.Flag x → Obj.Flag x → Scale.R G) (legal_e J_1) (x := fun i => Sector.obj (t (x (ieval r i)))) (Plot.app (α := fun i => Sector V) (β := fun i x => HX.Obj C) (Plot.app (α := fun i => HX.Obj C)
                                             (β := fun i x => Sector x → HX.Obj C) (Sector.legal_obj J_1) (legal_auto V J_1)) (x := fun i => t (x (ieval r i))) (Plot.app (α := fun i => NSA.Obj.El K) (β := fun i x => Sector V) (lt J_1)
                                             (x := fun i => x (ieval r i)) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El K) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => NSA.Obj.El K) ‹Plot
                                             (α := fun i => NSA.Obj.El K) (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))))
                                             (x := fun i_1 => Sector.see (t (x (ieval r i_1))) (X {i} (x_1 i_1))) (Plot.app (α := fun i => Obj.Flag V) (β := fun i x_2 => Obj.Flag (Sector.obj (t (x (ieval r i))))) (Plot.app (α := fun i =>
                                             Sector V) (β := fun i x => Obj.Flag V → Obj.Flag (Sector.obj x)) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => (s : Sector x) → Obj.Flag x → Obj.Flag (Sector.obj s)) (Sector.legal_see J_1)
                                             (legal_auto V J_1)) (x := fun i => t (x (ieval r i))) (Plot.app (α := fun i => NSA.Obj.El K) (β := fun i x => Sector V) (lt J_1) (x := fun i => x (ieval r i)) (Plot.app (α := fun i =>
                                             NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El K) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => NSA.Obj.El K) ‹Plot (α := fun i => NSA.Obj.El K)
                                             (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))) (x := fun i_1 => X {i} (x_1 i_1)) (Plot.app
                                             (α := fun i => NSA.Obj.El (Sea A)) (β := fun i x => Obj.Flag V) (f := fun i_1 => X {i}) (Plot.app (α := fun i => NSA.Obj.El (HFinset A)) (β := fun i x => NSA.Obj.El (Sea A) → Obj.Flag V) (lx J_1)
                                             (x := fun i_1 => {i}) (legal_auto {i} J_1)) (x := fun i => x_1 i) ‹Plot (α := fun i => NSA.Obj.El (Sea A)) (S := internalSpace Dyn) x_1›))) (x := fun i => Sector.see (t (x (ieval r i)))
                                             (X ∅ (x_1 i))) (Plot.app (α := fun i => Obj.Flag V) (β := fun i x_2 => Obj.Flag (Sector.obj (t (x (ieval r i))))) (Plot.app (α := fun i => Sector V) (β := fun i x => Obj.Flag V → Obj.Flag
        (Sector.obj x)) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => (s : Sector x) → Obj.Flag x → Obj.Flag
        (Sector.obj s)) (Sector.legal_see J_1) (legal_auto V J_1)) (x := fun i => t (x (ieval r i))) (Plot.app (α := fun i => NSA.Obj.El K) (β := fun i x => Sector V) (lt J_1) (x := fun i => x (ieval r i)) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El K) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => NSA.Obj.El K) ‹Plot (α := fun i => NSA.Obj.El K) (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))) (x := fun i => X ∅ (x_1 i)) (Plot.app (α := fun i => NSA.Obj.El (Sea A)) (β := fun i x => Obj.Flag V) (f := fun i => X ∅) (Plot.app (α := fun i => NSA.Obj.El (HFinset A)) (β := fun i x => NSA.Obj.El (Sea A) → Obj.Flag V) (lx J_1) (x := fun i => ∅) (legal_auto ∅ J_1)) (x := fun i => x_1 i) ‹Plot (α := fun i => NSA.Obj.El (Sea A)) (S := internalSpace Dyn) x_1›))) _]; unfold d2
      (suffices q0 : ∀ (i_1 : NSA.Obj.El (Sea A)), e (Y {i} i_1) (Y ∅ i_1) = p * ravg fun i_2 => e (Sector.see (t i_2) (X {i} i_1)) (Sector.see (t i_2) (X ∅ i_1)) from (by
          rename_i qi1 _ qi2 qi3
          set_option backward.isDefEq.respectTransparency false in
          let q4 : (Space.{1}) := internalSpace Dyn
          let q15 := Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))
          have q78 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q5 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) W q1) :); have q6 := (@legal_auto _ _ _
            (NSA.instAllLegalEl (GermKit.U.standard Type)) K q1 :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Flag.legal_pi G κ C q1) q6) (fun (q7 : NSA.Obj.El q1.obj) => qi2) (plot_proof (fun (q7 : NSA.Obj.El q1.obj) => qi2)) :);
            have q14 := (fun (q9 : Probe) (q10 : NSA.Obj.El (Arr q9.obj q1.obj)) (q11 : NSA.Obj.El q9.obj → NSA.Obj.El K) (q12 : Plot q11) => have q13 := (Plot.app (@Sector.legal_obj G κ C q9) (@legal_auto _ _ _
            (@Obj.instAllLegal G κ C) V q9) :); (Plot.app q13 (Plot.app (lt q9) q12) :) :); have q16 := (@plot_fun q1 (fun i => NSA.Obj.El K) (fun i x => HX.Obj C) q4 q15 (fun i => instLawElInternalSpaceDyn K) (fun i x =>
            instLawProdInternalSpaceDynZoneSpace) (fun i j => Sector.obj (t j)) q14 :); have q26 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q1.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El K) (q20 : Plot q19) =>
            have q21 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q17 :); have q22 := (Plot.app (Plot.app (@Sector.legal_see G κ C q17) q21) (Plot.app (lt q17) q20) :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A))
            ({i}) q17 :); have q24 := (Plot.app (@legal_ieval_const q17.obj q1.obj q18 q17) (plot_id q17) :); have q25 := (Plot.app (Plot.app (lx q17) q23) (Plot.app (Plot.asLegal q3 q17) q24) :); (Plot.app q22 q25 :) :);
            have q27 := (@plot_fun q1 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i_1 j => Sector.see (t j)
            (X {i} (q2 i_1))) q26 :); have q38 := (fun (q28 : NSA.Obj.El q1.obj) (q29 : Probe) => have q36 := (fun (q30 : Probe) (q31 : NSA.Obj.El (Arr q30.obj q29.obj)) (q32 : NSA.Obj.El q30.obj → NSA.Obj.El K) (q33 : Plot q32) =>
            have q34 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q30 :); (Plot.app (Plot.app (@Sector.legal_obj G κ C q30) q34) (Plot.app (lt q30) q33) :) :); (@plot_fun q29 (fun i => NSA.Obj.El K) (fun i x => HX.Obj C) q4 q15
            (fun i => instLawElInternalSpaceDyn K) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i j => Sector.obj (t j)) q36 :) :); have q39 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q8 q16) q27) q38
            (@plot_proof q1 _ q38) :); have q51 := (fun (q40 : NSA.Obj.El q1.obj) (q41 : Probe) => have q49 := (fun (q42 : Probe) (q43 : NSA.Obj.El (Arr q42.obj q41.obj)) (q44 : NSA.Obj.El q42.obj → NSA.Obj.El K) (q45 : Plot q44) =>
            have q46 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q42 :); have q47 := (Plot.app (Plot.app (@Sector.legal_see G κ C q42) q46) (Plot.app (lt q42) q45) :); have q48 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V)
            (X {i} (q2 q40)) q42 :); (Plot.app q47 q48 :) :); (@plot_fun q41 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace)
            (fun i_1 j => Sector.see (t j) (X {i} (q2 q40))) q49 :) :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ q39 q51 (@plot_proof q1 _ q51) :); have q62 := (fun (q53 : Probe) (q54 : NSA.Obj.El (Arr q53.obj q1.obj))
            (q55 : NSA.Obj.El q53.obj → NSA.Obj.El K) (q56 : Plot q55) => have q57 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q53 :); have q58 := (Plot.app (Plot.app (@Sector.legal_see G κ C q53) q57) (Plot.app (lt q53) q56) :);
            have q59 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ∅ q53 :); have q60 := (Plot.app (@legal_ieval_const q53.obj q1.obj q54 q53) (plot_id q53) :); have q61 := (Plot.app (Plot.app (lx q53) q59) (Plot.app
            (Plot.asLegal q3 q53) q60) :); (Plot.app q58 q61 :) :); have q63 := (@plot_fun q1 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn K) (fun i x =>
            Flag.instLawSpace) (fun i j => Sector.see (t j) (X ∅ (q2 i))) q62 :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q8 q16) q63) q38 (@plot_proof q1 _ q38) :); have q76 := (fun (q65 : NSA.Obj.El q1.obj)
            (q66 : Probe) => have q74 := (fun (q67 : Probe) (q68 : NSA.Obj.El (Arr q67.obj q66.obj)) (q69 : NSA.Obj.El q67.obj → NSA.Obj.El K) (q70 : Plot q69) => have q71 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q67 :);
            have q72 := (Plot.app (Plot.app (@Sector.legal_see G κ C q67) q71) (Plot.app (lt q67) q70) :); have q73 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (X ∅ (q2 q65)) q67 :); (Plot.app q72 q73 :) :); (@plot_fun q66 (fun i =>
            NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X ∅ (q2 q65))) q74 :) :);
            have q77 := (@Plot.app _ _ _ _ _ _ _ _ q64 q76 (@plot_proof q1 _ q76) :); (Plot.app (Plot.app q5 q52) q77 :)
          let q79 := Space.witness q4
          have q80 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q79 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => e (Y {i} i_1) (Y ∅ i_1)) q78
          have q81 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
          have q82 := @Scale.instSmallProdObj _ _ _ q81 instSmallRootSheet
          have q83 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
          have q84 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q83)
          have q85 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q82 q84)
          have q86 := @instHFiniteOfTestable _ q85
          have q87 := @tape_nonempty A Reed
          let q88 := HDist.measure (HDist.unif (Sea A))
          have q89 := @HMeasure.slim_of_testable _ q88 q85
          have q90 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
          have q91 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q88) (fun i_1 => e (Y {i} i_1) (Y ∅ i_1)) q80
          have q100 := @instHFiniteOfTestable _ (@Scale.Small.testable _ _ qi2)
          have q121 := fun (q92 : Probe) (q93 : NSA.Obj.El q92.obj → NSA.Obj.El (Sea A)) (q94 : Plot q93) => have q95 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) K q92 :); have q97 := (fun
            (q96 : NSA.Obj.El q92.obj) => @Scale.Small.testable _ _ qi2 :); have q98 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q92) q95) q97 (plot_proof q97) :); have q101 := (plot_proof (fun (q99 : NSA.Obj.El q92.obj) =>
            q100) :); have q102 := (@Plot.app _ _ _ _ _ _ _ _ q98 (fun (q99 : NSA.Obj.El q92.obj) => q100) q101 :); have q104 := (plot_proof (fun (q103 : NSA.Obj.El q92.obj) => qi3) :); have q105 := (@Plot.app _ _ _ _ _ _ _ _ q102 (fun
            (q103 : NSA.Obj.El q92.obj) => qi3) q104 :); have q119 := (fun (q106 : Probe) (q107 : NSA.Obj.El (Arr q106.obj q92.obj)) (q108 : NSA.Obj.El q106.obj → NSA.Obj.El K) (q109 : Plot q108) => have q110 := (@legal_auto _ _ _
            (@Obj.instAllLegal G κ C) V q106 :); have q111 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q106) q110) (Plot.app (lt q106) q109) :); have q112 := (Plot.app (Plot.app (@Sector.legal_see G κ C q106) q110) (Plot.app
            (lt q106) q109) :); have q113 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ({i}) q106 :); have q114 := (Plot.app (@legal_ieval_const q106.obj q92.obj q107 q106) (plot_id q106) :); have q115 := (Plot.app (Plot.app
            (lx q106) q113) (Plot.app (Plot.asLegal q94 q106) q114) :); have q116 := (Plot.app (Plot.app (@legal_e G κ C q106) q111) (Plot.app q112 q115) :); have q117 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ∅ q106 :);
            have q118 := (Plot.app (Plot.app (lx q106) q117) (Plot.app (Plot.asLegal q94 q106) q114) :); (Plot.app q116 (Plot.app q112 q118) :) :); have q120 := (@plot_fun q92 (fun i => NSA.Obj.El K) (fun i x => Scale.R G) q4 q79 (fun i =>
            instLawElInternalSpaceDyn K) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 i_2 => e (Sector.see (t i_2) (X {i} (q93 i_1))) (Sector.see (t i_2) (X ∅ (q93 i_1)))) q119 :); (Plot.app q105 q120 :)
          have q122 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q79 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun i_2 => e (Sector.see (t i_2) (X {i} i_1))
            (Sector.see (t i_2) (X ∅ i_1))) q121
          have q123 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q88) (fun i_1 => ravg fun i_2 => e (Sector.see (t i_2) (X {i} i_1)) (Sector.see (t i_2) (X ∅ i_1))) q122
          have q124 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q89 q90 _ (@instSupportSupp (Sea A) q88)
          have q125 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q91 (Sums.mul_left _ p q123) True.intro q0)); intro; unfold Y F e
      rw [Flag.d_sq_pi]; exact sum_card (lf := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5; exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (Plot.app (Plot.app
        (Sector.legal_obj J) (legal_auto V J)) (Plot.app (lt J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app (lt J) ‹Plot x›)) (legal_auto (X {i} p4_5) J))) (Plot.app (Plot.app (Plot.app
        (Sector.legal_see J) (legal_auto V J)) (Plot.app (lt J) ‹Plot x›)) (legal_auto (X ∅ p4_5) J)))) _
    unfold Small; rw [eq,mul_div_mul_left _ _ pn.ne']; exact r.signal
  intro a b c d away
  have eq : gap (Y a) (Y b) (Y c) (Y d) = p * ravg (fun j => rock X a b c d (t j)) := by
    unfold rock; rw [ravg_swap (hf := by exact fun I => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_quadGap J_1) (Plot.app (Plot.app (Sector.legal_obj J_1)
                                           (legal_auto V J_1)) (Plot.app (lt J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J_1)
                                           (legal_auto V J_1)) (Plot.app (lt J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (lx J_1) (legal_auto a J_1)) ‹Plot x_1›)))
                                           (Plot.app (Plot.app (Plot.app (Sector.legal_see J_1) (legal_auto V J_1)) (Plot.app (lt J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app
                                           (Plot.app (lx J_1) (legal_auto b J_1)) ‹Plot x_1›))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J_1) (legal_auto V J_1)) (Plot.app (lt J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                           (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (lx J_1) (legal_auto c J_1)) ‹Plot x_1›))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J_1) (legal_auto V J_1)) (Plot.app
      (lt J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (lx J_1) (legal_auto d J_1)) ‹Plot x_1›))) _]; unfold gap d2
    (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), e (Y a i) (Y b i) + e (Y b i) (Y c i) + e (Y c i) (Y d i) + e (Y d i) (Y a i) - e (Y a i) (Y c i) - e (Y b i) (Y d i) = p * ravg fun i_1 => Flag.quadGap (Sector.see (t i_1) (X a i)) (Sector.see
       (t i_1) (X b i)) (Sector.see (t i_1) (X c i)) (Sector.see (t i_1) (X d i)) from (by
        rename_i qi1 _ qi2 qi3 _
        set_option backward.isDefEq.respectTransparency false in
        let q4 : (Space.{1}) := internalSpace Dyn
        let q15 := Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))
        let q27 := Flag.space C
        have q79 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q5 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) W q1) :); have q6 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (GermKit.U.standard Type)) K q1 :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Flag.legal_pi G κ C q1) q6) (fun (q7 : NSA.Obj.El q1.obj) => qi2) (plot_proof (fun (q7 : NSA.Obj.El q1.obj) => qi2)) :);
          have q14 := (fun (q9 : Probe) (q10 : NSA.Obj.El (Arr q9.obj q1.obj)) (q11 : NSA.Obj.El q9.obj → NSA.Obj.El K) (q12 : Plot q11) => have q13 := (Plot.app (@Sector.legal_obj G κ C q9) (@legal_auto _ _ _
          (@Obj.instAllLegal G κ C) V q9) :); (Plot.app q13 (Plot.app (lt q9) q12) :) :); have q16 := (@plot_fun q1 (fun i => NSA.Obj.El K) (fun i x => HX.Obj C) q4 q15 (fun i => instLawElInternalSpaceDyn K) (fun i x =>
          instLawProdInternalSpaceDynZoneSpace) (fun i j => Sector.obj (t j)) q14 :); have q26 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q1.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El K) (q20 : Plot q19) =>
          have q21 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q17 :); have q22 := (Plot.app (Plot.app (@Sector.legal_see G κ C q17) q21) (Plot.app (lt q17) q20) :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) a q17 :); have q24 := (Plot.app (@legal_ieval_const q17.obj q1.obj q18 q17) (plot_id q17) :); have q25 := (Plot.app (Plot.app (lx q17) q23) (Plot.app (Plot.asLegal q3 q17) q24) :); (Plot.app q22 q25 :) :);
          have q28 := (@plot_fun q1 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X a (q2 i))) q26 :);
          have q39 := (fun (q29 : NSA.Obj.El q1.obj) (q30 : Probe) => have q37 := (fun (q31 : Probe) (q32 : NSA.Obj.El (Arr q31.obj q30.obj)) (q33 : NSA.Obj.El q31.obj → NSA.Obj.El K) (q34 : Plot q33) => have q35 := (@legal_auto _ _ _
          (@Obj.instAllLegal G κ C) V q31 :); (Plot.app (Plot.app (@Sector.legal_obj G κ C q31) q35) (Plot.app (lt q31) q34) :) :); (@plot_fun q30 (fun i => NSA.Obj.El K) (fun i x => HX.Obj C) q4 q15 (fun i => instLawElInternalSpaceDyn K)
          (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i j => Sector.obj (t j)) q37 :) :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q8 q16) q28) q39 (@plot_proof q1 _ q39) :); have q52 := (fun
          (q41 : NSA.Obj.El q1.obj) (q42 : Probe) => have q50 := (fun (q43 : Probe) (q44 : NSA.Obj.El (Arr q43.obj q42.obj)) (q45 : NSA.Obj.El q43.obj → NSA.Obj.El K) (q46 : Plot q45) => have q47 := (@legal_auto _ _ _
          (@Obj.instAllLegal G κ C) V q43 :); have q48 := (Plot.app (Plot.app (@Sector.legal_see G κ C q43) q47) (Plot.app (lt q43) q46) :); have q49 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (X a (q2 q41)) q43 :);
          (Plot.app q48 q49 :) :); (@plot_fun q42 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X a
          (q2 q41))) q50 :) :); have q53 := (@Plot.app _ _ _ _ _ _ _ _ q40 q52 (@plot_proof q1 _ q52) :); have q63 := (fun (q54 : Probe) (q55 : NSA.Obj.El (Arr q54.obj q1.obj)) (q56 : NSA.Obj.El q54.obj → NSA.Obj.El K) (q57 : Plot q56) =>
          have q58 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q54 :); have q59 := (Plot.app (Plot.app (@Sector.legal_see G κ C q54) q58) (Plot.app (lt q54) q57) :); have q60 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) b q54 :); have q61 := (Plot.app (@legal_ieval_const q54.obj q1.obj q55 q54) (plot_id q54) :); have q62 := (Plot.app (Plot.app (lx q54) q60) (Plot.app (Plot.asLegal q3 q54) q61) :); (Plot.app q59 q62 :) :);
          have q64 := (@plot_fun q1 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X b (q2 i))) q63 :);
          have q65 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q8 q16) q64) q39 (@plot_proof q1 _ q39) :); have q77 := (fun (q66 : NSA.Obj.El q1.obj) (q67 : Probe) => have q75 := (fun (q68 : Probe) (q69 : NSA.Obj.El
          (Arr q68.obj q67.obj)) (q70 : NSA.Obj.El q68.obj → NSA.Obj.El K) (q71 : Plot q70) => have q72 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q68 :); have q73 := (Plot.app (Plot.app (@Sector.legal_see G κ C q68) q72) (Plot.app
          (lt q68) q71) :); have q74 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (X b (q2 q66)) q68 :); (Plot.app q73 q74 :) :); (@plot_fun q67 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i =>
          instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X b (q2 q66))) q75 :) :); have q78 := (@Plot.app _ _ _ _ _ _ _ _ q65 q77 (@plot_proof q1 _ q77) :); (Plot.app (Plot.app q5 q53) q78 :)
        let q80 := Space.witness q4
        have q81 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q80 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Y a i) (Y b i)) q79
        have q82 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
        have q83 := @Scale.instSmallProdObj _ _ _ q82 instSmallRootSheet
        have q84 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
        have q85 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q84)
        have q86 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q83 q85)
        have q87 := @instHFiniteOfTestable _ q86
        have q88 := @tape_nonempty A Reed
        let q89 := HDist.measure (HDist.unif (Sea A))
        have q90 := @HMeasure.slim_of_testable _ q89 q86
        have q91 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
        have q92 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q89) (fun i => e (Y a i) (Y b i)) q81
        have q171 := fun (q93 : Probe) (q94 : NSA.Obj.El q93.obj → NSA.Obj.El (Sea A)) (q95 : Plot q94) => have q96 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) W q93 :); have q97 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) K q93 :); have q99 := (plot_proof (fun (q98 : NSA.Obj.El q93.obj) => qi2) :); have q100 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Flag.legal_pi G κ C q93) q97) (fun (q98 : NSA.Obj.El q93.obj) =>
          qi2) q99 :); have q107 := (fun (q101 : Probe) (q102 : NSA.Obj.El (Arr q101.obj q93.obj)) (q103 : NSA.Obj.El q101.obj → NSA.Obj.El K) (q104 : Plot q103) => have q105 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q101 :);
          (Plot.app (Plot.app (@Sector.legal_obj G κ C q101) q105) (Plot.app (lt q101) q104) :) :); have q108 := (@plot_fun q93 (fun i => NSA.Obj.El K) (fun i x => HX.Obj C) q4 q15 (fun i => instLawElInternalSpaceDyn K) (fun i x =>
          instLawProdInternalSpaceDynZoneSpace) (fun i j => Sector.obj (t j)) q107 :); have q118 := (fun (q109 : Probe) (q110 : NSA.Obj.El (Arr q109.obj q93.obj)) (q111 : NSA.Obj.El q109.obj → NSA.Obj.El K) (q112 : Plot q111) =>
          have q113 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q109 :); have q114 := (Plot.app (Plot.app (@Sector.legal_see G κ C q109) q113) (Plot.app (lt q109) q112) :); have q115 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) b q109 :); have q116 := (Plot.app (@legal_ieval_const q109.obj q93.obj q110 q109) (plot_id q109) :); have q117 := (Plot.app (Plot.app (lx q109) q115) (Plot.app (Plot.asLegal q95 q109) q116) :);
          (Plot.app q114 q117 :) :); have q119 := (@plot_fun q93 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X b
          (q94 i))) q118 :); have q130 := (fun (q120 : NSA.Obj.El q93.obj) (q121 : Probe) => have q128 := (fun (q122 : Probe) (q123 : NSA.Obj.El (Arr q122.obj q121.obj)) (q124 : NSA.Obj.El q122.obj → NSA.Obj.El K) (q125 : Plot q124) =>
          have q126 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q122 :); (Plot.app (Plot.app (@Sector.legal_obj G κ C q122) q126) (Plot.app (lt q122) q125) :) :); (@plot_fun q121 (fun i => NSA.Obj.El K) (fun i x => HX.Obj C) q4 q15
          (fun i => instLawElInternalSpaceDyn K) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i j => Sector.obj (t j)) q128 :) :); have q131 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q100 q108) q119) q130
          (@plot_proof q93 _ q130) :); have q143 := (fun (q132 : NSA.Obj.El q93.obj) (q133 : Probe) => have q141 := (fun (q134 : Probe) (q135 : NSA.Obj.El (Arr q134.obj q133.obj)) (q136 : NSA.Obj.El q134.obj → NSA.Obj.El K)
          (q137 : Plot q136) => have q138 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q134 :); have q139 := (Plot.app (Plot.app (@Sector.legal_see G κ C q134) q138) (Plot.app (lt q134) q137) :); have q140 := (@legal_auto _ _ _
          (@Flag.instAllLegal G κ C V) (X b (q94 q132)) q134 :); (Plot.app q139 q140 :) :); (@plot_fun q133 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x =>
          Flag.instLawSpace) (fun i j => Sector.see (t j) (X b (q94 q132))) q141 :) :); have q144 := (@Plot.app _ _ _ _ _ _ _ _ q131 q143 (@plot_proof q93 _ q143) :); have q145 := (Plot.app (Plot.app (@legal_e G κ C q93) q96) q144 :);
          have q155 := (fun (q146 : Probe) (q147 : NSA.Obj.El (Arr q146.obj q93.obj)) (q148 : NSA.Obj.El q146.obj → NSA.Obj.El K) (q149 : Plot q148) => have q150 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q146 :);
          have q151 := (Plot.app (Plot.app (@Sector.legal_see G κ C q146) q150) (Plot.app (lt q146) q149) :); have q152 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) c q146 :); have q153 := (Plot.app
          (@legal_ieval_const q146.obj q93.obj q147 q146) (plot_id q146) :); have q154 := (Plot.app (Plot.app (lx q146) q152) (Plot.app (Plot.asLegal q95 q146) q153) :); (Plot.app q151 q154 :) :); have q156 := (@plot_fun q93 (fun i =>
          NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X c (q94 i))) q155 :); have q157 := (@Plot.app _ _ _ _ _ _ _ _
          (Plot.app (Plot.app q100 q108) q156) q130 (@plot_proof q93 _ q130) :); have q169 := (fun (q158 : NSA.Obj.El q93.obj) (q159 : Probe) => have q167 := (fun (q160 : Probe) (q161 : NSA.Obj.El (Arr q160.obj q159.obj))
          (q162 : NSA.Obj.El q160.obj → NSA.Obj.El K) (q163 : Plot q162) => have q164 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q160 :); have q165 := (Plot.app (Plot.app (@Sector.legal_see G κ C q160) q164) (Plot.app
          (lt q160) q163) :); have q166 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (X c (q94 q158)) q160 :); (Plot.app q165 q166 :) :); (@plot_fun q159 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27
          (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X c (q94 q158))) q167 :) :); have q170 := (@Plot.app _ _ _ _ _ _ _ _ q157 q169 (@plot_proof q93 _ q169) :); (Plot.app q145 q170 :)
        have q172 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q80 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Y b i) (Y c i)) q171
        have q173 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q89) (fun i => e (Y b i) (Y c i)) q172
        have q252 := fun (q174 : Probe) (q175 : NSA.Obj.El q174.obj → NSA.Obj.El (Sea A)) (q176 : Plot q175) => have q177 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) W q174 :); have q178 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) K q174 :); have q180 := (plot_proof (fun (q179 : NSA.Obj.El q174.obj) => qi2) :); have q181 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Flag.legal_pi G κ C q174) q178) (fun (q179 : NSA.Obj.El q174.obj) =>
          qi2) q180 :); have q188 := (fun (q182 : Probe) (q183 : NSA.Obj.El (Arr q182.obj q174.obj)) (q184 : NSA.Obj.El q182.obj → NSA.Obj.El K) (q185 : Plot q184) => have q186 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q182 :);
          (Plot.app (Plot.app (@Sector.legal_obj G κ C q182) q186) (Plot.app (lt q182) q185) :) :); have q189 := (@plot_fun q174 (fun i => NSA.Obj.El K) (fun i x => HX.Obj C) q4 q15 (fun i => instLawElInternalSpaceDyn K) (fun i x =>
          instLawProdInternalSpaceDynZoneSpace) (fun i j => Sector.obj (t j)) q188 :); have q199 := (fun (q190 : Probe) (q191 : NSA.Obj.El (Arr q190.obj q174.obj)) (q192 : NSA.Obj.El q190.obj → NSA.Obj.El K) (q193 : Plot q192) =>
          have q194 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q190 :); have q195 := (Plot.app (Plot.app (@Sector.legal_see G κ C q190) q194) (Plot.app (lt q190) q193) :); have q196 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) c q190 :); have q197 := (Plot.app (@legal_ieval_const q190.obj q174.obj q191 q190) (plot_id q190) :); have q198 := (Plot.app (Plot.app (lx q190) q196) (Plot.app (Plot.asLegal q176 q190) q197) :);
          (Plot.app q195 q198 :) :); have q200 := (@plot_fun q174 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j)
          (X c (q175 i))) q199 :); have q211 := (fun (q201 : NSA.Obj.El q174.obj) (q202 : Probe) => have q209 := (fun (q203 : Probe) (q204 : NSA.Obj.El (Arr q203.obj q202.obj)) (q205 : NSA.Obj.El q203.obj → NSA.Obj.El K)
          (q206 : Plot q205) => have q207 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q203 :); (Plot.app (Plot.app (@Sector.legal_obj G κ C q203) q207) (Plot.app (lt q203) q206) :) :); (@plot_fun q202 (fun i => NSA.Obj.El K)
          (fun i x => HX.Obj C) q4 q15 (fun i => instLawElInternalSpaceDyn K) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i j => Sector.obj (t j)) q209 :) :); have q212 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
          (Plot.app q181 q189) q200) q211 (@plot_proof q174 _ q211) :); have q224 := (fun (q213 : NSA.Obj.El q174.obj) (q214 : Probe) => have q222 := (fun (q215 : Probe) (q216 : NSA.Obj.El (Arr q215.obj q214.obj))
          (q217 : NSA.Obj.El q215.obj → NSA.Obj.El K) (q218 : Plot q217) => have q219 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q215 :); have q220 := (Plot.app (Plot.app (@Sector.legal_see G κ C q215) q219) (Plot.app
          (lt q215) q218) :); have q221 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (X c (q175 q213)) q215 :); (Plot.app q220 q221 :) :); (@plot_fun q214 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27
          (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X c (q175 q213))) q222 :) :); have q225 := (@Plot.app _ _ _ _ _ _ _ _ q212 q224 (@plot_proof q174 _ q224) :);
          have q226 := (Plot.app (Plot.app (@legal_e G κ C q174) q177) q225 :); have q236 := (fun (q227 : Probe) (q228 : NSA.Obj.El (Arr q227.obj q174.obj)) (q229 : NSA.Obj.El q227.obj → NSA.Obj.El K) (q230 : Plot q229) =>
          have q231 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q227 :); have q232 := (Plot.app (Plot.app (@Sector.legal_see G κ C q227) q231) (Plot.app (lt q227) q230) :); have q233 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) d q227 :); have q234 := (Plot.app (@legal_ieval_const q227.obj q174.obj q228 q227) (plot_id q227) :); have q235 := (Plot.app (Plot.app (lx q227) q233) (Plot.app (Plot.asLegal q176 q227) q234) :);
          (Plot.app q232 q235 :) :); have q237 := (@plot_fun q174 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j)
          (X d (q175 i))) q236 :); have q238 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q181 q189) q237) q211 (@plot_proof q174 _ q211) :); have q250 := (fun (q239 : NSA.Obj.El q174.obj) (q240 : Probe) => have q248 := (fun
          (q241 : Probe) (q242 : NSA.Obj.El (Arr q241.obj q240.obj)) (q243 : NSA.Obj.El q241.obj → NSA.Obj.El K) (q244 : Plot q243) => have q245 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q241 :); have q246 := (Plot.app (Plot.app
          (@Sector.legal_see G κ C q241) q245) (Plot.app (lt q241) q244) :); have q247 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (X d (q175 q239)) q241 :); (Plot.app q246 q247 :) :); (@plot_fun q240 (fun i => NSA.Obj.El K)
          (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X d (q175 q239))) q248 :) :); have q251 := (@Plot.app _ _ _ _ _ _ _ _ q238 q250
          (@plot_proof q174 _ q250) :); (Plot.app q226 q251 :)
        have q253 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q80 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Y c i) (Y d i)) q252
        have q254 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q89) (fun i => e (Y c i) (Y d i)) q253
        have q333 := fun (q255 : Probe) (q256 : NSA.Obj.El q255.obj → NSA.Obj.El (Sea A)) (q257 : Plot q256) => have q258 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) W q255 :); have q259 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) K q255 :); have q261 := (plot_proof (fun (q260 : NSA.Obj.El q255.obj) => qi2) :); have q262 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Flag.legal_pi G κ C q255) q259) (fun (q260 : NSA.Obj.El q255.obj) =>
          qi2) q261 :); have q269 := (fun (q263 : Probe) (q264 : NSA.Obj.El (Arr q263.obj q255.obj)) (q265 : NSA.Obj.El q263.obj → NSA.Obj.El K) (q266 : Plot q265) => have q267 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q263 :);
          (Plot.app (Plot.app (@Sector.legal_obj G κ C q263) q267) (Plot.app (lt q263) q266) :) :); have q270 := (@plot_fun q255 (fun i => NSA.Obj.El K) (fun i x => HX.Obj C) q4 q15 (fun i => instLawElInternalSpaceDyn K) (fun i x =>
          instLawProdInternalSpaceDynZoneSpace) (fun i j => Sector.obj (t j)) q269 :); have q280 := (fun (q271 : Probe) (q272 : NSA.Obj.El (Arr q271.obj q255.obj)) (q273 : NSA.Obj.El q271.obj → NSA.Obj.El K) (q274 : Plot q273) =>
          have q275 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q271 :); have q276 := (Plot.app (Plot.app (@Sector.legal_see G κ C q271) q275) (Plot.app (lt q271) q274) :); have q277 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) d q271 :); have q278 := (Plot.app (@legal_ieval_const q271.obj q255.obj q272 q271) (plot_id q271) :); have q279 := (Plot.app (Plot.app (lx q271) q277) (Plot.app (Plot.asLegal q257 q271) q278) :);
          (Plot.app q276 q279 :) :); have q281 := (@plot_fun q255 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j)
          (X d (q256 i))) q280 :); have q292 := (fun (q282 : NSA.Obj.El q255.obj) (q283 : Probe) => have q290 := (fun (q284 : Probe) (q285 : NSA.Obj.El (Arr q284.obj q283.obj)) (q286 : NSA.Obj.El q284.obj → NSA.Obj.El K)
          (q287 : Plot q286) => have q288 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q284 :); (Plot.app (Plot.app (@Sector.legal_obj G κ C q284) q288) (Plot.app (lt q284) q287) :) :); (@plot_fun q283 (fun i => NSA.Obj.El K)
          (fun i x => HX.Obj C) q4 q15 (fun i => instLawElInternalSpaceDyn K) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i j => Sector.obj (t j)) q290 :) :); have q293 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
          (Plot.app q262 q270) q281) q292 (@plot_proof q255 _ q292) :); have q305 := (fun (q294 : NSA.Obj.El q255.obj) (q295 : Probe) => have q303 := (fun (q296 : Probe) (q297 : NSA.Obj.El (Arr q296.obj q295.obj))
          (q298 : NSA.Obj.El q296.obj → NSA.Obj.El K) (q299 : Plot q298) => have q300 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q296 :); have q301 := (Plot.app (Plot.app (@Sector.legal_see G κ C q296) q300) (Plot.app
          (lt q296) q299) :); have q302 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (X d (q256 q294)) q296 :); (Plot.app q301 q302 :) :); (@plot_fun q295 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27
          (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X d (q256 q294))) q303 :) :); have q306 := (@Plot.app _ _ _ _ _ _ _ _ q293 q305 (@plot_proof q255 _ q305) :);
          have q307 := (Plot.app (Plot.app (@legal_e G κ C q255) q258) q306 :); have q317 := (fun (q308 : Probe) (q309 : NSA.Obj.El (Arr q308.obj q255.obj)) (q310 : NSA.Obj.El q308.obj → NSA.Obj.El K) (q311 : Plot q310) =>
          have q312 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q308 :); have q313 := (Plot.app (Plot.app (@Sector.legal_see G κ C q308) q312) (Plot.app (lt q308) q311) :); have q314 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) a q308 :); have q315 := (Plot.app (@legal_ieval_const q308.obj q255.obj q309 q308) (plot_id q308) :); have q316 := (Plot.app (Plot.app (lx q308) q314) (Plot.app (Plot.asLegal q257 q308) q315) :);
          (Plot.app q313 q316 :) :); have q318 := (@plot_fun q255 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j)
          (X a (q256 i))) q317 :); have q319 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q262 q270) q318) q292 (@plot_proof q255 _ q292) :); have q331 := (fun (q320 : NSA.Obj.El q255.obj) (q321 : Probe) => have q329 := (fun
          (q322 : Probe) (q323 : NSA.Obj.El (Arr q322.obj q321.obj)) (q324 : NSA.Obj.El q322.obj → NSA.Obj.El K) (q325 : Plot q324) => have q326 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q322 :); have q327 := (Plot.app (Plot.app
          (@Sector.legal_see G κ C q322) q326) (Plot.app (lt q322) q325) :); have q328 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (X a (q256 q320)) q322 :); (Plot.app q327 q328 :) :); (@plot_fun q321 (fun i => NSA.Obj.El K)
          (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X a (q256 q320))) q329 :) :); have q332 := (@Plot.app _ _ _ _ _ _ _ _ q319 q331
          (@plot_proof q255 _ q331) :); (Plot.app q307 q332 :)
        have q334 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q80 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Y d i) (Y a i)) q333
        have q335 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q89) (fun i => e (Y d i) (Y a i)) q334
        have q336 := Sums.add _ (Sums.add _ (Sums.add _ q92 q173) q254) q335
        have q415 := fun (q337 : Probe) (q338 : NSA.Obj.El q337.obj → NSA.Obj.El (Sea A)) (q339 : Plot q338) => have q340 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) W q337 :); have q341 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) K q337 :); have q343 := (plot_proof (fun (q342 : NSA.Obj.El q337.obj) => qi2) :); have q344 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Flag.legal_pi G κ C q337) q341) (fun (q342 : NSA.Obj.El q337.obj) =>
          qi2) q343 :); have q351 := (fun (q345 : Probe) (q346 : NSA.Obj.El (Arr q345.obj q337.obj)) (q347 : NSA.Obj.El q345.obj → NSA.Obj.El K) (q348 : Plot q347) => have q349 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q345 :);
          (Plot.app (Plot.app (@Sector.legal_obj G κ C q345) q349) (Plot.app (lt q345) q348) :) :); have q352 := (@plot_fun q337 (fun i => NSA.Obj.El K) (fun i x => HX.Obj C) q4 q15 (fun i => instLawElInternalSpaceDyn K) (fun i x =>
          instLawProdInternalSpaceDynZoneSpace) (fun i j => Sector.obj (t j)) q351 :); have q362 := (fun (q353 : Probe) (q354 : NSA.Obj.El (Arr q353.obj q337.obj)) (q355 : NSA.Obj.El q353.obj → NSA.Obj.El K) (q356 : Plot q355) =>
          have q357 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q353 :); have q358 := (Plot.app (Plot.app (@Sector.legal_see G κ C q353) q357) (Plot.app (lt q353) q356) :); have q359 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) a q353 :); have q360 := (Plot.app (@legal_ieval_const q353.obj q337.obj q354 q353) (plot_id q353) :); have q361 := (Plot.app (Plot.app (lx q353) q359) (Plot.app (Plot.asLegal q339 q353) q360) :);
          (Plot.app q358 q361 :) :); have q363 := (@plot_fun q337 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j)
          (X a (q338 i))) q362 :); have q374 := (fun (q364 : NSA.Obj.El q337.obj) (q365 : Probe) => have q372 := (fun (q366 : Probe) (q367 : NSA.Obj.El (Arr q366.obj q365.obj)) (q368 : NSA.Obj.El q366.obj → NSA.Obj.El K)
          (q369 : Plot q368) => have q370 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q366 :); (Plot.app (Plot.app (@Sector.legal_obj G κ C q366) q370) (Plot.app (lt q366) q369) :) :); (@plot_fun q365 (fun i => NSA.Obj.El K)
          (fun i x => HX.Obj C) q4 q15 (fun i => instLawElInternalSpaceDyn K) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i j => Sector.obj (t j)) q372 :) :); have q375 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
          (Plot.app q344 q352) q363) q374 (@plot_proof q337 _ q374) :); have q387 := (fun (q376 : NSA.Obj.El q337.obj) (q377 : Probe) => have q385 := (fun (q378 : Probe) (q379 : NSA.Obj.El (Arr q378.obj q377.obj))
          (q380 : NSA.Obj.El q378.obj → NSA.Obj.El K) (q381 : Plot q380) => have q382 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q378 :); have q383 := (Plot.app (Plot.app (@Sector.legal_see G κ C q378) q382) (Plot.app
          (lt q378) q381) :); have q384 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (X a (q338 q376)) q378 :); (Plot.app q383 q384 :) :); (@plot_fun q377 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27
          (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X a (q338 q376))) q385 :) :); have q388 := (@Plot.app _ _ _ _ _ _ _ _ q375 q387 (@plot_proof q337 _ q387) :);
          have q389 := (Plot.app (Plot.app (@legal_e G κ C q337) q340) q388 :); have q399 := (fun (q390 : Probe) (q391 : NSA.Obj.El (Arr q390.obj q337.obj)) (q392 : NSA.Obj.El q390.obj → NSA.Obj.El K) (q393 : Plot q392) =>
          have q394 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q390 :); have q395 := (Plot.app (Plot.app (@Sector.legal_see G κ C q390) q394) (Plot.app (lt q390) q393) :); have q396 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) c q390 :); have q397 := (Plot.app (@legal_ieval_const q390.obj q337.obj q391 q390) (plot_id q390) :); have q398 := (Plot.app (Plot.app (lx q390) q396) (Plot.app (Plot.asLegal q339 q390) q397) :);
          (Plot.app q395 q398 :) :); have q400 := (@plot_fun q337 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j)
          (X c (q338 i))) q399 :); have q401 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q344 q352) q400) q374 (@plot_proof q337 _ q374) :); have q413 := (fun (q402 : NSA.Obj.El q337.obj) (q403 : Probe) => have q411 := (fun
          (q404 : Probe) (q405 : NSA.Obj.El (Arr q404.obj q403.obj)) (q406 : NSA.Obj.El q404.obj → NSA.Obj.El K) (q407 : Plot q406) => have q408 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q404 :); have q409 := (Plot.app (Plot.app
          (@Sector.legal_see G κ C q404) q408) (Plot.app (lt q404) q407) :); have q410 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (X c (q338 q402)) q404 :); (Plot.app q409 q410 :) :); (@plot_fun q403 (fun i => NSA.Obj.El K)
          (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X c (q338 q402))) q411 :) :); have q414 := (@Plot.app _ _ _ _ _ _ _ _ q401 q413
          (@plot_proof q337 _ q413) :); (Plot.app q389 q414 :)
        have q416 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q80 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Y a i) (Y c i)) q415
        have q417 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q89) (fun i => e (Y a i) (Y c i)) q416
        have q496 := fun (q418 : Probe) (q419 : NSA.Obj.El q418.obj → NSA.Obj.El (Sea A)) (q420 : Plot q419) => have q421 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) W q418 :); have q422 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) K q418 :); have q424 := (plot_proof (fun (q423 : NSA.Obj.El q418.obj) => qi2) :); have q425 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Flag.legal_pi G κ C q418) q422) (fun (q423 : NSA.Obj.El q418.obj) =>
          qi2) q424 :); have q432 := (fun (q426 : Probe) (q427 : NSA.Obj.El (Arr q426.obj q418.obj)) (q428 : NSA.Obj.El q426.obj → NSA.Obj.El K) (q429 : Plot q428) => have q430 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q426 :);
          (Plot.app (Plot.app (@Sector.legal_obj G κ C q426) q430) (Plot.app (lt q426) q429) :) :); have q433 := (@plot_fun q418 (fun i => NSA.Obj.El K) (fun i x => HX.Obj C) q4 q15 (fun i => instLawElInternalSpaceDyn K) (fun i x =>
          instLawProdInternalSpaceDynZoneSpace) (fun i j => Sector.obj (t j)) q432 :); have q443 := (fun (q434 : Probe) (q435 : NSA.Obj.El (Arr q434.obj q418.obj)) (q436 : NSA.Obj.El q434.obj → NSA.Obj.El K) (q437 : Plot q436) =>
          have q438 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q434 :); have q439 := (Plot.app (Plot.app (@Sector.legal_see G κ C q434) q438) (Plot.app (lt q434) q437) :); have q440 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) b q434 :); have q441 := (Plot.app (@legal_ieval_const q434.obj q418.obj q435 q434) (plot_id q434) :); have q442 := (Plot.app (Plot.app (lx q434) q440) (Plot.app (Plot.asLegal q420 q434) q441) :);
          (Plot.app q439 q442 :) :); have q444 := (@plot_fun q418 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j)
          (X b (q419 i))) q443 :); have q455 := (fun (q445 : NSA.Obj.El q418.obj) (q446 : Probe) => have q453 := (fun (q447 : Probe) (q448 : NSA.Obj.El (Arr q447.obj q446.obj)) (q449 : NSA.Obj.El q447.obj → NSA.Obj.El K)
          (q450 : Plot q449) => have q451 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q447 :); (Plot.app (Plot.app (@Sector.legal_obj G κ C q447) q451) (Plot.app (lt q447) q450) :) :); (@plot_fun q446 (fun i => NSA.Obj.El K)
          (fun i x => HX.Obj C) q4 q15 (fun i => instLawElInternalSpaceDyn K) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i j => Sector.obj (t j)) q453 :) :); have q456 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
          (Plot.app q425 q433) q444) q455 (@plot_proof q418 _ q455) :); have q468 := (fun (q457 : NSA.Obj.El q418.obj) (q458 : Probe) => have q466 := (fun (q459 : Probe) (q460 : NSA.Obj.El (Arr q459.obj q458.obj))
          (q461 : NSA.Obj.El q459.obj → NSA.Obj.El K) (q462 : Plot q461) => have q463 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q459 :); have q464 := (Plot.app (Plot.app (@Sector.legal_see G κ C q459) q463) (Plot.app
          (lt q459) q462) :); have q465 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (X b (q419 q457)) q459 :); (Plot.app q464 q465 :) :); (@plot_fun q458 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27
          (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X b (q419 q457))) q466 :) :); have q469 := (@Plot.app _ _ _ _ _ _ _ _ q456 q468 (@plot_proof q418 _ q468) :);
          have q470 := (Plot.app (Plot.app (@legal_e G κ C q418) q421) q469 :); have q480 := (fun (q471 : Probe) (q472 : NSA.Obj.El (Arr q471.obj q418.obj)) (q473 : NSA.Obj.El q471.obj → NSA.Obj.El K) (q474 : Plot q473) =>
          have q475 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q471 :); have q476 := (Plot.app (Plot.app (@Sector.legal_see G κ C q471) q475) (Plot.app (lt q471) q474) :); have q477 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) d q471 :); have q478 := (Plot.app (@legal_ieval_const q471.obj q418.obj q472 q471) (plot_id q471) :); have q479 := (Plot.app (Plot.app (lx q471) q477) (Plot.app (Plot.asLegal q420 q471) q478) :);
          (Plot.app q476 q479 :) :); have q481 := (@plot_fun q418 (fun i => NSA.Obj.El K) (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j)
          (X d (q419 i))) q480 :); have q482 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q425 q433) q481) q455 (@plot_proof q418 _ q455) :); have q494 := (fun (q483 : NSA.Obj.El q418.obj) (q484 : Probe) => have q492 := (fun
          (q485 : Probe) (q486 : NSA.Obj.El (Arr q485.obj q484.obj)) (q487 : NSA.Obj.El q485.obj → NSA.Obj.El K) (q488 : Plot q487) => have q489 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q485 :); have q490 := (Plot.app (Plot.app
          (@Sector.legal_see G κ C q485) q489) (Plot.app (lt q485) q488) :); have q491 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (X d (q419 q483)) q485 :); (Plot.app q490 q491 :) :); (@plot_fun q484 (fun i => NSA.Obj.El K)
          (fun i x => Obj.Flag (Sector.obj (t x))) q4 q27 (fun i => instLawElInternalSpaceDyn K) (fun i x => Flag.instLawSpace) (fun i j => Sector.see (t j) (X d (q419 q483))) q492 :) :); have q495 := (@Plot.app _ _ _ _ _ _ _ _ q482 q494
          (@plot_proof q418 _ q494) :); (Plot.app q470 q495 :)
        have q497 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q80 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Y b i) (Y d i)) q496
        have q498 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q89) (fun i => e (Y b i) (Y d i)) q497
        have q507 := @instHFiniteOfTestable _ (@Scale.Small.testable _ _ qi2)
        have q533 := fun (q499 : Probe) (q500 : NSA.Obj.El q499.obj → NSA.Obj.El (Sea A)) (q501 : Plot q500) => have q502 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) K q499 :); have q504 := (fun
          (q503 : NSA.Obj.El q499.obj) => @Scale.Small.testable _ _ qi2 :); have q505 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q499) q502) q504 (plot_proof q504) :); have q508 := (plot_proof (fun
          (q506 : NSA.Obj.El q499.obj) => q507) :); have q509 := (@Plot.app _ _ _ _ _ _ _ _ q505 (fun (q506 : NSA.Obj.El q499.obj) => q507) q508 :); have q511 := (plot_proof (fun (q510 : NSA.Obj.El q499.obj) => qi3) :);
          have q512 := (@Plot.app _ _ _ _ _ _ _ _ q509 (fun (q510 : NSA.Obj.El q499.obj) => qi3) q511 :); have q531 := (fun (q513 : Probe) (q514 : NSA.Obj.El (Arr q513.obj q499.obj)) (q515 : NSA.Obj.El q513.obj → NSA.Obj.El K)
          (q516 : Plot q515) => have q517 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q513 :); have q518 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q513) q517) (Plot.app (lt q513) q516) :); have q519 := (Plot.app (Plot.app
          (@Sector.legal_see G κ C q513) q517) (Plot.app (lt q513) q516) :); have q520 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) a q513 :); have q521 := (Plot.app (@legal_ieval_const q513.obj q499.obj q514 q513)
          (plot_id q513) :); have q522 := (Plot.app (Plot.app (lx q513) q520) (Plot.app (Plot.asLegal q501 q513) q521) :); have q523 := (Plot.app (Plot.app (@Flag.legal_quadGap G κ C q513) q518) (Plot.app q519 q522) :);
          have q524 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) b q513 :); have q525 := (Plot.app (Plot.app (lx q513) q524) (Plot.app (Plot.asLegal q501 q513) q521) :); have q526 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) c q513 :); have q527 := (Plot.app (Plot.app (lx q513) q526) (Plot.app (Plot.asLegal q501 q513) q521) :); have q528 := (Plot.app (Plot.app q523 (Plot.app q519 q525)) (Plot.app q519 q527) :);
          have q529 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) d q513 :); have q530 := (Plot.app (Plot.app (lx q513) q529) (Plot.app (Plot.asLegal q501 q513) q521) :); (Plot.app q528 (Plot.app q519 q530) :) :);
          have q532 := (@plot_fun q499 (fun i => NSA.Obj.El K) (fun i x => Scale.R G) q4 q80 (fun i => instLawElInternalSpaceDyn K) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.quadGap (Sector.see (t i_1) (X a
          (q500 i))) (Sector.see (t i_1) (X b (q500 i))) (Sector.see (t i_1) (X c (q500 i))) (Sector.see (t i_1) (X d (q500 i)))) q531 :); (Plot.app q512 q532 :)
        have q534 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q80 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.quadGap (Sector.see (t i_1) (X a i))
          (Sector.see (t i_1) (X b i)) (Sector.see (t i_1) (X c i)) (Sector.see (t i_1) (X d i))) q533
        have q535 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q89) (fun i => ravg fun i_1 => Flag.quadGap (Sector.see (t i_1) (X a i)) (Sector.see (t i_1) (X b i)) (Sector.see (t i_1) (X c i))
          (Sector.see (t i_1) (X d i))) q534
        have q536 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q90 q91 _ (@instSupportSupp (Sea A) q89)
        have q537 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.sub _ (Sums.sub _ q336 q417) q498) (Sums.mul_left _ p q535) True.intro q0)); intro x
    change (Y a x).quadGap _ _ _ = _
    unfold Y F; rw [Flag.quadGap_pi]; exact sum_card (lf := by exact fun I => plot_fun fun J r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_quadGap J) (Plot.app (Plot.app (Sector.legal_obj J) (legal_auto V J))
                                                                 (Plot.app (lt J) ‹Plot x_1›))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app (lt J) ‹Plot x_1›)) (legal_auto (X a x) J))) (Plot.app (Plot.app
                                                                 (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app (lt J) ‹Plot x_1›)) (legal_auto (X b x) J))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J))
                                                                 (Plot.app (lt J) ‹Plot x_1›)) (legal_auto (X c x) J))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app (lt J) ‹Plot x_1›)) (legal_auto
      (X d x) J))) _
  unfold Small; rw [eq,mul_div_mul_left _ _ pn.ne']; exact r.flat _ _ _ _ away
