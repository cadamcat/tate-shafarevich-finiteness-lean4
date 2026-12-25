-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Fall

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

variable {n : ℕˢ} {I J : NSA.Obj.{0}} [Nonempty I] [Nonempty J]
variable [Testable I] [Testable J] [Testable (Draw n J)] [Testable (Toss n)]

theorem edge_nonneg (g : Net I J) {Y : I → V.Flag} (ly : Legal Y) :
    0 ≤ edge g Y := by
  unfold edge; (suffices q0 : ∀ (i : NSA.Obj.El J), 0 ≤ ravg fun i_1 => Flag.d (Y i_1) (Y (HEquiv.eval (ieval g i) i_1)) ^ 2 from (by
                   rename_i qi1 qi2 qi3 qi4
                   set_option backward.isDefEq.respectTransparency false in
                   have q1 := @instHFiniteOfTestable _ qi4
                   have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif J)) qi4
                   have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                   have q25 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                   have q35 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El J) (q6 : Plot q5) => have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q4 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                     (@legal_ravg G q4) q7) (fun (q8 : NSA.Obj.El q4.obj) => qi3) (plot_proof (fun (q8 : NSA.Obj.El q4.obj) => qi3)) :); have q11 := (fun (q10 : NSA.Obj.El q4.obj) => @instHFiniteOfTestable _ qi3 :);
                     have q12 := (@Plot.app _ _ _ _ _ _ _ _ q9 q11 (plot_proof q11) :); have q14 := (plot_proof (fun (q13 : NSA.Obj.El q4.obj) => qi1) :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ q12 (fun (q13 : NSA.Obj.El q4.obj) =>
                     qi1) q14 :); have q33 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q4.obj)) (q18 : NSA.Obj.El q16.obj → NSA.Obj.El I) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q16 :);
                     have q21 := (Plot.app (Plot.app (@Flag.legal_d G κ C q16) q20) (Plot.app (ly q16) q19) :); have q24 := (fun (q22 : NSA.Obj.El q16.obj) => @HEquiv.eval._proof_1 I I (ieval g (q5 (ieval q17 q22))) (q18 q22) :);
                     have q26 := (@legal_auto _ _ _ q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                     (GermKit.U.standard Type) Transfer.Prog.empty I) I) q16 :); have q27 := (Plot.app (@legal_ieval_const q16.obj q4.obj q17 q16) (plot_id q16) :); have q28 := (Plot.app (@legal_ieval_const J (HPerm I) g q16) (Plot.app
                     (Plot.asLegal q6 q16) q27) :); have q29 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q26 q28 :); have q30 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q29 q19 :); have q31 := (@Plot.app _ _ _ _ _ _ _ _
                     (ly q16) (fun i => HEquiv.eval (ieval g (q5 (ieval q17 i))) (q18 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q30) :); (Plot.app (@Scale.legal_pow G 2 q16) (Plot.app q21 q31) :) :); have q34 := (@plot_fun q4 (fun i =>
                     NSA.Obj.El I) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (Y i_1) (Y
                     (HEquiv.eval (ieval g (q5 i)) i_1)) ^ 2 :) q33 :); (Plot.app q15 q34 :)
                   have q36 := @instHFiniteOfTestable _ qi3
                   have q37 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 =>
                     Flag.d (Y i_1) (Y (HEquiv.eval (ieval g i) i_1)) ^ 2 :) q35
                   have q38 := @instModMassMeasure J G (HDist.unif J)
                   have q39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval (HDist.measure (HDist.unif J))) (fun i => ravg fun i_1 => Flag.d (Y i_1) (Y (HEquiv.eval (ieval g i) i_1)) ^ 2 :) q37
                   have q40 := @instSupportSupp J (HDist.measure (HDist.unif J))
                   have q41 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q38 _ q40
                   have q42 := @Scale.instIsStrictOrderedRingR G
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q39 True.intro q0)); intro; 
                                 (suffices q0 : (by rename_i qi1 _ qi2 _ qi3; exact (∀ (i : NSA.Obj.El I), 0 ≤ Flag.d (Y i) (Y (HEquiv.eval (ieval g qi3) i)) ^ 2) : Prop) from (by
                                     rename_i qi1 _ qi2 _ qi3
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q1 := @instHFiniteOfTestable _ qi2
                                     have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi2
                                     have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                                     have q10 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                                     have q15 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (Plot.app (@Flag.legal_d G κ C q4) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q4) :); have q9 := (fun
                                       (q8 : NSA.Obj.El q4.obj) => @HEquiv.eval._proof_1 I I (ieval g qi3) (q5 q8) :); have q11 := (@legal_auto _ _ _ q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2)
                                       (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I)
                                       (ieval g qi3)) q4 :); have q12 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q11 q6 :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (ly q4) (fun i => HEquiv.eval (ieval g qi3) (q5 i))
                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); (Plot.app (@Scale.legal_pow G 2 q4) (Plot.app (Plot.app q7 (Plot.app (ly q4) q6)) q13) :)
                                     have q16 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                       (fun i => Flag.d (Y i) (Y (HEquiv.eval (ieval g qi3) i)) ^ 2 :) q15
                                     have q17 := @instModMassMeasure I G (HDist.unif I)
                                     have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => Flag.d (Y i) (Y (HEquiv.eval (ieval g qi3) i)) ^ 2 :) q16
                                     have q19 := @instSupportSupp I (HDist.measure (HDist.unif I))
                                     have q20 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q17 _ q19
                                     have q21 := @Scale.instIsStrictOrderedRingR G
                                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q18 True.intro q0)); intro; positivity

theorem power_law (c : Clock G) (fail : ¬ Port c V)
    (dim : V.dim = 1) (go : Gossip V)
    (r : Room c I (Route n J)) (p : (1:ℝˢ) ≤ n)
    (m : G.Mod n) (hn : n ≤ iterCap)
    (g : Net I J) :
    ∃ X : I → V.Flag, Legal X ∧ (∀ i, (X i).Within 0 1) ∧
      (¬ variance X ≤ₐ[c.d] 0) ∧
      G.res n * edge g X ≤ 100 * variance X := by
  let q := power (n := n) g
  obtain ⟨X,lx,wx,v⟩ := r.witness fail q
  have nn := edge_nonneg q lx
  let N := G.res n
  let W := variance X
  have w : ¬ W ≤ₐ[c.d] 0 := by unfold W; (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qqi1 qqi2 qqi3 _ qqi4 qqi5
                                          let qq3 := max (variance X - 0) 0
                                          have qq5 := @Scale.instIsStrictOrderedRingR G
                                          let qq6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq5 }
                                          let qq7 := Tropic.Step.one qq6
                                          have qq10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
                                          have qq11 := @testable_prod _ _ qqi4 qqi5
                                          have qq12 := @instNonemptyElProdObj _ _ (@instNonemptyElArr (HFin n) _ qqi2) (@packet_nonempty (HFin n))
                                          let qq13 := variance X - 50 * edge q X
                                          let qq14 := max qq13 0
                                          let qq15 := Tropic.Op.sub qq6 qq14 (Tropic.Step.zero qq6)
                                          let qq16 : (Tropic.Basis qq6) := { base := 121, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq3) (Tropic.fork qq6 1 (fun h => qq7) fun h => qq14)) (Tropic.fork qq6 3
                                                                               (fun h => qq15) (Tropic.fork qq6 4 (fun h => variance X - 0) fun h => Tropic.Step.zero qq6))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => variance X)
                                            (Tropic.fork qq6 7 (fun h => Tropic.Op.sub qq6 qq3 (variance X - 0)) fun h => 50 * edge q X)) (Tropic.fork qq6 9 (fun h => edge q X) (Tropic.fork qq6 10 (fun h => qq13) fun h =>
                                            Tropic.Op.sub qq6 qq14 qq13))) }
                                          have qq17 := Tropic.spot_intro qq6 qq16 7 (Tropic.Op.sub qq6 qq3 (variance X - 0)) 121 rfl rfl
                                          have qq18 := Tropic.spot_intro qq6 qq16 4 (variance X - 0) 121 rfl rfl
                                          have qq19 := Tropic.Lin.radd _ _ _ _ qq17 _ _ qq18 _ _ (Tropic.spot_intro qq6 qq16 0 qq3 121 rfl rfl) (Tropic.Op.subRow qq6 qq3 (variance X - 0))
                                          have qq20 := Tropic.spot_intro qq6 qq16 8 (50 * edge q X) 121 rfl rfl
                                          have qq21 := Tropic.spot_intro qq6 qq16 9 (edge q X) 121 rfl rfl
                                          have qq22 := Tropic.Op.scaleMul qq6 50 (edge q X) (50 * edge q X) 1 50 rfl (Tropic.Op.castRow qq6 50)
                                          have qq23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq19) _ (Tropic.Lin.rscale _ _ _ _ qq20 _ _ qq21 _ _ qq22)
                                          have qq24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 _ _ _ (@Tropic.spot_intro qq6 _ 4 _ 121 rfl rfl) _ _ (@Tropic.spot_intro qq6 _ 5 _ 121 rfl rfl) _ _
                                            (@Tropic.spot_intro qq6 _ 6 _ 121 rfl rfl) (@Tropic.Op.subRow qq6 _ _)) _ qq23
                                          have qq25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 qq16 _ _ (@Tropic.spot_intro qq6 qq16 11 _ 121 rfl rfl) qq13 _ (@Tropic.spot_intro qq6 qq16 10 qq13 121 rfl rfl) qq14 _
                                            (@Tropic.spot_intro qq6 qq16 2 qq14 121 rfl rfl) (@Tropic.Op.subRow qq6 qq14 qq13)) _ (@Tropic.Lin.rzNeg qq6 qq16 _ (@Tropic.Lin.radd qq6 qq16 qq15 _
                                            (@Tropic.spot_intro qq6 qq16 3 qq15 121 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq16 5 _ 121 rfl rfl) qq14 _ (@Tropic.spot_intro qq6 qq16 2 qq14 121 rfl rfl) (@Tropic.Op.subRow qq6 qq14 _)))
                                          have qq26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq16 _ (@Tropic.Lin.radd qq6 qq16 qq13 _ (@Tropic.spot_intro qq6 qq16 10 qq13 121 rfl rfl) _ _ qq20 _ _
                                            (@Tropic.spot_intro qq6 qq16 6 _ 121 rfl rfl) (@Tropic.Op.subRow qq6 _ _))) _ qq25
                                          have qq27 := Tropic.Lin.ofZero _ _ true qq15 _ (Tropic.Lin.rzPlus _ _ _ qq24 _ qq26)
                                          have qq30 := Tropic.Lin.ofGood _ _ true qq15 false _ _ qq21 nn
                                          have qq31 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 121 9)) qq30 50
                                          let qq34 := Tropic.Step.two qq6
                                          have qq35 := Tropic.Lin.ofZero _ _ false qq14 _ (@Tropic.Lin.rzNeg qq6 qq16 _ (@Tropic.Lin.radd qq6 qq16 qq15 _ (@Tropic.spot_intro qq6 qq16 3 qq15 121 rfl rfl) _ _
                                            (@Tropic.spot_intro qq6 qq16 5 _ 121 rfl rfl) qq14 _ (Tropic.spot_intro qq6 qq16 2 qq14 121 rfl rfl) (@Tropic.Op.subRow qq6 qq14 _)))
                                          have qq36 := Tropic.spot_intro qq6 qq16 5 (Tropic.Step.zero qq6) 121 rfl rfl
                                          have qq37 := Tropic.Lin.ofGood _ _ false qq14 false _ _ qq36 rfl
                                          have qq42 := fun (qq40 : ¬Tropic.Cmp qq6 (Scale.res G (hnatCast (Clock.q c))) qq7 qq14) => @Iff.mp _ (¬¬Grow (Clock.d c) 1 qq14) (@Iff.refl _) v (@Iff.mpr _ _ (@Iff.refl _) qq40)
                                          have qq52 := Tropic.Op.maxX qq6 (variance X - 0) (Tropic.Step.zero qq6)
                                          have qq53 := Tropic.Lin.ofGood _ _ true qq15 false _ _ qq17 qq52
                                          have qq63 := Tropic.Mag.rootMark qq6 (Scale.res G (hnatCast (Clock.q c)))
                                          have qq66 := Tropic.checked qq6 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 121 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 121 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 3))))))) 121 rfl rfl
                                          have qq68 := fun (qq1 : ¬¬AlmostLE (Clock.d c) (variance X) 0) => have qq4 := (fun (qq2 : ¬¬Grow (Clock.d c) 1 qq3) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq2) :); have qq8 := (@Iff.mp _
                                            (¬Tropic.Cmp qq6 (Scale.res G (hnatCast (Clock.q c))) qq7 qq3) (@Iff.refl _) (Classical.byContradiction qq4) :); have qq43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq42)
                                            (Tropic.Step.cmp_z _ _ _ _ qq8) :); have qq45 := (fun (qq33 : ¬Tropic.Cmp qq6 qq34 qq14 qq15) => have qq38 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                            (Tropic.spot_intro qq6 qq16 3 qq15 121 rfl rfl) qq33 :); have qq39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 121 5)) qq37 (Tropic.Pack.spot (Nat.pow 121 3)) qq38 :);
                                            (Tropic.Lin.finish qq6 qq16 false qq14 false (Tropic.Pack.spot (Nat.pow 121 2)) (Tropic.spot_intro qq6 qq16 2 qq14 121 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 3)) (Tropic.Pack.spot (Nat.pow 121 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 121 5)) (Tropic.Pack.spot (Nat.pow 121 3)))) (Tropic.Lin.plus _ _ _ _ _ qq35 _ qq39) 0 (@Tropic.checked qq6 qq16 _ 121 rfl rfl) qq43 :) :); have qq48 := (fun
                                            (qq32 : ¬Tropic.Good qq6 false false (Tropic.Op.sub qq6 qq14 qq13)) => have qq46 := (Tropic.Op.maxComp qq6 qq13 (Tropic.Step.zero qq6) qq32 :); (Tropic.Step.cmp_link _ _ _ _
                                            (Classical.byContradiction qq45) qq43 qq46 :) :); have qq49 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq48) :); have qq50 := (Tropic.Lin.ofGood _ _ _ qq15 _ _ _
                                            (@Tropic.spot_intro qq6 qq16 11 _ 121 rfl rfl) qq49 :); have qq51 := (Tropic.Lin.plus _ _ _ _ _ qq31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 11))) qq50 :);
                                            have qq54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 121 7)) qq53 _ qq51 :); have qq58 := (fun (qq55 : Tropic.Good qq6 true true qq15) => have qq56 := (Tropic.Step.sign_zero _ qq15
                                            (Tropic.Op.maxY qq6 qq13 (Tropic.Step.zero qq6)) qq55 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq45) qq43 qq56 :) :); have qq60 := (fun
                                            (qq9 : ¬Tropic.Promo qq6 true qq15 qq3) => have qq28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 0 qq3 121 rfl rfl) qq9 :); have qq29 := (Tropic.Lin.plus _ _ _ _ _ qq27
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 0))) qq28 :); (Tropic.Lin.finish qq6 qq16 true qq15 true (Tropic.Pack.spot (Nat.pow 121 3)) (@Tropic.spot_intro qq6 _ 3 qq15 121 rfl rfl)
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 4)) (Tropic.Pack.spot (Nat.pow 121 5))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 121 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 7)) (Tropic.Pack.spot (Nat.pow 121 4)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 0))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                            (Nat.pow 121 9)) 50))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 10)) (Tropic.Pack.spot (Nat.pow 121 8))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 121 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 11)) (Tropic.Pack.spot (Nat.pow 121 10))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 121 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 3)) (Tropic.Pack.spot (Nat.pow 121 5))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 121 2)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 7)) (Tropic.Pack.plus (Tropic.Pack.times
                                            (Tropic.Pack.spot (Nat.pow 121 9)) 50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 11)))))) (Tropic.Lin.plus _ _ _ _ _ qq29 _ qq54) 0 (@Tropic.checked qq6 qq16 _ 121 rfl rfl) qq58 :) :);
                                            have qq61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq60) :); have qq62 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq45) qq43 :);
                                            have qq64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 1 qq7 121 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 2 qq14 121 rfl rfl) (Classical.byContradiction qq42)
                                            (Tropic.Step.cmp_z _ _ _ _ qq8) qq63 :); have qq65 := (Tropic.Mag.plus _ _ _ _ qq64 _ (@Tropic.Mag.plus qq6 qq16 _ _ (@Tropic.Mag.weak qq6 qq16 _ qq34 qq14 _
                                            (Tropic.spot_intro qq6 qq16 2 qq14 121 rfl rfl) qq15 _ (Tropic.spot_intro qq6 qq16 3 qq15 121 rfl rfl) (Classical.byContradiction qq45) qq43 (@Tropic.Mag.twoMark qq6 _)) _
                                            (@Tropic.Mag.weak qq6 qq16 _ qq34 qq15 _ (Tropic.spot_intro qq6 qq16 3 qq15 121 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq16 0 qq3 121 rfl rfl) qq61 qq62 (@Tropic.Mag.twoMark qq6 _))) :);
                                            have qq67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 0 qq3 121 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 1 qq7 121 rfl rfl) qq8
                                            (Tropic.Step.cmp_link _ qq34 _ _ qq61 qq62) _ qq65 qq66 :); (Tropic.Mag.finish _ _ qq67 :)
                                          exact Classical.byContradiction qq68)
  have wp : 0 < W := by (set_option backward.isDefEq.respectTransparency false in
                         have qq2 := @Scale.instIsStrictOrderedRingR G
                         let qq3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq2 }
                         let qq4 := max (W - 0) 0
                         let qq5 := Tropic.Step.zero qq3
                         let qq6 := Tropic.Op.sub qq3 qq4 qq5
                         let qq7 : (Tropic.Basis qq3) := { base := 15, env := Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => W - 0) (Tropic.fork qq3 1 (fun h => qq5) fun h => W)) (Tropic.fork qq3 3 (fun h => Tropic.Op.sub qq3 qq4 (W - 0))
                           (Tropic.fork qq3 4 (fun h => qq4) fun h => qq6)) }
                         have qq8 := Tropic.spot_intro qq3 qq7 3 (Tropic.Op.sub qq3 qq4 (W - 0)) 15 rfl rfl
                         have qq9 := Tropic.Lin.radd _ _ _ _ qq8 _ _ (Tropic.spot_intro qq3 qq7 0 (W - 0) 15 rfl rfl) _ _ (Tropic.spot_intro qq3 qq7 4 qq4 15 rfl rfl) (Tropic.Op.subRow qq3 qq4 (W - 0))
                         have qq10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq7 5 qq6 15 rfl rfl) _ _ (Tropic.spot_intro qq3 qq7 1 qq5 15 rfl rfl) _ _ (Tropic.spot_intro qq3 qq7 4 qq4 15 rfl rfl) (Tropic.Op.subRow qq3 qq4 qq5)
                         have qq11 := Tropic.Lin.rzPlus _ _ _ qq9 _ (Tropic.Lin.rzNeg _ _ _ qq10)
                         have qq12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq7 0 (W - 0) 15 rfl rfl) _ _ (Tropic.spot_intro qq3 qq7 1 qq5 15 rfl rfl) _ _ (Tropic.spot_intro qq3 qq7 2 W 15 rfl rfl) (Tropic.Op.subRow qq3 W qq5)
                         have qq13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq12) _ qq11
                         have qq14 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) qq5)
                         have qq15 := Tropic.Lin.ofGood _ _ _ qq6 _ _ _ (Tropic.spot_intro qq3 qq7 1 qq5 15 rfl rfl) qq14
                         have qq16 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) qq15 2
                         have qq17 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq6 _ qq13) _ qq16
                         let qq25 := Tropic.Step.one qq3
                         have qq27 := fun (qq24 : ¬Tropic.Cmp qq3 (Scale.res G (hnatCast (Clock.q c))) qq25 qq4) => @Iff.mp _ (¬¬Grow (Clock.d c) 1 qq4) (Iff.refl (¬AlmostLE (Clock.d c) W 0)) w (@Iff.mpr _ _ (@Iff.refl _) qq24)
                         have qq30 := fun (qq28 : Tropic.Good qq3 false false qq25) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq28)
                         have qq31 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq27) qq30
                         have qq32 := Tropic.Lin.ofGood _ _ false qq4 false _ _ (Tropic.spot_intro qq3 qq7 1 qq5 15 rfl rfl) rfl
                         have qq36 := Tropic.checked qq3 qq7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 1))) 15 rfl rfl
                         have qq38 := fun (qq23 : ¬Tropic.Cmp qq3 (Tropic.Step.two qq3) qq4 qq6) => have qq33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq3 qq7 5 qq6 15 rfl rfl) qq23 :);
                           have qq34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) qq32 (Tropic.Pack.spot (Nat.pow 15 5)) qq33 :); have qq35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq3 qq7 _ qq4 _
                           (Tropic.Lin.rzNeg _ _ _ qq10)) _ qq34 :); (Tropic.Lin.finish qq3 qq7 false qq4 false (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro qq3 qq7 4 qq4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 5)))) qq35 0 qq36 qq31 :)
                         have qq40 := fun (qq22 : ¬Tropic.Good qq3 false false (Tropic.Op.sub qq3 qq4 (W - 0))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq38) qq31 (Tropic.Op.maxComp qq3 (W - 0) qq5 qq22)
                         have qq41 := Tropic.Step.of_zero _ _ true (Classical.byContradiction qq40)
                         have qq46 := fun (qq43 : Tropic.Good qq3 true true qq6) => have qq44 := (Tropic.Step.sign_zero _ qq6 (Tropic.Op.maxY qq3 (W - 0) qq5) qq43 :);
                           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq38) qq31 qq44 :)
                         have qq48 := fun (qq1 : ¬0 < W) => have qq20 := (fun (qq18 : ¬Tropic.Good qq3 true true W) => have qq19 := (@Iff.mpr (0 < W) (¬Tropic.Good qq3 true true W) (Tropic.Op.ltNot qq3 qq5 W) qq18 :); (qq1 qq19 :) :);
                           have qq21 := (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ (Tropic.spot_intro qq3 qq7 2 W 15 rfl rfl) (Classical.byContradiction qq20) :); have qq42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 15 2))) qq21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq8 qq41) :);
                           (Tropic.Lin.finish qq3 qq7 true qq6 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro _ _ 5 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                              (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ qq17 _ qq42) 0 (@Tropic.checked qq3 qq7 _ 15 rfl rfl) qq46 :)
                         exact Classical.byContradiction qq48)
  have np : 0 < N := by unfold N; (set_option backward.isDefEq.respectTransparency false in
                                   have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                   let qq5 := Tropic.Step.one qq4
                                   let qq6 := Scale.R.val (Scale.res G (hnatCast n))
                                   let qq7 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq6
                                   let qq8 : (Tropic.Basis qq4) := { base := 15, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => hnatCast n - qq6) (Tropic.fork qq4 1 (fun h => qq5) fun h => qq7)) (Tropic.fork qq4 4 (Tropic.fork qq4 3
                                     (fun h => qq6) fun h => Tropic.Step.zero qq4) (Tropic.fork qq4 5 (fun h => Tropic.Op.sub qq4 qq5 (hnatCast n)) fun h => hnatCast n)) }
                                   have qq9 := Tropic.spot_intro qq4 qq8 4 (Tropic.Step.zero qq4) 15 rfl rfl
                                   have qq10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq8 2 qq7 15 rfl rfl) _ _ (Tropic.spot_intro qq4 qq8 3 qq6 15 rfl rfl) _ _ qq9 (Tropic.Op.subRow qq4 (Tropic.Step.zero qq4) qq6)
                                   have qq11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq4 qq8 _ _ (@Tropic.spot_intro qq4 qq8 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq8 6 _ 15 rfl rfl) qq5 _
                                     (@Tropic.spot_intro qq4 qq8 1 qq5 15 rfl rfl) (@Tropic.Op.subRow qq4 qq5 _)) _ (@Tropic.Lin.radd qq4 qq8 _ _ (@Tropic.spot_intro qq4 qq8 0 _ 15 rfl rfl) qq6 _
                                     (Tropic.spot_intro qq4 qq8 3 qq6 15 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq8 6 _ 15 rfl rfl) (@Tropic.Op.subRow qq4 _ qq6))
                                   have qq12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq10) _ qq11
                                   have qq13 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero qq4))
                                   have qq14 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq5 _ qq12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofGood _ _ _ qq5 _ _ _ qq9 qq13)
                                   have qq17 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero qq4))
                                   have qq29 := Tropic.spot_intro qq4 qq8 5 (Tropic.Op.sub qq4 qq5 (hnatCast n)) 15 rfl rfl
                                   have qq30 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 (hnatCast n)) (Tropic.Good qq4 true true (Tropic.Op.sub qq4 qq5 (hnatCast n))) (Tropic.Op.leSub qq4 qq5 (hnatCast n)) p
                                   have qq38 := Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) (Scale.R.val W)
                                   have qq41 := fun (qq37 : Tropic.Good qq4 false false (Scale.R.val W)) => have qq39 := (Tropic.Step.of_zero qq4 (Scale.R.val W) true qq37 :);
                                     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val W)) (¬Tropic.Good qq4 true true (Scale.R.val W)) qq38 (Iff.mp (@RTrop.lt G 0 W) wp) qq39 :)
                                   have qq42 := Tropic.Step.cmp_link qq4 (Scale.v G) (Scale.R.val W) qq5 (@Scale.R.mod G W) qq41
                                   have qq44 := Tropic.spot_intro qq4 qq8 0 (hnatCast n - qq6) 15 rfl rfl
                                   have qq45 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) qq5 (hnatCast n - qq6)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) m)
                                   have qq47 := Tropic.checked qq4 qq8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                   have qq49 := fun (qq1 : ¬0 < Scale.res G (hnatCast n)) => have qq20 := (fun (qq18 : ¬Tropic.Good qq4 true true qq6) => qq1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _
                                     (@Tropic.Op.ltNot qq4 _ qq6) qq18)) :); have qq21 := (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ (Tropic.spot_intro qq4 qq8 3 qq6 15 rfl rfl) (Classical.byContradiction qq20) :);
                                     have qq22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq9 qq17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) qq21 :);
                                     have qq23 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq4 qq8 _ qq7 _ qq10) _ qq22 :); have qq25 := (fun (qq16 : ¬Tropic.Good qq4 true false qq7) => Tropic.Lin.finish qq4 qq8 true qq7 false
                                     (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro qq4 qq8 2 qq7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) qq23 0
                                     (@Tropic.checked qq4 qq8 _ 15 rfl rfl) qq16 :); have qq27 := (fun (qq15 : Tropic.Promo qq4 false qq5 qq7) => Tropic.Step.promo_sign _ _ _ _ qq15 (Classical.byContradiction qq25) :);
                                     have qq28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq4 qq8 2 qq7 15 rfl rfl) qq27 :); have qq35 := (fun (qq2 : ¬Tropic.Promo qq4 true qq5 (hnatCast n - qq6)) =>
                                     have qq31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro qq4 qq8 0 _ 15 rfl rfl) qq2 :); have qq32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
                                     (Tropic.Lin.ofGood _ _ _ qq5 _ _ _ qq29 qq30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) qq31 :); have qq33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) qq28 _ qq32 :);
                                     (Tropic.Lin.finish qq4 qq8 true qq5 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro qq4 _ 1 qq5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))) (Tropic.Lin.plus _ _ _ _ _ qq14 _ qq33) 0
                                     (@Tropic.checked qq4 qq8 _ 15 rfl rfl) (Tropic.Step.pos_one qq4) :) :); have qq36 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq35) :); have qq43 := (Tropic.Step.cmp_link _
                                     (Tropic.Step.two qq4) _ _ qq36 qq42 :); have qq46 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two qq4) _ _ (Tropic.spot_intro qq4 qq8 1 qq5 15 rfl rfl) _ _ qq44 qq36 qq42 (Tropic.Mag.twoMark qq4
                                     (Scale.v G)) :); have qq48 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ (Tropic.spot_intro qq4 qq8 1 qq5 15 rfl rfl) qq45 qq43 _ qq46 qq47 :); (Tropic.Mag.finish _ _ qq48 :)
                                   exact Classical.byContradiction qq49)
  let ε := W / (10000*N)
  have eq : 10000 * N * ε = W := by unfold ε; field_simp
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨Y,h⟩ := Trail.install dim go hn g lx wx ep
  have ly : Legal Y := h.ly
  by_contra! bad
  have price t x : variance (Y t x) ≤ N * edge g (Y t x)/100 + W/1000 := by
    by_cases a : variance (Y t x) ≤ₐ[c.d] 0
    · have b := mul_nonneg np.le (edge_nonneg g (Y := Y t x) (by exact fun I_1 => Plot.app (Plot.app (ly I_1) (legal_auto t I_1)) (legal_auto x I_1)))
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qqi1 qqi2 qqi3 qqi4 _ _
       have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
       have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
       let qq4 := N * edge g (Y t x) / 100 + W / 1000
       let qq5 := W - 0
       let qq6 := max qq5 0
       have qq7 := @Scale.instIsStrictOrderedRingR G
       let qq8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq7 }
       let qq9 := Tropic.Step.zero qq8
       let qq10 := Tropic.Op.sub qq8 qq6 qq9
       let qq11 := Tropic.Op.sub qq8 (variance (Y t x)) qq4
       let qq12 := max (variance (Y t x) - 0) 0
       let qq13 := Tropic.Op.sub qq8 qq6 qq5
       let qq14 : (Tropic.Basis qq8) := { base := 18031, env := Tropic.fork qq8 7 (Tropic.fork qq8 3 (Tropic.fork qq8 1 (Tropic.fork qq8 0 (fun h => qq10) fun h => qq9) (Tropic.fork qq8 2 (fun h => qq6) fun h => N * edge g (Y t x) / 100))
                                            (Tropic.fork qq8 5 (Tropic.fork qq8 4 (fun h => N * edge g (Y t x)) fun h => W / 1000) (Tropic.fork qq8 6 (fun h => W) fun h => qq4))) (Tropic.fork qq8 11 (Tropic.fork qq8 9 (Tropic.fork qq8 8
         (fun h => qq11) fun h => variance (Y t x)) (Tropic.fork qq8 10 (fun h => variance (Y t x) - 0) fun h => Tropic.Op.sub qq8 qq12 (variance (Y t x) - 0))) (Tropic.fork qq8 13 (Tropic.fork qq8 12 (fun h => qq12) fun h => qq5)
         (Tropic.fork qq8 14 (fun h => qq13) fun h => Tropic.Step.one qq8))) }
       have qq15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq8 qq14 0 qq10 18031 rfl rfl) _ _ (Tropic.spot_intro qq8 qq14 1 qq9 18031 rfl rfl) _ _ (Tropic.spot_intro qq8 qq14 2 qq6 18031 rfl rfl) (Tropic.Op.subRow qq8 qq6 qq9)
       have qq16 := Tropic.Lin.ofZero _ _ false qq6 _ (Tropic.Lin.rzNeg _ _ _ qq15)
       have qq17 := Tropic.Lin.ofGood _ _ false qq6 false _ _ (Tropic.spot_intro qq8 qq14 1 qq9 18031 rfl rfl) rfl
       let qq19 := Tropic.Step.two qq8
       let qq21 := Scale.res G (hnatCast (Clock.q c))
       have qq23 := fun (qq20 : ¬Tropic.Cmp qq8 qq21 (Tropic.Step.one qq8) qq6) => @Iff.mp _ (¬¬Grow (Clock.d c) 1 qq6) (Iff.refl (¬AlmostLE (Clock.d c) W 0)) w (@Iff.mpr _ _ (@Iff.refl _) qq20)
       have qq24 := @Iff.mp _ (¬Tropic.Cmp qq8 qq21 (Tropic.Step.one qq8) qq12) (@Iff.refl _) a
       have qq25 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq23) (Tropic.Step.cmp_z _ _ _ _ qq24)
       have qq27 := Tropic.spot_intro qq8 qq14 4 (N * edge g (Y t x)) 18031 rfl rfl
       have qq28 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro qq8 qq14 3 _ 18031 rfl rfl) _ _ qq27 _ _ (@Tropic.Op.scaleMul qq8 _ _ _ 100 1 (@Tropic.Op.flipMul qq8 _ _ _ (@Tropic.Op.divRow qq8 _ _)) (@Tropic.Op.scaleInv qq8 _ 0 99
         (@Tropic.Op.castRow qq8 100)))
       have qq29 := Tropic.spot_intro qq8 qq14 5 (W / 1000) 18031 rfl rfl
       have qq30 := Tropic.Op.flipMul qq8 W (Tropic.Op.inv qq8 1000) (W / 1000) (Tropic.Op.divRow qq8 W 1000)
       have qq31 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow qq8 1000)
       have qq32 := Tropic.Lin.rscale _ _ _ _ qq29 _ _ (Tropic.spot_intro qq8 qq14 6 W 18031 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ qq30 qq31)
       have qq33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ qq28 10) _ qq32
       have qq34 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq8 qq14 _ (@Tropic.Lin.radd qq8 qq14 _ _ (@Tropic.spot_intro qq8 qq14 3 _ 18031 rfl rfl) _ _ qq29 qq4 _ (@Tropic.spot_intro qq8 qq14 7 qq4 18031 rfl rfl) rfl)) 1000
       have qq35 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq8 qq14 _ (@Tropic.Lin.radd qq8 qq14 qq11 _ (Tropic.spot_intro qq8 qq14 8 qq11 18031 rfl rfl) qq4 _ (@Tropic.spot_intro qq8 qq14 7 qq4 18031 rfl rfl) _ _
         (@Tropic.spot_intro qq8 qq14 9 _ 18031 rfl rfl) (@Tropic.Op.subRow qq8 _ qq4))) 1000
       have qq36 := Tropic.Lin.rzPlus _ _ _ qq33 _ (Tropic.Lin.rzPlus _ _ _ qq34 _ qq35)
       have qq37 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq8 qq14 _ (@Tropic.Lin.radd qq8 qq14 _ _ (@Tropic.spot_intro qq8 qq14 11 _ 18031 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq14 10 _ 18031 rfl rfl) qq12 _
         (@Tropic.spot_intro qq8 qq14 12 qq12 18031 rfl rfl) (@Tropic.Op.subRow qq8 qq12 _))) 1000
       have qq38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq8 qq14 _ (@Tropic.Lin.radd qq8 qq14 _ _ (@Tropic.spot_intro qq8 qq14 10 _ 18031 rfl rfl) qq9 _ (Tropic.spot_intro qq8 qq14 1 qq9 18031 rfl rfl) _ _
         (@Tropic.spot_intro qq8 qq14 9 _ 18031 rfl rfl) (@Tropic.Op.subRow qq8 _ qq9)) 1000) _ qq37
       have qq39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq14 _ (@Tropic.Lin.radd qq8 qq14 qq5 _ (@Tropic.spot_intro qq8 qq14 13 qq5 18031 rfl rfl) qq9 _ (Tropic.spot_intro qq8 qq14 1 qq9 18031 rfl rfl) W _
         (Tropic.spot_intro qq8 qq14 6 W 18031 rfl rfl) (@Tropic.Op.subRow qq8 W qq9))) _ (@Tropic.Lin.rzPlus qq8 qq14 _ (@Tropic.Lin.radd qq8 qq14 qq13 _ (@Tropic.spot_intro qq8 qq14 14 qq13 18031 rfl rfl) qq5 _
         (@Tropic.spot_intro qq8 qq14 13 qq5 18031 rfl rfl) qq6 _ (Tropic.spot_intro qq8 qq14 2 qq6 18031 rfl rfl) (@Tropic.Op.subRow qq8 qq6 qq5)) _ (Tropic.Lin.rzNeg _ _ _ qq15))
       have qq40 := Tropic.Lin.rzPlus _ _ _ qq36 _ (Tropic.Lin.rzPlus _ _ _ qq38 _ qq39)
       have qq41 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) qq9)
       have qq42 := Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro qq8 qq14 1 qq9 18031 rfl rfl) qq41
       have qq43 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 18031 1))) qq42 998
       have qq44 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 18031 4)) (Tropic.Lin.ofGood _ _ true qq11 false _ _ qq27 b) 10
       have qq45 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq11 _ qq40) _ (Tropic.Lin.plus _ _ _ _ _ qq43 _ qq44)
       have qq48 := Tropic.spot_intro qq8 qq14 15 (Tropic.Step.one qq8) 18031 rfl rfl
       have qq49 := Tropic.Mag.weak _ _ _ _ _ _ qq48 _ _ (Tropic.spot_intro qq8 qq14 2 qq6 18031 rfl rfl) (Classical.byContradiction qq23) (Tropic.Step.cmp_z _ _ _ _ qq24) (Tropic.Mag.rootMark qq8 qq21)
       have qq53 := Tropic.checked qq8 qq14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 0)) (Tropic.Pack.spot (Nat.pow 18031 1))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 18031 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 1)) (Tropic.Pack.spot (Nat.pow 18031 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 18031 2)) 1))) 18031 rfl rfl
       have qq55 := fun (qq50 : ¬Tropic.Cmp qq8 qq19 qq6 qq10) => have qq51 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq8 qq14 0 qq10 18031 rfl rfl) qq50 :); have qq52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
         (Nat.pow 18031 1)) qq17 (Tropic.Pack.spot (Nat.pow 18031 0)) qq51 :); (Tropic.Lin.finish qq8 qq14 false qq6 false (Tropic.Pack.spot (Nat.pow 18031 2)) (Tropic.spot_intro qq8 qq14 2 qq6 18031 rfl rfl) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 0)) (Tropic.Pack.spot (Nat.pow 18031 1))) (Tropic.Pack.swap
                                                                                  (Tropic.Pack.spot (Nat.pow 18031 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 1)) (Tropic.Pack.spot (Nat.pow 18031 0))))
                                                                                  (Tropic.Lin.plus _ _ _ _ _ qq16 _ qq52) 0 qq53 qq25 :)
       have qq56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq14 2 qq6 18031 rfl rfl) _ _ (Tropic.spot_intro qq8 qq14 0 qq10 18031 rfl rfl) (Classical.byContradiction qq55) qq25 (Tropic.Mag.twoMark qq8 qq21)
       have qq58 := Tropic.Lin.ofGood _ _ _ qq10 _ _ _ (Tropic.spot_intro qq8 qq14 1 qq9 18031 rfl rfl) qq41
       have qq59 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 18031 1))) qq58 998
       have qq60 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 18031 4)) (Tropic.Lin.ofGood _ _ true qq10 false _ _ qq27 b) 10
       have qq61 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq8 qq14 _ qq10 _ qq40) _ (Tropic.Lin.plus _ _ _ _ _ qq59 _ qq60)
       have qq69 := Tropic.Lin.ofGood _ _ true qq10 false _ _ (@Tropic.spot_intro qq8 qq14 11 _ 18031 rfl rfl) (Tropic.Op.maxX qq8 (variance (Y t x) - 0) qq9)
       have qq70 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 18031 11)) qq69 1000
       have qq73 := fun (qq71 : ¬Tropic.Good qq8 false false qq13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq55) qq25 (Tropic.Op.maxComp qq8 qq5 qq9 qq71)
       have qq74 := Tropic.Step.of_zero _ _ true (Classical.byContradiction qq73)
       have qq75 := Tropic.Lin.ofGood _ _ _ qq10 _ _ _ (Tropic.spot_intro qq8 qq14 14 qq13 18031 rfl rfl) qq74
       have qq76 := Tropic.Lin.plus _ _ _ _ _ qq70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 18031 14))) qq75
       have qq81 := fun (qq78 : Tropic.Good qq8 true true qq10) => have qq79 := (Tropic.Step.sign_zero _ qq10 (Tropic.Op.maxY qq8 qq5 qq9) qq78 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq55) qq25 qq79 :)
       have qq84 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq55) qq25
       have qq93 := Tropic.Lin.ofGood _ _ true qq11 false _ _ (@Tropic.spot_intro qq8 qq14 11 _ 18031 rfl rfl) (Tropic.Op.maxX qq8 (variance (Y t x) - 0) qq9)
       have qq94 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 18031 11)) qq93 1000
       have qq96 := Tropic.Lin.ofGood _ _ true qq11 false _ _ (Tropic.spot_intro qq8 qq14 0 qq10 18031 rfl rfl) (Tropic.Op.maxY qq8 qq5 qq9)
       have qq113 := fun (qq1 : ¬variance (Y t x) ≤ qq4) => have qq64 := (fun (qq62 : ¬Tropic.Good qq8 true false qq11) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq8 _ qq4) (@Tropic.Step.sign_cover qq8 qq11 qq62)) :);
         have qq65 := (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ (Tropic.spot_intro qq8 qq14 8 qq11 18031 rfl rfl) (Classical.byContradiction qq64) :); have qq66 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 18031 8)) qq65 1000 :);
         have qq83 := (fun (qq57 : ¬Tropic.Cmp qq8 qq19 qq10 qq12) => have qq67 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq8 qq14 12 qq12 18031 rfl rfl) qq57 :); have qq68 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 18031 12))) qq67 1000 :); have qq77 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq66 _ qq68) _ qq76 :); (Tropic.Lin.finish qq8 qq14 true qq10 true (Tropic.Pack.spot (Nat.pow 18031 0))
         (Tropic.spot_intro qq8 qq14 0 qq10 18031 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
         (Nat.pow 18031 3)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 18031 4)) 1))) 10) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 18031 5)) 1000) (Tropic.Pack.swap (Tropic.Pack.times
         (Tropic.Pack.spot (Nat.pow 18031 6)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 3)) (Tropic.Pack.spot (Nat.pow 18031 5))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 18031 7))))) 1000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 8)) (Tropic.Pack.spot (Nat.pow 18031 7))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 18031 9))))) 1000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 10)) (Tropic.Pack.spot (Nat.pow 18031 1))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 18031 9)))) 1000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 11)) (Tropic.Pack.spot (Nat.pow 18031 10))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 18031 12))))) 1000)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 13)) (Tropic.Pack.spot (Nat.pow 18031 1))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 18031 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 14)) (Tropic.Pack.spot (Nat.pow 18031 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 18031 2)))) (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 0)) (Tropic.Pack.spot (Nat.pow 18031 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 18031 2))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 18031 1))) 998) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 18031 4)) 10))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 18031 8)) 1000) (Tropic.Pack.times
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 18031 12))) 1000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 18031 11)) 1000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 18031 14))))))
         (Tropic.Lin.plus _ _ _ _ _ qq61 _ qq77) 0 (@Tropic.checked qq8 qq14 _ 18031 rfl rfl) qq81 :) :); have qq85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq14 0 qq10 18031 rfl rfl) _ _
         (Tropic.spot_intro qq8 qq14 12 qq12 18031 rfl rfl) (Classical.byContradiction qq83) qq84 (Tropic.Mag.twoMark qq8 qq21) :); have qq86 := (Tropic.Mag.plus _ _ _ _ qq49 _ (Tropic.Mag.plus _ _ _ _ qq56 _ qq85) :); have qq88 := (fun
         (qq47 : ¬Tropic.Good qq8 false false qq12) => have qq87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq14 12 qq12 18031 rfl rfl) _ _ qq48 qq24 qq47 _ qq86 (@Tropic.checked qq8 qq14 _ 18031 rfl rfl) :);
         (Tropic.Mag.finish _ _ qq87 :) :); have qq89 := (Tropic.Step.of_zero qq8 qq12 true (Classical.byContradiction qq88) :); have qq90 := (fun (qq46 : Tropic.Promo qq8 true qq11 qq12) => Tropic.Step.promo_sign _ _ _ _ qq46 qq89 :);
         have qq91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq14 12 qq12 18031 rfl rfl) qq90 :); have qq92 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 18031 12))) qq91 1000 :);
         have qq101 := (fun (qq99 : Tropic.Good qq8 true true qq11) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq8 _ qq4) qq99) :); have qq103 := (fun (qq26 : ¬Tropic.Cmp qq8 qq19 qq11 qq13) =>
         have qq95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq8 qq14 14 qq13 18031 rfl rfl) qq26 :); have qq97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 18031 14))) qq95 (Tropic.Pack.spot
         (Nat.pow 18031 0)) qq96 :); have qq98 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq92 _ qq94) _ qq97 :); (Tropic.Lin.finish qq8 qq14 true qq11 true (Tropic.Pack.spot (Nat.pow 18031 8))
         (Tropic.spot_intro qq8 qq14 8 qq11 18031 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
         (Nat.pow 18031 3)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 18031 4)) 1))) 10) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 18031 5)) 1000) (Tropic.Pack.swap (Tropic.Pack.times
         (Tropic.Pack.spot (Nat.pow 18031 6)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 3)) (Tropic.Pack.spot (Nat.pow 18031 5))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 18031 7))))) 1000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 8)) (Tropic.Pack.spot (Nat.pow 18031 7))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 18031 9))))) 1000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 10)) (Tropic.Pack.spot (Nat.pow 18031 1))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 18031 9)))) 1000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 11)) (Tropic.Pack.spot (Nat.pow 18031 10))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 18031 12))))) 1000)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 13)) (Tropic.Pack.spot (Nat.pow 18031 1))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 18031 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 14)) (Tropic.Pack.spot (Nat.pow 18031 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 18031 2)))) (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 0)) (Tropic.Pack.spot (Nat.pow 18031 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 18031 2))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 18031 1))) 998) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 18031 4)) 10))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 18031 12))) 1000)
         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 18031 11)) 1000)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 18031 14))) (Tropic.Pack.spot (Nat.pow 18031 0))))) (Tropic.Lin.plus _ _ _ _ _ qq45 _ qq98) 999
         (@Tropic.checked qq8 qq14 _ 18031 rfl rfl) qq101 :) :); have qq106 := (fun (qq104 : Tropic.Good qq8 false false qq11) => have qq105 := (@Iff.mpr _ (Tropic.Good qq8 true true qq11) (Tropic.Op.leSub qq8 (variance (Y t x)) qq4)
         (Tropic.Step.of_zero _ _ true qq104) :); (qq1 qq105 :) :); have qq107 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq103) qq106 :); have qq109 := (fun (qq18 : Tropic.Cmp qq8 qq19 qq6 qq10) =>
         Tropic.Step.cmp_link _ _ _ _ qq18 qq25 (Tropic.Op.maxComp qq8 qq5 qq9 qq107) :); have qq110 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq8 qq14 0 qq10 18031 rfl rfl) qq109 :);
         have qq111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 18031 1)) qq17 (Tropic.Pack.spot (Nat.pow 18031 0)) qq110 :);
         (Tropic.Lin.finish qq8 qq14 false qq6 false (Tropic.Pack.spot (Nat.pow 18031 2)) (@Tropic.spot_intro _ _ 2 _ 18031 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
            (Nat.pow 18031 0)) (Tropic.Pack.spot (Nat.pow 18031 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 18031 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 18031 1)) (Tropic.Pack.spot (Nat.pow 18031 0))))
            (Tropic.Lin.plus _ _ _ _ _ qq16 _ qq111) 0 qq53 qq25 :)
       exact Classical.byContradiction qq113)
    specialize bad (Y t x) (by exact fun I_1 => Plot.app (Plot.app (ly I_1) (legal_auto t I_1)) (legal_auto x I_1)) (h.unit t x) a
    unfold N; linarith only [bad,wp]
  let T t := ravg fun x => variance (Y t x)
  have lt : Legal T := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (Draw n J) J_1)) (plot_proof fun i => ‹Testable (Draw n J)›)) (plot_proof fun i =>
                            instHFiniteArr)) (plot_proof fun i => instNonemptyElArr)) (plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_variance J_2) (legal_auto V J_2)) (legal_auto I J_2)) (plot_proof
    fun i => ‹Testable I›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (Plot.app (Plot.app (ly J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›))
  let c' t := (min t n : ℕˢ)
  have b t : 0 ≤ (c' t:ℝˢ) ∧ (c' t:ℝˢ) ≤ n := by unfold c'; (suffices qqq0 : ∀ (x46 : ℕ), ∀ {x47 : ℕ}, @And (@LE.le ℝ _ 0 (Nat.cast (min x46 x47))) (@LE.le ℝ _ (Nat.cast (min x46 x47)) (Nat.cast x47)) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                have qq26 := fun (qq1 : ShelfModel.Stage) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1)
                                                                  (@Transfer.tr_std qq1 ℝ 0) :); have qq24 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 t qq2) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                  (fixed ℕ) _ t _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq22 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 n qq4) =>
                                                                  have qq8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq4 qq7 qq5 :); have qq9 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (@instMinHy._proof_1 ℕ instMinNat t n) _ qq8 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min t n) _ (fun i => min (qq2 i) (qq4 i))
                                                                  (@Transfer.Prog.models_empty qq1) qq9 :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (min t n)) _ qq10 :);
                                                                  have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (min t n)) _ (fun i => Nat.cast (min (qq2 i) (qq4 i))) qq6 qq11 :);
                                                                  have qq13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq12 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (min t n)) _
                                                                  (fun i => Nat.cast (min (qq2 i) (qq4 i))) (@Transfer.Prog.models_empty qq1) qq11 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq4
                                                                  (@Transfer.Prog.models_empty qq1) qq5 :); have qq16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ qq15 :);
                                                                  have qq17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (qq4 i)) qq14 qq16 :); have qq18 := (Transfer.Prog.tr_readProp _
                                                                  (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq17 :); have qq20 := (fun (qq19 : ShelfModel.Sample) => @qqq0 (qq2 qq19) (qq4 qq19) :); have qq21 := (Transfer.finish _ _
                                                                  (Transfer.tr_and _ _ _ _ qq13 qq18) qq20 :); (Transfer.doneBase qq1 _ qq21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq22 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq24 :)
                                                                exact Transfer.doneClose _ _ qq26); rename_i qqc1 qqc0; clear n qqc1 qqc0 power_law r p m hn q v nn N np ε eq ep Y h ly bad price T lt c' t; intro t n); simp
  have mc t : G.Mod (c' t) := by (set_option backward.isDefEq.respectTransparency false in
                                  let qq2 : (Hy ℝ) := hnatCast (c' t)
                                  have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                  let qq6 := Tropic.Step.one qq5
                                  have qq8 := fun (qq3 : Tropic.Good qq5 false false qq6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq3)
                                  have qq10 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 qq2 (hnatCast n))) (Tropic.Op.leSub qq5 qq2 (hnatCast n)) (And.right (b t))
                                  have qq11 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq6) fun h => qq2) (Tropic.fork qq5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub qq5 qq2
                                    (hnatCast n)) }) 3 (Tropic.Op.sub qq5 qq2 (hnatCast n)) 7 rfl rfl
                                  have qq12 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq6) fun h => qq2) (Tropic.fork qq5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub qq5 qq2
                                    (hnatCast n)) }) 2 (hnatCast n) 7 rfl rfl
                                  have qq22 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq6) fun h => qq2) (Tropic.fork qq5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub qq5 qq2
                                    (hnatCast n)) }) 0 qq6 7 rfl rfl
                                  have qq25 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq6) fun h => qq2) (Tropic.fork qq5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub qq5 qq2
                                    (hnatCast n)) }) 1 qq2 7 rfl rfl
                                  have qq26 := Tropic.checked qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq6) fun h => qq2) (Tropic.fork qq5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub qq5 qq2
                                    (hnatCast n)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                  have qq28 := fun (qq1 : ¬Scale.Mod G qq2) => have qq18 := (fun (qq15 : Tropic.Good qq5 true true qq2) => have qq16 := (Tropic.Step.sign_zero qq5 qq2 (trop_hnatCast (c' t)) qq15 :); (Tropic.Step.cmp_z qq5
                                    (Scale.v G) qq2 qq6 qq1 qq16 :) :); have qq20 := (fun (qq9 : ¬Tropic.Cmp qq5 (Tropic.Step.two qq5) qq2 (hnatCast n)) => have qq13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ qq12 qq9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ qq2 _ _ _ qq11 qq10) :);
                                    have qq14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 _ _ qq2 _ (@Tropic.Lin.radd qq5 _ _ _ (@Tropic.spot_intro qq5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 2 _ 7 rfl rfl) qq2 _
                                    (@Tropic.spot_intro qq5 _ 1 qq2 7 rfl rfl) (@Tropic.Op.subRow qq5 qq2 _))) _ qq13 :); (Tropic.Lin.finish qq5
                                    ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq6) fun h => qq2) (Tropic.fork qq5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub qq5 qq2 (hnatCast n)) }) true qq2 true
                                    (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro qq5 _ 1 qq2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) qq14 0
                                    (@Tropic.checked qq5 _ _ 7 rfl rfl) qq18 :) :); have qq21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq20) (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq6 qq1) :);
                                    have qq23 := (Tropic.Mag.weak _ _ _ _ _ _ qq12 _ _ qq22 m qq21 (Tropic.Mag.rootMark qq5 (Scale.v G)) :); have qq24 := (Tropic.Mag.plus _ _ _ _ qq23 _ (@Tropic.Mag.weak qq5 _ _ _ qq2 _
                                    (@Tropic.spot_intro qq5 _ 1 qq2 7 rfl rfl) _ _ qq12 (Classical.byContradiction qq20) (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq6 qq1) (@Tropic.Mag.twoMark qq5 _)) :);
                                    have qq27 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq22 _ _ qq25 qq1 qq8 _ qq24 qq26 :); (Tropic.Mag.finish _ _ qq27 :)
                                  exact Classical.byContradiction qq28)
  have lc : Legal (fun t => G.res (c' t)) := Scale.legal_res_of_mod (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
    (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ =>
    ℕ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto n J))))) mc
  let u t := N + 20 * G.res (c' t)
  have lu : Legal u := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (legal_auto N J)) (Plot.app (Plot.app (Scale.legal_mul J) (legal_auto 20 J)) (Plot.app (lc J) ‹Plot x›))
  have e := propagate (lf := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Scale.legal_mul J_1) (Plot.app (lu J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                  (plot_id J_1))))) (Plot.app (lt J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) m (f := fun t (_ : I) => u t * T t) (a := N * W) (r := W)
    ?_ ?_ n le_rfl (Classical.ofNonempty)
  · have a : u n = 21 * N := by unfold u c' N; rw [min_self]; ring
    rw [a, mul_comm 21, mul_assoc] at e
    have z : 21 * T n ≤ W + W := by
      rw [← mul_le_mul_iff_of_pos_left np, mul_add]
      exact e
    have j := h.lag m
    unfold q N W T at *
    have vv : 50 * edge (power (n := n) g) X < variance X := by (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qqi1 qqi2 qqi3 _ qqi4 qqi5
                                                                 have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
                                                                 have qq3 := @testable_prod _ _ qqi4 qqi5
                                                                 have qq4 := @instNonemptyElProdObj _ _ (@instNonemptyElArr (HFin n) _ qqi2) (@packet_nonempty (HFin n))
                                                                 let qq5 := OfNat.ofNat (nat_lit 50) * edge (J := Route n J) (power g) X
                                                                 have qq6 := @Scale.instIsStrictOrderedRingR G
                                                                 let qq7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq6 }
                                                                 let qq8 := max (variance X - qq5) 0
                                                                 let qq9 := Tropic.Op.sub qq7 (variance X) qq5
                                                                 let qq10 := Tropic.Op.sub qq7 qq8 (Tropic.Step.zero qq7)
                                                                 let qq11 : (Tropic.Basis qq7) := { base := 11, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => Tropic.Op.sub qq7 qq8 qq9) fun h => qq9) (Tropic.fork qq7 2 (fun h => qq8)
                                                                   (Tropic.fork qq7 3 (fun h => qq10) fun h => Tropic.Step.zero qq7)) }
                                                                 have qq12 := Tropic.spot_intro qq7 qq11 0 (Tropic.Op.sub qq7 qq8 qq9) 11 rfl rfl
                                                                 have qq13 := Tropic.Lin.radd _ _ _ _ qq12 _ _ (Tropic.spot_intro qq7 qq11 1 qq9 11 rfl rfl) _ _ (Tropic.spot_intro qq7 qq11 2 qq8 11 rfl rfl) (Tropic.Op.subRow qq7 qq8 qq9)
                                                                 have qq14 := Tropic.spot_intro qq7 qq11 4 (Tropic.Step.zero qq7) 11 rfl rfl
                                                                 have qq15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq11 3 qq10 11 rfl rfl) _ _ qq14 _ _ (Tropic.spot_intro qq7 qq11 2 qq8 11 rfl rfl) (Tropic.Op.subRow qq7 qq8
                                                                   (Tropic.Step.zero qq7))
                                                                 have qq16 := Tropic.Lin.rzPlus _ _ _ qq13 _ (Tropic.Lin.rzNeg _ _ _ qq15)
                                                                 have qq17 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero qq7))
                                                                 have qq18 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq10 _ qq16) (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ qq14 qq17)
                                                                 let qq27 := Tropic.Step.one qq7
                                                                 have qq29 := fun (qq26 : ¬Tropic.Cmp qq7 (Scale.res G (hnatCast (Clock.q c))) qq27 qq8) => @Iff.mp _ (¬¬Grow (Clock.d c) 1 qq8) (@Iff.refl _) v (@Iff.mpr _ _
                                                                   (@Iff.refl _) qq26)
                                                                 have qq32 := fun (qq30 : Tropic.Good qq7 false false qq27) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq30)
                                                                 have qq33 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq29) qq32
                                                                 have qq34 := Tropic.Lin.ofGood _ _ false qq8 false _ _ qq14 rfl
                                                                 have qq38 := Tropic.checked qq7 qq11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                                   (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
                                                                   (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
                                                                 have qq40 := fun (qq25 : ¬Tropic.Cmp qq7 (Tropic.Step.two qq7) qq8 qq10) => have qq35 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                   (Tropic.spot_intro qq7 qq11 3 qq10 11 rfl rfl) qq25 :); have qq36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) qq34 (Tropic.Pack.spot
                                                                   (Nat.pow 11 3)) qq35 :); have qq37 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq11 _ qq8 _ (Tropic.Lin.rzNeg _ _ _ qq15)) _ qq36 :);
                                                                   (Tropic.Lin.finish qq7 qq11 false qq8 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro qq7 qq11 2 qq8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) qq37 0 qq38 qq33 :)
                                                                 have qq43 := fun (qq24 : ¬Tropic.Good qq7 false false (Tropic.Op.sub qq7 qq8 qq9)) => have qq41 := (Tropic.Op.maxComp qq7 qq9 (Tropic.Step.zero qq7) qq24 :);
                                                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq40) qq33 qq41 :)
                                                                 have qq44 := Tropic.Step.of_zero _ _ true (Classical.byContradiction qq43)
                                                                 have qq49 := fun (qq46 : Tropic.Good qq7 true true qq10) => have qq47 := (Tropic.Step.sign_zero _ qq10 (Tropic.Op.maxY qq7 qq9 (Tropic.Step.zero qq7)) qq46 :);
                                                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq40) qq33 qq47 :)
                                                                 have qq51 := fun (qq1 : ¬qq5 < variance X) => have qq21 := (fun (qq19 : ¬Tropic.Op.le qq7 (variance X) qq5) => qq1 (@Iff.mpr _ _ (@Tropic.Op.ltNot qq7 qq5 _) qq19) :);
                                                                   have qq22 := (@Iff.mp _ (Tropic.Good qq7 true true qq9) (Tropic.Op.leSub qq7 (variance X) qq5) (Classical.byContradiction qq21) :);
                                                                   have qq23 := (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ (Tropic.spot_intro qq7 qq11 1 qq9 11 rfl rfl) qq22 :); have qq45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 11 1))) qq23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ qq12 qq44) :);
                                                                   (Tropic.Lin.finish qq7 qq11 true qq10 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
                                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ qq18 _ qq45) 0 (@Tropic.checked qq7 qq11 _ 11 rfl rfl) qq49 :)
                                                                 exact Classical.byContradiction qq51)
    linarith only [eq,z,j,vv,wp]
  · intro
    have : c' 0 = 0 := by unfold c'; (suffices qqq0 : ∀ {x51 : ℕ}, @Eq ℕ (@min ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x51) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have qq10 := fun (qq1 : ShelfModel.Stage) => have qq8 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 n qq2) => have qq4 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@instMinHy._proof_1 ℕ instMinNat 0 n) _ (@Transfer.Prog.models_push qq1 _ _ _ _ n _ qq2 (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq1)
                                           (@Transfer.tr_std qq1 ℕ _)) qq3) :); have qq5 := (Transfer.tr_eq _ _ _ _ _ _ qq4 (@Transfer.tr_std qq1 ℕ 0) :); have qq7 := (Transfer.finish _ _ qq5 (fun (qq6 : ShelfModel.Sample) => @qqq0
                                           (qq2 qq6)) :); (Transfer.doneBase qq1 _ qq7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq8 :)
                                         exact Transfer.doneClose _ _ qq10); rename_i qqc2 qqc1 _; clear n qqc2 qqc1 power_law r p m hn q v nn N np ε eq ep Y h ly bad price T lt c' b mc lc u lu; intro n); simp
    simp [u,T,W,h.start,this]
  · intro t l i z hz
    refine le_trans ?_ (add_le_add_left (hz i) _)
    have ub : N ≤ u (t+1) ∧ u (t+1) ≤ 21*N := by
      unfold u N; (set_option backward.isDefEq.respectTransparency false in
                   let qq2 := Scale.res G (hnatCast n)
                   have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                   let qq4 : (Hy ℝ) := hnatCast (c' (t + 1))
                   let qq5 := 20 * Scale.res G qq4
                   let qq6 := qq2 + qq5
                   have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 19)
                   have qq8 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq4) (mc (t + 1))
                   have qq9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let qq10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq9 }
                   let qq11 := Tropic.Step.one qq10
                   let qq12 := qq4 - Scale.R.val (Scale.res G qq4)
                   have qq13 := @Iff.mp _ (¬Tropic.Cmp qq10 (Scale.v G) qq11 qq12) (@Iff.refl _) qq8
                   let qq15 := Scale.R.val qq2
                   let qq16 := qq15 + Scale.R.val qq5
                   let qq17 := @Tropic.Op.sub qq10 qq16 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 21) qq15)
                   let qq18 := hnatCast n - qq15
                   let qq19 := Tropic.Op.sub qq10 qq15 qq16
                   let qq20 := @Tropic.Basis.mk qq10 (nat_lit 291) (@Tropic.fork qq10 (nat_lit 5) (@Tropic.fork qq10 (nat_lit 2) (Tropic.fork qq10 0 (fun h => qq12) (Tropic.fork qq10 1 (fun h => qq11) fun h => qq17)) (@Tropic.fork qq10
                     (nat_lit 3) (fun (x72 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 20) (Scale.R.val (Scale.res G qq4))) (Tropic.fork qq10 4 (fun h => Scale.R.val
                     (Scale.res G qq4)) fun h => qq15))) (@Tropic.fork qq10 (nat_lit 8) (@Tropic.fork qq10 (nat_lit 6) (fun h => qq16) (@Tropic.fork qq10 (nat_lit 7) (fun (x72 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                     (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 21) qq15) (fun h => Tropic.Op.sub qq10 qq4 (hnatCast n)))) (Tropic.fork qq10 10 (Tropic.fork qq10 9 (fun h => hnatCast n) fun h => qq4) (Tropic.fork qq10 11 (fun h => qq18)
                     fun h => qq19))))
                   have qq21 := Tropic.spot_intro qq10 qq20 3 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 20) (Scale.R.val (Scale.res G qq4))) 291 rfl rfl
                   have qq22 := Tropic.spot_intro qq10 qq20 4 (Scale.R.val (Scale.res G qq4)) 291 rfl rfl
                   have qq23 := Tropic.Op.scaleMul qq10 20 (Scale.R.val (Scale.res G qq4)) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 20) (Scale.R.val (Scale.res G qq4))) 1 20 rfl
                     (Tropic.Op.castRow qq10 20)
                   have qq24 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ qq21 _ _ qq22 _ _ qq23)
                   have qq25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq10 qq20 qq15 _ (@Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) _ _ qq21 qq16 _ (@Tropic.spot_intro qq10 qq20 6 qq16 291 rfl rfl) rfl) _
                     (@Tropic.Lin.rscale qq10 qq20 _ _ (@Tropic.spot_intro qq10 qq20 7 _ 291 rfl rfl) qq15 _ (@Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) 1 21 (@Tropic.Op.scaleMul qq10 _ qq15 _ 1 21 rfl (@Tropic.Op.castRow qq10 21)))
                   have qq26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq10 qq20 _ (@Tropic.Lin.radd qq10 qq20 qq17 _ (@Tropic.spot_intro qq10 qq20 2 qq17 291 rfl rfl) _ _ (@Tropic.spot_intro qq10 qq20 7 _ 291 rfl rfl) qq16 _
                     (@Tropic.spot_intro qq10 qq20 6 qq16 291 rfl rfl) (@Tropic.Op.subRow qq10 qq16 _))) _ (@Tropic.Lin.rzTimes qq10 qq20 _ (@Tropic.Lin.radd qq10 qq20 _ _ (@Tropic.spot_intro qq10 qq20 8 _ 291 rfl rfl) _ _
                     (@Tropic.spot_intro qq10 qq20 9 _ 291 rfl rfl) qq4 _ (@Tropic.spot_intro qq10 qq20 10 qq4 291 rfl rfl) (@Tropic.Op.subRow qq10 qq4 _)) 20)
                   have qq27 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq10 qq20 _ (@Tropic.Lin.radd qq10 qq20 qq12 _ (@Tropic.spot_intro qq10 qq20 0 qq12 291 rfl rfl) _ _ qq22 qq4 _ (@Tropic.spot_intro qq10 qq20 10 qq4 291 rfl rfl)
                     (@Tropic.Op.subRow qq10 qq4 _))) 20
                   have qq28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq10 qq20 _ (@Tropic.Lin.radd qq10 qq20 qq18 _ (@Tropic.spot_intro qq10 qq20 11 qq18 291 rfl rfl) qq15 _ (@Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) _ _
                     (@Tropic.spot_intro qq10 qq20 9 _ 291 rfl rfl) (@Tropic.Op.subRow qq10 _ qq15)) 20) _ qq27
                   have qq29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq24 _ qq25) _ (Tropic.Lin.rzPlus _ _ _ qq26 _ qq28)
                   have qq30 := @Iff.mp _ (Tropic.Good qq10 true true (Tropic.Op.sub qq10 qq4 (hnatCast n))) (Tropic.Op.leSub qq10 qq4 (hnatCast n)) (And.right (b (t + 1)))
                   have qq31 := Tropic.Lin.ofGood _ _ _ qq17 _ _ _ (@Tropic.spot_intro qq10 qq20 8 _ 291 rfl rfl) qq30
                   have qq32 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 8))) qq31 20
                   have qq33 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq17 _ qq29) _ qq32
                   have qq37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ qq21 _ _ qq22 _ _ qq23) _ (@Tropic.Lin.rzNeg qq10 qq20 _ (@Tropic.Lin.radd qq10 qq20 qq15 _ (@Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) _ _ qq21 qq16 _
                     (@Tropic.spot_intro qq10 qq20 6 qq16 291 rfl rfl) rfl))
                   have qq38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq10 qq20 _ (@Tropic.Lin.radd qq10 qq20 qq19 _ (Tropic.spot_intro qq10 qq20 12 qq19 291 rfl rfl) qq16 _ (@Tropic.spot_intro qq10 qq20 6 qq16 291 rfl rfl) qq15 _
                     (@Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) (@Tropic.Op.subRow qq10 qq15 qq16))) _ (@Tropic.Lin.rzTimes qq10 qq20 _ (@Tropic.Lin.radd qq10 qq20 qq12 _
                     (@Tropic.spot_intro qq10 qq20 0 qq12 291 rfl rfl) _ _ qq22 qq4 _ (@Tropic.spot_intro qq10 qq20 10 qq4 291 rfl rfl) (@Tropic.Op.subRow qq10 qq4 _)) 20)
                   have qq39 := Tropic.Lin.ofZero _ _ true qq19 _ (Tropic.Lin.rzPlus _ _ _ qq37 _ qq38)
                   have qq40 := Tropic.Lin.ofGood _ _ true qq19 false _ _ (Tropic.spot_intro qq10 qq20 10 qq4 291 rfl rfl) (trop_hnatCast (c' (t + 1)))
                   have qq41 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 291 10)) qq40 20
                   have qq45 := Tropic.spot_intro qq10 qq20 9 (hnatCast n) 291 rfl rfl
                   have qq46 := Tropic.Lin.ofGood _ _ true qq15 false _ _ qq45 (trop_hnatCast n)
                   have qq51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale qq10 qq20 _ _ (@Tropic.spot_intro qq10 qq20 7 _ 291 rfl rfl) qq15 _ (Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) 1 21
                     (@Tropic.Op.scaleMul qq10 _ qq15 _ 1 21 rfl (@Tropic.Op.castRow qq10 21))) _ (@Tropic.Lin.rzNeg qq10 qq20 _ (@Tropic.Lin.radd qq10 qq20 qq17 _ (Tropic.spot_intro qq10 qq20 2 qq17 291 rfl rfl) _ _
                     (@Tropic.spot_intro qq10 qq20 7 _ 291 rfl rfl) qq16 _ (@Tropic.spot_intro qq10 qq20 6 qq16 291 rfl rfl) (@Tropic.Op.subRow qq10 qq16 _)))
                   have qq52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq10 qq20 _ (@Tropic.Lin.radd qq10 qq20 qq19 _ (Tropic.spot_intro qq10 qq20 12 qq19 291 rfl rfl) qq16 _ (@Tropic.spot_intro qq10 qq20 6 qq16 291 rfl rfl) qq15 _
                     (Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) (@Tropic.Op.subRow qq10 qq15 qq16))) _ qq51
                   let qq59 := Scale.R.val qq6
                   let qq72 := Scale.R.val (21 * qq2)
                   let qq76 := Tropic.Step.two qq10
                   let qq85 := qq59 - qq72
                   have qq88 := @Iff.mp _ (¬Tropic.Cmp qq10 (Scale.v G) qq11 qq18) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) m)
                   have qq179 := Tropic.checked qq10 qq20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 291 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 291 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 291 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 2)))))) 291 rfl rfl
                   have qq181 := fun (qq1 : ¬(qq2 ≤ qq6 ∧ qq6 ≤ 21 * qq2)) => have qq92 := (fun (qq43 : Tropic.Good qq10 false false qq19) => have qq55 := (Tropic.Lin.ofGood _ _ _ qq17 _ _ _ (Tropic.spot_intro qq10 qq20 12 qq19 291 rfl rfl)
                     (Tropic.Step.of_zero _ _ false qq43) :); have qq60 := (@Iff.mpr (qq15 ≤ qq59) (Tropic.Good qq10 true true qq19) (Tropic.Op.leSub qq10 qq15 qq16) (Tropic.Step.of_zero _ _ true qq43) :); have qq63 := (fun
                     (qq58 : Tropic.Good qq10 true true qq17) => have qq61 := (Iff.mpr (@RTrop.le G qq6 (21 * qq2)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq10 qq16 _) qq58) :); have qq62 := (And.intro (Iff.mpr (@RTrop.le G qq2 qq6) qq60) qq61 :);
                     (qq1 qq62 :) :); have qq65 := (fun (qq50 : ¬Tropic.Promo qq10 false qq17 qq15) => have qq53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) qq50 :);
                     have qq54 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 291 5)) qq53 20 :); have qq56 := (Tropic.Lin.plus _ _ _ _ _ qq54 (Tropic.Pack.spot (Nat.pow 291 12)) qq55 :); have qq57 := (Tropic.Lin.plus _ _ _ _ _
                     (Tropic.Lin.ofZero _ _ true qq17 _ qq52) _ qq56 :); (Tropic.Lin.finish qq10 qq20 true qq17 true (Tropic.Pack.spot (Nat.pow 291 2)) (Tropic.spot_intro qq10 qq20 2 qq17 291 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 291 12)) (Tropic.Pack.spot (Nat.pow 291 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 291 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 291 5)) 21))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 291 2)) (Tropic.Pack.spot (Nat.pow 291 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 6))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 291 5)) 20) (Tropic.Pack.spot
                     (Nat.pow 291 12)))) qq57 0 (@Tropic.checked qq10 qq20 _ 291 rfl rfl) qq63 :) :); have qq66 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq65) :); have qq68 := (fun
                     (qq44 : ¬Tropic.Promo qq10 true qq15 qq18) => have qq47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq10 qq20 11 qq18 291 rfl rfl) qq44 :); have qq48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                     (Nat.pow 291 9)) qq46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 11))) qq47 :); have qq49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq10 qq20 _ qq15 _ (@Tropic.Lin.radd qq10 qq20 qq18 _
                     (Tropic.spot_intro qq10 qq20 11 qq18 291 rfl rfl) qq15 _ (Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) _ _ (@Tropic.spot_intro qq10 qq20 9 _ 291 rfl rfl) (@Tropic.Op.subRow qq10 _ qq15))) _ qq48 :);
                     (Tropic.Lin.finish qq10 qq20 true qq15 false (Tropic.Pack.spot (Nat.pow 291 5)) (Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 291 11))
                     (Tropic.Pack.spot (Nat.pow 291 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 291 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 11))))) qq49 0
                     (@Tropic.checked qq10 qq20 _ 291 rfl rfl) qq66 :) :); have qq69 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq68) :); have qq70 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq65) :);
                     have qq75 := (fun (qq71 : Tropic.Good qq10 false false qq17) => have qq73 := (@Iff.mpr (qq59 ≤ qq72) (Tropic.Good qq10 true true qq17) (@Tropic.Op.leSub qq10 qq16 _) (Tropic.Step.of_zero _ _ true qq71) :);
                     have qq74 := (And.intro (Iff.mpr (@RTrop.le G qq2 qq6) qq60) (Iff.mpr (@RTrop.le G qq6 (21 * qq2)) qq73) :); (qq1 qq74 :) :); have qq77 := (Tropic.Step.cmp_link _ qq76 _ _ qq69
                     (Tropic.Step.cmp_link _ qq76 _ _ qq70 qq75) :); have qq83 := (fun (qq79 : qq59 = qq72) => have qq80 := (@Iff.mp (qq59 = qq72) (Tropic.Good qq10 false false qq17) (@Tropic.Op.eqSub qq10 qq16 _) qq79 :);
                     have qq81 := (@Iff.mpr (qq59 ≤ qq72) (Tropic.Good qq10 true true qq17) (@Tropic.Op.leSub qq10 qq16 _) (Tropic.Step.of_zero _ _ true qq80) :); have qq82 := (And.intro (Iff.mpr (@RTrop.le G qq2 qq6) qq60) (Iff.mpr
                     (@RTrop.le G qq6 (21 * qq2)) qq81) :); (qq1 qq82 :) :); have qq84 := (Tropic.Op.impApp _ _ (@Scale.R.gap G qq6 (21 * qq2)) (Iff.mpr (@Iff.refl _) qq83) :); have qq87 := (fun (qq78 : ¬Tropic.Cmp qq10
                     (Scale.v G) qq11 qq17) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 qq85) (@Iff.refl _) qq84 (@Iff.mpr _ _ (@Iff.refl _) qq78) :); have qq89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq10 qq20 1 qq11 291 rfl rfl) _ _
                     (Tropic.spot_intro qq10 qq20 2 qq17 291 rfl rfl) (Classical.byContradiction qq87) (Tropic.Step.cmp_z _ _ _ _ qq88) (Tropic.Mag.rootMark qq10 (Scale.v G)) :); have qq90 := (Tropic.Mag.plus _ _ _ _ qq89 _
                     (@Tropic.Mag.plus qq10 qq20 _ _ (@Tropic.Mag.weak qq10 qq20 _ qq76 qq17 _ (Tropic.spot_intro qq10 qq20 2 qq17 291 rfl rfl) qq15 _ (Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) qq70 qq75
                     (@Tropic.Mag.twoMark qq10 _)) _ (@Tropic.Mag.weak qq10 qq20 _ qq76 qq15 _ (Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) qq18 _ (Tropic.spot_intro qq10 qq20 11 qq18 291 rfl rfl) qq69
                     (Tropic.Step.cmp_link _ qq76 _ _ qq70 qq75) (@Tropic.Mag.twoMark qq10 _))) :); have qq91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq10 qq20 11 qq18 291 rfl rfl) _ _
                     (Tropic.spot_intro qq10 qq20 1 qq11 291 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) m)) qq77 _ qq90 (@Tropic.checked qq10 qq20 _ 291 rfl rfl) :); (Tropic.Mag.finish _ _ qq91 :) :);
                     have qq136 := (fun (qq95 : qq15 = qq59) => have qq103 := (Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq10 qq15 qq16) qq95) :); have qq104 := (Tropic.Lin.ofGood _ _ _ qq17 _ _ _
                     (Tropic.spot_intro qq10 qq20 12 qq19 291 rfl rfl) qq103 :); have qq108 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq10 qq15 qq16) qq95) :); have qq109 := (@Iff.mpr (qq15 ≤ qq59)
                     (Tropic.Good qq10 true true qq19) (Tropic.Op.leSub qq10 qq15 qq16) qq108 :); have qq111 := (fun (qq107 : Tropic.Good qq10 true true qq17) => have qq110 := (And.intro (Iff.mpr (@RTrop.le G qq2 qq6) qq109) (@Iff.mpr _ _
                     (@RTrop.le G qq6 (21 * qq2)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq10 qq16 _) qq107)) :); (qq1 qq110 :) :); have qq113 := (fun (qq100 : ¬Tropic.Promo qq10 false qq17 qq15) => have qq101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                     (Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) qq100 :); have qq102 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 291 5)) qq101 20 :); have qq105 := (Tropic.Lin.plus _ _ _ _ _ qq102 (Tropic.Pack.spot
                     (Nat.pow 291 12)) qq104 :); have qq106 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq17 _ qq52) _ qq105 :); (Tropic.Lin.finish qq10 qq20 true qq17 true (Tropic.Pack.spot (Nat.pow 291 2))
                     (Tropic.spot_intro qq10 qq20 2 qq17 291 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 291 12)) (Tropic.Pack.spot (Nat.pow 291 6)))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 291 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 291 5)) 21))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 291 2)) (Tropic.Pack.spot (Nat.pow 291 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 6)))))))
                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 291 5)) 20) (Tropic.Pack.spot (Nat.pow 291 12)))) qq106 0 (@Tropic.checked qq10 qq20 _ 291 rfl rfl) qq111 :) :);
                     have qq114 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq113) :); have qq116 := (fun (qq96 : ¬Tropic.Promo qq10 true qq15 qq18) => have qq97 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                     (Tropic.spot_intro qq10 qq20 11 qq18 291 rfl rfl) qq96 :); have qq98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 291 9)) qq46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 11))) qq97 :);
                     have qq99 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq10 qq20 _ qq15 _ (@Tropic.Lin.radd qq10 qq20 qq18 _ (Tropic.spot_intro qq10 qq20 11 qq18 291 rfl rfl) qq15 _
                     (Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) _ _ qq45 (@Tropic.Op.subRow qq10 _ qq15))) _ qq98 :); (Tropic.Lin.finish qq10 qq20 true qq15 false (Tropic.Pack.spot (Nat.pow 291 5))
                     (Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 291 11)) (Tropic.Pack.spot (Nat.pow 291 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 291 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 291 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 11))))) qq99 0 (@Tropic.checked qq10 qq20 _ 291 rfl rfl) qq114 :) :);
                     have qq117 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq116) :); have qq118 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq113) :); have qq122 := (fun
                     (qq119 : Tropic.Good qq10 false false qq17) => have qq120 := (@Iff.mpr (qq59 ≤ qq72) (Tropic.Good qq10 true true qq17) (@Tropic.Op.leSub qq10 qq16 _) (Tropic.Step.of_zero _ _ true qq119) :); have qq121 := (And.intro
                     (Iff.mpr (@RTrop.le G qq2 qq6) qq109) (Iff.mpr (@RTrop.le G qq6 (21 * qq2)) qq120) :); (qq1 qq121 :) :); have qq123 := (Tropic.Step.cmp_link _ qq76 _ _ qq117 (Tropic.Step.cmp_link _ qq76 _ _ qq118 qq122) :);
                     have qq129 := (fun (qq125 : qq59 = qq72) => have qq126 := (@Iff.mp (qq59 = qq72) (Tropic.Good qq10 false false qq17) (@Tropic.Op.eqSub qq10 qq16 _) qq125 :); have qq127 := (@Iff.mpr (qq59 ≤ qq72)
                     (Tropic.Good qq10 true true qq17) (@Tropic.Op.leSub qq10 qq16 _) (Tropic.Step.of_zero _ _ true qq126) :); have qq128 := (And.intro (Iff.mpr (@RTrop.le G qq2 qq6) qq109) (Iff.mpr (@RTrop.le G qq6 (21 * qq2)) qq127) :);
                     (qq1 qq128 :) :); have qq130 := (Tropic.Op.impApp _ _ (@Scale.R.gap G qq6 (21 * qq2)) (Iff.mpr (@Iff.refl _) qq129) :); have qq132 := (fun (qq124 : ¬Tropic.Cmp qq10 (Scale.v G) qq11 qq17) => @Iff.mp _ (¬¬Grow
                     (Scale.v G) 1 qq85) (@Iff.refl _) qq130 (@Iff.mpr _ _ (@Iff.refl _) qq124) :); have qq133 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq10 qq20 1 qq11 291 rfl rfl) _ _
                     (Tropic.spot_intro qq10 qq20 2 qq17 291 rfl rfl) (Classical.byContradiction qq132) (Tropic.Step.cmp_z _ _ _ _ qq88) (Tropic.Mag.rootMark qq10 (Scale.v G)) :); have qq134 := (Tropic.Mag.plus _ _ _ _ qq133 _
                     (@Tropic.Mag.plus qq10 qq20 _ _ (@Tropic.Mag.weak qq10 qq20 _ qq76 qq17 _ (Tropic.spot_intro qq10 qq20 2 qq17 291 rfl rfl) qq15 _ (Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) qq118 qq122
                     (@Tropic.Mag.twoMark qq10 _)) _ (@Tropic.Mag.weak qq10 qq20 _ qq76 qq15 _ (Tropic.spot_intro qq10 qq20 5 qq15 291 rfl rfl) qq18 _ (Tropic.spot_intro qq10 qq20 11 qq18 291 rfl rfl) qq117
                     (Tropic.Step.cmp_link _ qq76 _ _ qq118 qq122) (@Tropic.Mag.twoMark qq10 _))) :); have qq135 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq10 qq20 11 qq18 291 rfl rfl) _ _
                     (Tropic.spot_intro qq10 qq20 1 qq11 291 rfl rfl) qq88 qq123 _ qq134 (@Tropic.checked qq10 qq20 _ 291 rfl rfl) :); (Tropic.Mag.finish _ _ qq135 :) :); have qq137 := (Tropic.Op.impApp _ _ (@Scale.R.gap G qq2 qq6) (Iff.mpr
                     (@Iff.refl _) qq136) :); have qq139 := (fun (qq94 : ¬Tropic.Cmp qq10 (Scale.v G) qq11 qq19) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (qq15 - qq59)) (@Iff.refl _) qq137 (@Iff.mpr _ _ (@Iff.refl _) qq94) :);
                     have qq140 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq10 qq20 1 qq11 291 rfl rfl) _ _ (Tropic.spot_intro qq10 qq20 12 qq19 291 rfl rfl) (Classical.byContradiction qq139) (Tropic.Step.cmp_z _ _ _ _ qq88)
                     (Tropic.Mag.rootMark qq10 (Scale.v G)) :); have qq143 := (fun (qq42 : Tropic.Promo qq10 true qq19 qq12) => have qq93 := (Tropic.Step.cmp_link _ qq76 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq42) qq92 :);
                     have qq141 := (Tropic.Mag.weak _ _ _ qq76 _ _ (Tropic.spot_intro qq10 qq20 12 qq19 291 rfl rfl) _ _ (Tropic.spot_intro qq10 qq20 0 qq12 291 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq42) qq92 (Tropic.Mag.twoMark qq10
                     (Scale.v G)) :); have qq142 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq10 qq20 0 qq12 291 rfl rfl) _ _ (Tropic.spot_intro qq10 qq20 1 qq11 291 rfl rfl) qq13 qq93 _ (Tropic.Mag.plus _ _ _ _ qq140 _ qq141)
                     (@Tropic.checked qq10 qq20 _ 291 rfl rfl) :); (Tropic.Mag.finish _ _ qq142 :) :); have qq144 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq10 qq20 0 qq12 291 rfl rfl) qq143 :);
                     have qq145 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 0))) qq144 20 :); have qq146 := (Tropic.Lin.plus _ _ _ _ _ qq39 _ (Tropic.Lin.plus _ _ _ _ _ qq41 _ qq145) :); have qq148 := (fun
                     (qq36 : ¬Tropic.Good qq10 true true qq19) => Tropic.Lin.finish qq10 qq20 true qq19 true (Tropic.Pack.spot (Nat.pow 291 12)) (Tropic.spot_intro qq10 qq20 12 qq19 291 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 291 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 291 4)) 20))) (Tropic.Pack.swap (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 291 5)) (Tropic.Pack.spot (Nat.pow 291 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 291 12)) (Tropic.Pack.spot (Nat.pow 291 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 5))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 291 0))
                     (Tropic.Pack.spot (Nat.pow 291 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 10)))) 20))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 291 10)) 20) (Tropic.Pack.times (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 291 0))) 20))) qq146 0 (@Tropic.checked qq10 qq20 _ 291 rfl rfl) qq36 :); have qq149 := (@Iff.mpr (qq15 ≤ qq59) (Tropic.Good qq10 true true qq19) (Tropic.Op.leSub qq10 qq15 qq16)
                     (Classical.byContradiction qq148) :); have qq152 := (fun (qq35 : Tropic.Good qq10 false false qq17) => have qq150 := (@Iff.mpr (qq59 ≤ qq72) (Tropic.Good qq10 true true qq17) (@Tropic.Op.leSub qq10 qq16 _)
                     (Tropic.Step.of_zero _ _ true qq35) :); have qq151 := (And.intro (Iff.mpr (@RTrop.le G qq2 qq6) qq149) (Iff.mpr (@RTrop.le G qq6 (21 * qq2)) qq150) :); (qq1 qq151 :) :); have qq159 := (fun (qq155 : qq59 = qq72) =>
                     have qq156 := (@Iff.mp (qq59 = qq72) (Tropic.Good qq10 false false qq17) (@Tropic.Op.eqSub qq10 qq16 _) qq155 :); have qq157 := (@Iff.mpr (qq59 ≤ qq72) (Tropic.Good qq10 true true qq17) (@Tropic.Op.leSub qq10 qq16 _)
                     (Tropic.Step.of_zero _ _ true qq156) :); have qq158 := (And.intro (Iff.mpr (@RTrop.le G qq2 qq6) qq149) (Iff.mpr (@RTrop.le G qq6 (21 * qq2)) qq157) :); (qq1 qq158 :) :); have qq160 := (Tropic.Op.impApp _ _
                     (@Scale.R.gap G qq6 (21 * qq2)) (Iff.mpr (@Iff.refl _) qq159) :); have qq162 := (fun (qq154 : ¬Tropic.Cmp qq10 (Scale.v G) qq11 qq17) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 qq85) (@Iff.refl _) qq160 (@Iff.mpr _ _
                     (@Iff.refl _) qq154) :); have qq163 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq10 qq20 1 qq11 291 rfl rfl) _ _ (Tropic.spot_intro qq10 qq20 2 qq17 291 rfl rfl) (Classical.byContradiction qq162)
                     (Tropic.Step.cmp_z _ _ _ _ qq88) (Tropic.Mag.rootMark qq10 (Scale.v G)) :); have qq166 := (fun (qq34 : Tropic.Promo qq10 true qq17 qq18) => have qq153 := (Tropic.Step.cmp_link _ qq76 _ _
                     (Tropic.Step.promo_cmp _ _ _ _ qq34) qq152 :); have qq164 := (Tropic.Mag.weak _ _ _ qq76 _ _ (Tropic.spot_intro qq10 qq20 2 qq17 291 rfl rfl) _ _ (Tropic.spot_intro qq10 qq20 11 qq18 291 rfl rfl)
                     (Tropic.Step.promo_cmp _ _ _ _ qq34) qq152 (Tropic.Mag.twoMark qq10 (Scale.v G)) :); have qq165 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq10 qq20 11 qq18 291 rfl rfl) _ _
                     (Tropic.spot_intro qq10 qq20 1 qq11 291 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) m)) qq153 _ (Tropic.Mag.plus _ _ _ _ qq163 _ qq164)
                     (@Tropic.checked qq10 qq20 _ 291 rfl rfl) :); (Tropic.Mag.finish _ _ qq165 :) :); have qq167 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq10 qq20 11 qq18 291 rfl rfl) qq166 :);
                     have qq168 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 11))) qq167 20 :); have qq174 := (fun (qq172 : Tropic.Good qq10 true true qq17) => have qq173 := (And.intro (Iff.mpr
                     (@RTrop.le G qq2 qq6) qq149) (@Iff.mpr _ _ (@RTrop.le G qq6 (21 * qq2)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq10 qq16 _) qq172)) :); (qq1 qq173 :) :); have qq176 := (fun (qq14 : ¬Tropic.Promo qq10 false qq17 qq12) =>
                     have qq169 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq10 qq20 0 qq12 291 rfl rfl) qq14 :); have qq170 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 291 0)) qq169 20 :);
                     have qq171 := (Tropic.Lin.plus _ _ _ _ _ qq33 _ (Tropic.Lin.plus _ _ _ _ _ qq168 _ qq170) :); (Tropic.Lin.finish qq10 qq20 true qq17 true (Tropic.Pack.spot (Nat.pow 291 2)) (@Tropic.spot_intro qq10 _ 2 qq17 291 rfl rfl)
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 291 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 291 4)) 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 291 5)) (Tropic.Pack.spot (Nat.pow 291 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 6))))
                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 291 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 291 5)) 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 291 2)) (Tropic.Pack.spot (Nat.pow 291 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 6))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 291 8)) (Tropic.Pack.spot (Nat.pow 291 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 10)))) 20)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 291 11)) (Tropic.Pack.spot (Nat.pow 291 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 9)))) 20) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 291 0)) (Tropic.Pack.spot (Nat.pow 291 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 10))))) 20)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 8))) 20))
                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 291 11))) 20) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 291 0)) 20))) qq171 0 (@Tropic.checked qq10 qq20 _ 291 rfl rfl) qq174 :) :);
                     have qq177 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq176) :); have qq178 := (Tropic.Mag.weak _ _ _ qq76 _ _ (Tropic.spot_intro qq10 qq20 2 qq17 291 rfl rfl) _ _
                     (Tropic.spot_intro qq10 qq20 0 qq12 291 rfl rfl) qq177 qq152 (Tropic.Mag.twoMark qq10 (Scale.v G)) :); have qq180 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq10 qq20 0 qq12 291 rfl rfl) _ _
                     (Tropic.spot_intro qq10 qq20 1 qq11 291 rfl rfl) qq13 (Tropic.Step.cmp_link _ qq76 _ _ qq177 qq152) _ (Tropic.Mag.plus _ _ _ _ qq163 _ qq178) qq179 :); (Tropic.Mag.finish _ _ qq180 :)
                   exact Classical.byContradiction qq181)
    have eq' : u t = u (t+1) - 20 := by
      have cc : c' (t+1) = c' t + 1 := by unfold c'; (suffices qqq0 : ∀ (x56 : ℕ), ∀ {x57 : ℕ}, (x56 < x57) → @Eq ℕ (@min ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x56 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x57) (@HAdd.hAdd ℕ ℕ ℕ _ (min x56 x57)
                                                        (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have qq30 := fun (qq1 : ShelfModel.Stage) => have qq28 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 t qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                           (fixed ℕ) _ t _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq26 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 n qq4) => have qq7 := (Transfer.Prog.models_push _
                                                           (fun ρ => ℕ) (fixed ℕ) _ n _ qq4 qq6 qq5 :); have qq8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq7 :); have qq25 := (fun (qq9 : Reidx qq1)
                                                           (qq10 : ∀ (i : ShelfModel.Sample), qq2 (qq9.run i) < qq4 (qq9.run i)) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => qq2 (qq9.run i))
                                                           (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx qq3 qq9) :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq11
                                                           (@Transfer.tr_std qq9.stage ℕ 1) :); have qq13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ qq12 :); have qq14 := (Transfer.Prog.models_push _
                                                           (fun ρ => ℕ) (fixed ℕ) _ (t + 1) _ (fun i => qq2 (qq9.run i) + 1) (@Transfer.Prog.models_empty qq9.stage) qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                           (fixed ℕ) _ n _ (fun i => qq4 (qq9.run i)) qq14 (Rep.reidx qq5 qq9) :); have qq16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat (t + 1) n) _ qq15 :);
                                                           have qq17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq4 (qq9.run i)) qq11 (Rep.reidx qq5 qq9) :); have qq18 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (@instMinHy._proof_1 ℕ instMinNat t n) _ qq17 :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min t n) _ (fun i => min (qq2 (qq9.run i)) (qq4 (qq9.run i)))
                                                           (@Transfer.Prog.models_empty qq9.stage) qq18 :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq19 (@Transfer.tr_std qq9.stage ℕ 1) :);
                                                           have qq21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (min t n) 1) _ qq20 :); have qq23 := (fun (qq22 : ShelfModel.Sample) => qqq0 _ (qq10 qq22) :);
                                                           have qq24 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ qq16 qq21) qq23 :); (Transfer.doneBase qq9.stage _ qq24 :) :); (Transfer.dischargeProof _ _ _ l _ qq8 qq25 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq28 :)
                                                         exact Transfer.doneClose _ _ qq30); rename_i qqc1 qqc0; clear n qqc1 qqc0 power_law r p m hn q v nn N np ε eq ep Y h ly bad price T lt c' b mc lc u lu t l hz ub; intro t n l); omega
      unfold u
      rw [cc, hnatCast_add, hnatCast_one, Scale.res_add (mc t) G.mod_one, Scale.res_one]
      ring
    unfold T
    refine (mul_le_mul_of_nonneg_left (h.fall t l) (np.le.trans ub.1)).trans ?_
    rw [eq']
    (suffices qqq0 : ∀ (i : NSA.Obj.El (Draw n J)), u (t + 1) * (variance (Y t i) - edge g (Y t i) / 2 + 4 * ε) ≤ (u (t + 1) - 20) * variance (Y t i) + W from (by
        rename_i qqi1 qqi2 qqi3 qqi4 qqi5 _
        set_option backward.isDefEq.respectTransparency false in
        let qq3 := Draw n J
        have qq16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have qq30 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El qq3) (qq4 : Plot qq2) => have qq5 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq1 :); have qq6 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) I qq1 :); have qq7 := (Plot.app (Plot.app (@legal_variance G κ C qq1) qq5) qq6 :); have qq9 := (plot_proof (fun (qq8 : NSA.Obj.El qq1.obj) => qqi3) :); have qq10 := (@Plot.app _ _ _ _ _ _ _ _ qq7 (fun
          (qq8 : NSA.Obj.El qq1.obj) => qqi3) qq9 :); have qq12 := (plot_proof (fun (qq11 : NSA.Obj.El qq1.obj) => qqi1) :); have qq13 := (@Plot.app _ _ _ _ _ _ _ _ qq10 (fun (qq11 : NSA.Obj.El qq1.obj) => qqi1) qq12 :);
          have qq14 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t qq1 :); have qq15 := (Plot.app qq13 (Plot.app (Plot.app (ly qq1) qq14) qq4) :); have qq17 := (Plot.app (Plot.app (@legal_edge G κ C qq1) qq5) qq6 :);
          have qq18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J qq1 :); have qq19 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app qq17 qq18) (fun (qq8 : NSA.Obj.El qq1.obj) => qqi3) qq9 :); have qq21 := (plot_proof (fun
          (qq20 : NSA.Obj.El qq1.obj) => qqi4) :); have qq22 := (@Plot.app _ _ _ _ _ _ _ _ qq19 (fun (qq20 : NSA.Obj.El qq1.obj) => qqi4) qq21 :); have qq23 := (@Plot.app _ _ _ _ _ _ _ _ qq22 (fun (qq11 : NSA.Obj.El qq1.obj) =>
          qqi1) qq12 :); have qq25 := (plot_proof (fun (qq24 : NSA.Obj.El qq1.obj) => qqi2) :); have qq26 := (@Plot.app _ _ _ _ _ _ _ _ qq23 (fun (qq24 : NSA.Obj.El qq1.obj) => qqi2) qq25 :); have qq27 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (Net I J)) g qq1 :); have qq28 := (Plot.app (Plot.app qq26 qq27) (Plot.app (Plot.app (ly qq1) qq14) qq4) :); (Plot.app (Plot.app (@Scale.legal_sub G qq1) qq15) (Plot.app
          (@Scale.legal_div_const G 2 qq1) qq28) :)
        have qq31 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance
          (Y t i) - edge g (Y t i) / 2) qq30
        have qq32 := @instHFiniteArr _ _ (instHFiniteHFin n) (@instHFiniteOfTestable _ qqi4)
        have qq33 := @instNonemptyElArr (HFin n) _ qqi2
        let qq34 := HDist.measure (HDist.unif qq3)
        have qq35 := @HMeasure.slim_of_testable _ qq34 qqi5
        have qq36 := @instModMassMeasure qq3 G (HDist.unif qq3)
        have qq37 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) ravg (instSummatorRElReval qq34) (fun i => variance (Y t i) - edge g (Y t i) / 2) qq31
        have qq38 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
        have qq39 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq35) (4 * ε) rfl
        have qq40 := Sums.mul_left _ (u (t + 1)) (Sums.add _ qq37 qq39)
        have qq55 := fun (qq41 : Probe) (qq42 : NSA.Obj.El qq41.obj → NSA.Obj.El qq3) (qq43 : Plot qq42) => have qq44 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq41 :); have qq45 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) I qq41 :); have qq46 := (Plot.app (Plot.app (@legal_variance G κ C qq41) qq44) qq45 :); have qq48 := (plot_proof (fun (qq47 : NSA.Obj.El qq41.obj) => qqi3) :);
          have qq49 := (@Plot.app _ _ _ _ _ _ _ _ qq46 (fun (qq47 : NSA.Obj.El qq41.obj) => qqi3) qq48 :); have qq51 := (plot_proof (fun (qq50 : NSA.Obj.El qq41.obj) => qqi1) :); have qq52 := (@Plot.app _ _ _ _ _ _ _ _ qq49 (fun
          (qq50 : NSA.Obj.El qq41.obj) => qqi1) qq51 :); have qq53 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t qq41 :); (Plot.app qq52 (Plot.app (Plot.app (ly qq41) qq53) qq43) :)
        have qq56 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance
          (Y t i)) qq55
        have qq57 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) ravg (instSummatorRElReval qq34) (fun i => variance (Y t i)) qq56
        have qq58 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
        have qq59 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq35) W rfl
        have qq60 := Sums.add _ (Sums.mul_left _ (u (t + 1) - 20) qq57) qq59
        have qq61 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq35 qq36 _ (@instSupportSupp qq3 qq34)
        have qq62 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq40 qq60 True.intro qqq0)); intro x
    have g0 := edge_nonneg g (Y := Y t x) (by exact fun I_1 => Plot.app (Plot.app (ly I_1) (legal_auto t I_1)) (legal_auto x I_1))
    linarith only [mul_le_mul_of_nonneg_right ub.1 g0,
      mul_le_mul_of_nonneg_right ub.2 ep.le, price t x, eq, wp, mul_nonneg np.le g0]
