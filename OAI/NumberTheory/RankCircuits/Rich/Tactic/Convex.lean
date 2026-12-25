-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Base
public import OAI.NumberTheory.EllipticRank.Oracle.Maximize
public import OAI.NumberTheory.RankCircuits.NSA.MaxRange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

variable {G : Scale} {I J : Obj} {f : I → G.R}

/-- Maximizing out an extra internal variable preserves reward.
Constant-domain convenience form of `Reward.of_max`. -/
theorem Reward.of_max_pair (h : I → J → G.R)
    (ub : ∀ i j, h i j ≤ f i)
    (eq : ∀ i, ∃ j, h i j = f i)
    (reward : Reward (fun z : I ×ᵢ J => h (ifst z) (isnd z))) :
    Reward f := by
  refine reward.of_max (hp := by (set_option backward.isDefEq.respectTransparency false in
                       let q7 := ProdObj I J
                       let q12 := ProdObj I q7
                       let q17 := Arr q12 (fixed Prop)
                       have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                         (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q52 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 J q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                         (Type u_2)) _ J _ q4 q6 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type
                         (max u_1 u_2))) _ q7 _ (fun i => q2 i × q4 i) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2))
                         (GermKit.U.standard (Type (max u_1 u_2))) _ q12 _ (fun i => q2 i × q2 i × q4 i) (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                         (fixed Prop) _ (fun i => Prop) q13 (@Transfer.tr_std q1 Type Prop) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q46 := (fun (q16 : Obj.El q17) (q18 : Reidx q1)
                         (q19 : (i : ShelfModel.Sample) → q2 (q18.run i) × q2 (q18.run i) × q4 (q18.run i) → Prop) (q20 : Rep q18.stage q16 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                         (Type u_1)) _ I _ (fun i => q2 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q3 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type
                         (max u_1 u_2))) _ q7 _ (fun i => q2 (q18.run i) × q4 (q18.run i)) q21 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ J _ _ q21 (@Rep.reidx q1 _ _ J q4 q5 q18))) :);
                         have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q44 := (fun (q24 : Obj.El q12) (q25 : Reidx q18.stage) (q26 : (i : ShelfModel.Sample) → q2 (q18.run (q25.run i)) × q2 (q18.run
                         (q25.run i)) × q4 (q18.run (q25.run i))) (q27 : Rep q25.stage q24 q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q18.run (q25.run i)))
                         (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q18) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q18.run
                         (q25.run i))) q28 (Rep.reidx (Rep.reidx q5 q18) q25) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2))
                         (GermKit.U.standard (Type (max u_1 u_2))) _ q7 _ (fun i => q2 (q18.run (q25.run i)) × q4 (q18.run (q25.run i))) q28 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q12 _ q24 _ q26 q31 q27 :);
                         have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 I q7 q24) _ q32 :); have q34 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => ρ.1.2 × ρ.2) q7
                         (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) J)
                         (isnd q24) (fun i => ⟨⟨PUnit.unit, q2 (q18.run (q25.run i))⟩, q4 (q18.run (q25.run i))⟩) (fun i => (q26 i).2) q29 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 I J (isnd q24)) _ q34 :);
                         have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 I q7 q24) _ q32 :); have q37 := (Transfer.tr_eq _ _ (ifst (isnd q24)) (ifst q24) _ _ q35 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type
                         (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ q12 _ (fun i => q2 (q18.run (q25.run i)) × q2 (q18.run (q25.run i)) × q4 (q18.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage)
                         (@Transfer.Prog.rep_readType _ _ _ _ _ q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q38 (@Transfer.tr_std q25.stage Type Prop) :);
                         have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ q16 _ (fun i => q19 (q25.run i)) q39 (Rep.reidx q20 q25) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
                         ρ.1.1.2) q12 _ q24 _ q26 q40 q27 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q12 (fixed Prop) q16 q24) _ q41 :); (Transfer.tr_eq _ _ _ (ieval q16 q24) _ _
                         (Transfer.rep_truthData _ _ q37) q42 :) :); (@Transfer.tr_all q18.stage q12 (fun i => q2 (q18.run i) × q2 (q18.run i) × q4 (q18.run i)) (fun i => truthData (ifst (isnd i) = ifst i) = ieval q16 i) (fun i i_1 =>
                         (i_1.2.1 = i_1.1) = q19 i i_1) q23 q44 :) :); have q47 := (@Transfer.tr_ex q1 q17 (fun i => q2 i × q2 i × q4 i → Prop) (fun g => ∀ (i : Obj.El q12), truthData (ifst (isnd i) = ifst i) = ieval g i) (fun i g =>
                         ∀ (i_1 : q2 i × q2 i × q4 i), (i_1.2.1 = i_1.1) = g i_1) q15 q46 :); have q50 := (fun (q48 : ShelfModel.Sample) => @AutoInt.solve (q2 q48 × q2 q48 × q4 q48) Prop (fun i => i.2.1 = i.1) :); (Transfer.doneBase q1 _
                         (Transfer.finish _ _ q47 q50) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q52 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q54 :)
                       exact AutoInt.of_pred (AutoInt.of_spec (Transfer.doneClose _ _ q56)))) (fun i z => ifst z = i) (by rintro _ _ rfl; exact ub ..) ?_
  intro i
  obtain ⟨j,e⟩ := eq i
  exact ⟨ipair i j,by simp,by simpa⟩

theorem Reward.bdd_above (hf : Reward f) : ∃ b, ∀ i, f i ≤ b := by
  cases isEmpty_or_nonempty I
  · exact ⟨0,isEmptyElim⟩
  obtain ⟨i,h⟩ := hf.exists_max
  exact ⟨_,h⟩

/-- Compose with a function admitting nonnegative subgradients on
a bounding interval; require legality of values and slopes along
the probe mesh. -/
theorem Reward.of_tangent (hf : Reward f)
    (g s : G.R → G.R)
    (a b : G.R) (ab : a ≤ b) (bound : ∀ i, f i ∈ Set.Icc a b)
    (nn : ∀ x ∈ Set.Icc a b, 0 ≤ s x)
    (tan : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, g x + s x * (y - x) ≤ g y)
    (lg : Legal (fun j => g (Scale.probeMesh a b j)))
    (ls : Legal (fun j => s (Scale.probeMesh a b j))) :
    Reward (fun i => g (f i)) := by
  let t := Scale.probeMesh a b
  have ht j : t j ∈ Set.Icc a b := Scale.probeMesh_bounds ab j
  have tg : Global t := by (set_option backward.isDefEq.respectTransparency false in
                            have q4 := fun (q1 : Probe) => have q2 := (Plot.app (@Scale.legal_probeMesh G q1) (@legal_auto _ _ _ (Scale.instAllLegalR G) a q1) :); (Plot.app q2 (@legal_auto _ _ _ (Scale.instAllLegalR G) b q1) :)
                            have q5 := @Legal.petit _ _ _ _ _ instTestableHFinHorizonN q4
                            exact Petit.global q5)
  have gg : Global (fun j => g (t j)) := lg.global
  have sg : Global (fun j => s (t j)) := ls.global
  have sn j := nn (t j) (ht j)
  refine of_max_pair (reward := by (set_option backward.isDefEq.respectTransparency false in
                     have q1 := @RichMeta.boxed_read _ _ _ _ _ _ (@isnd._proof_1 I MeshIndex) (@RichMeta.internal_push _ _ _ _ _ _ (@isInternal_const _ _ _) (@IsInternal.boxed _ _ _ (@IsInternal.id _)))
                     have q2 := Global.twoWay (Global.pull gg _ (@Boxed.internal _ _ isnd q1))
                     let q4 := ProdObj I MeshIndex
                     have q5 := @RichMeta.boxed_read _ _ _ _ _ _ (@ifst._proof_1 I MeshIndex) (@RichMeta.internal_push q4 _ _ _ _ _ (@isInternal_const q4 _ _) (@IsInternal.boxed q4 q4 _ (@IsInternal.id q4)))
                     have q11 := fun (q6 : Obj.El q4) (q7 : Obj.El q4) (q8 : isnd q6 ≍ isnd q7) => have q9 := (@HEq.refl (Scale.R G) (Scale.probeMesh a b (isnd q6)) :);
                       (@Eq.ndrec (Obj.El MeshIndex) (isnd q6) (fun i' => Scale.probeMesh a b (isnd q6) ≍ Scale.probeMesh a b i') q9 (isnd q7) (eq_of_heq q8) :)
                     have q13 := fun (q12 : Obj.El q4) => instTestableHFinHorizonN
                     have q14 := @Boxed.petit _ _ q13 isnd q1 (@Knotted.const q4 Obj MeshIndex)
                     have q15 := RichMeta.Knot.plug (OnKernel.all q11) (Petit.knotted q14)
                     have q25 := instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type u_1) × Type)))
                     have q31 := fun (q16 : Probe) => have q29 := (fun (q17 : Probe) (q18 : Obj.El (Arr q17.obj q16.obj)) (q19 : Obj.El q17.obj → Obj.El q4) (q20 : Plot q19) => have q21 := (Plot.app (@Scale.legal_probeMesh G q17)
                       (@legal_auto _ _ _ (Scale.instAllLegalR G) a q17) :); have q22 := (Plot.app q21 (@legal_auto _ _ _ (Scale.instAllLegalR G) b q17) :); have q24 := (fun (q23 : Obj.El q17.obj) => @isnd._proof_1 I MeshIndex (q19 q23) :);
                       have q26 := (@legal_auto _ _ _ q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
                       (Type u_1)) Transfer.Prog.empty I) MeshIndex) q17 :); have q27 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q26 q20 :); (@Plot.app _ _ _ _ _ _ _ _ q22 (fun i => isnd (q19 i))
                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q27) :) :); (@plot_fun q16 (fun i => Obj.El q4) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn q4)
                                                                                (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Scale.probeMesh a b (isnd i_1)) q29 :)
                     have q32 := Global.twoWay (Petit.global (Petit.of_knotted q15 q31))
                     have q33 := sub_penalty (pull hf _ (@Boxed.internal _ _ ifst q5)) (TwoWay.penalty q32)
                     have q34 := RichRules.mul_reward_left (fun (q3 : Obj.El q4) => sn (isnd q3)) (Global.pull sg _ (@Boxed.internal _ _ isnd q1)) q33
                     exact add (TwoWay.reward q2) q34)) (fun i j => g (t j) + s (t j) * (f i - t j))
    (fun i j => tan _ (ht j) _ (bound i)) ?_
  intro i
  obtain ⟨j,hj⟩ := Scale.probeMesh_surject (bound i).1 (bound i).2
  exact ⟨j,by simp [t,hj]⟩

private theorem pow_tangent {x y : G.R} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x ^ (n+1) + (n+1 : G.R) * x^n * (y-x) ≤ y ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc
      _ ≤ (x ^ (n+1) + (n+1 : G.R) * x^n * (y-x)) * y := by
        have p : 0 ≤ (n+1 : G.R) * x^n * (y-x)^2 := by (set_option backward.isDefEq.respectTransparency false in
                                                        have q1 := @IsStrictOrderedRing.toIsOrderedRing _ _ _ (@Scale.instIsStrictOrderedRingR G)
                                                        have q2 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ (@IsOrderedRing.toIsOrderedAddMonoid _ _ _ q1)
                                                        have q3 := @IsStrictOrderedRing.toZeroLEOneClass _ _ _ (@Scale.instIsStrictOrderedRingR G)
                                                        have q4 := @Field.instIsLocalRing (Scale.R G) Scale.instFieldR
                                                        have q5 := @NeZero.one _ _ (@IsLocalRing.toNontrivial _ _ q4)
                                                        have q6 := @add_nonneg _ _ _ q2 _ _ (@Nat.cast_nonneg _ _ _ q1 n) (le_of_lt (@zero_lt_one _ _ _ _ q3 q5))
                                                        have q7 := @pow_nonneg _ _ _ _ q3 (@IsOrderedRing.toPosMulMono _ _ _ q1) hx n
                                                        have q8 := @mul_nonneg _ _ _ _ _ (@IsOrderedRing.toPosMulMono _ _ _ q1) q6 q7
                                                        have q9 := @AddGroup.existsAddOfLE (Scale.R G) Scale.instFieldR.toDivisionRing.toAddGroupWithOne.toAddGroup instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE
                                                        have q10 := @sq_nonneg _ _ _ q9 (@IsOrderedRing.toPosMulMono _ _ _ q1) q2 (y - x)
                                                        exact @mul_nonneg _ _ _ _ _ (@IsOrderedRing.toPosMulMono _ _ _ q1) q8 q10)
        apply sub_nonneg.mp
        convert p using 1
        ring
      _ ≤ y ^ (n+1+1) := by
        rw [pow_succ y (n+1)]
        exact mul_le_mul_of_nonneg_right ih hy

/-- On nonnegative inputs, powering preserves rewards: tangent envelope. -/
theorem Reward.pow (nn : ∀ i, 0 ≤ f i) (hf : Reward f) (n : ℕ) :
    Reward (fun i => f i ^ n) := by
  cases n with
  | zero => simp only [pow_zero]; (set_option backward.isDefEq.respectTransparency false in
                                   exact TwoWay.reward (@TwoWay.const G I 1))
  | succ n =>
    obtain ⟨b,h⟩ := hf.bdd_above
    exact hf.of_tangent (lg := by (set_option backward.isDefEq.respectTransparency false in
                        exact fun (q1 : Probe) => have q9 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El MeshIndex) (q5 : Plot q4) => have q6 := (Plot.app (@Scale.legal_probeMesh G q2) (@legal_auto _ _ _
                          (Scale.instAllLegalR G) 0 q2) :); have q7 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (Max.max b 0) q2 :); (Plot.app (@Scale.legal_pow G (n + 1) q2) (Plot.app (Plot.app q6 q7) q5) :) :);
                          (@plot_fun q1 (fun i => Obj.El MeshIndex) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn MeshIndex) (fun i x =>
                             Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Scale.probeMesh 0 (Max.max b 0) j ^ (n + 1) :) q9 :))) (ls := by (set_option backward.isDefEq.respectTransparency false in
                        exact fun (q1 : Probe) => have q11 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El MeshIndex) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _ (Scale.instAllLegalR G)
                          (Nat.cast n + 1) q2 :); have q7 := (Plot.app (@Scale.legal_probeMesh G q2) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q2) :); have q8 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (Max.max b 0) q2 :);
                          have q9 := (Plot.app (@Scale.legal_pow G n q2) (Plot.app (Plot.app q7 q8) q5) :); (Plot.app (Plot.app (@Scale.legal_mul G q2) q6) q9 :) :);
                          (@plot_fun q1 (fun i => Obj.El MeshIndex) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn MeshIndex) (fun i x =>
                             Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => (Nat.cast n + 1) * Scale.probeMesh 0 (Max.max b 0) j ^ n :) q11 :))) (fun x => x ^ (n+1)) (fun x => (n+1 : G.R) * x ^ n)
      0 (b ⊔ 0) (le_max_right ..) (fun i => ⟨nn i,le_max_of_le_left (h i)⟩)
      (fun _ hx => by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       have q1 := @IsStrictOrderedRing.toIsOrderedRing _ _ _ (@Scale.instIsStrictOrderedRingR G)
                       have q2 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ (@IsOrderedRing.toIsOrderedAddMonoid _ _ _ q1)
                       have q3 := @IsStrictOrderedRing.toZeroLEOneClass _ _ _ (@Scale.instIsStrictOrderedRingR G)
                       have q4 := @Field.instIsLocalRing (Scale.R G) Scale.instFieldR
                       have q5 := @NeZero.one _ _ (@IsLocalRing.toNontrivial _ _ q4)
                       have q6 := @add_nonneg _ _ _ q2 _ _ (@Nat.cast_nonneg _ _ _ q1 n) (le_of_lt (@zero_lt_one _ _ _ _ q3 q5))
                       have q7 := @pow_nonneg _ _ _ _ q3 (@IsOrderedRing.toPosMulMono _ _ _ q1) (And.left hx) n
                       exact @mul_nonneg _ _ _ _ _ (@IsOrderedRing.toPosMulMono _ _ _ q1) q6 q7))
      (fun _ hx _ hy => pow_tangent hx.1 hy.1 n)

theorem TwoWay.reward_pow {n : ℕ} (hn : Even n) (hf : TwoWay f) :
    Reward (fun i => f i ^ n) :=
  (hf.reward_abs.pow (fun _ => abs_nonneg _) n).congr fun _ => hn.pow_abs _

