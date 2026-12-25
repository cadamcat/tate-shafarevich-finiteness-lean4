-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Op.Inverse

/-!
# Spectator rank lemmas
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness.Op

open OAI.NumberTheory.RankCircuits NSA Growth
variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S] {A B : Op S K G}

private theorem ratio (A : Op S K G) :
    0 ≤ (A.rawRank : ℝˢ) / hcard S ∧ (A.rawRank : ℝˢ) / hcard S ≤ 1 := by
  (suffices q0 : ∀ {x8 : Type}, ∀ (capture : Fintype x8), ∀ (x10 : Matrix x8 x8 (MonoidAlgebra K G)), @And (@LE.le ℝ _ 0 (Nat.cast (Matrix.rank (Matrix.map x10 fun a => DFunLike.coe a.coeff 1)) / Nat.cast (Nat.card x8))) (@LE.le ℝ _
     (Nat.cast (Matrix.rank (Matrix.map x10 fun a => DFunLike.coe a.coeff 1)) / Nat.cast (Nat.card x8)) 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      have q14 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (rawRank A)) (hnatCast (hcard S))
      have q15 := @hnatCast._proof_1 ℝ Real.instNatCast (rawRank A)
      have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q36 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q8 :); have q35 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i)))
        (MonoidAlgebra K G)) (q12 : Rep q10.stage A q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage ℝ 0) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run i)) q16 (Rep.reidx q6 q10) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))
        (opObj S K G) _ A _ q11 q17 q12 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 S K G qi1 qi2 qi3 A) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rawRank A) _ (fun i =>
        Matrix.rank (Matrix.map (q11 i) fun a => DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q10.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (rawRank A)) _ (fun i => Nat.cast
        (Matrix.rank (Matrix.map (q11 i) fun a => DFunLike.coe a.coeff 1))) (@Transfer.Prog.models_empty q10.stage) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q20) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 S) _ q16 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard S) _ (fun i => Nat.card (q2 (q4.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (hcard S)) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard S)) _ (fun i => Nat.cast (Nat.card (q2 (q4.run (q10.run i))))) q21 q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (rawRank A) / hnatCast (hcard S)) _ (fun i => Nat.cast (Matrix.rank (Matrix.map (q11 i) fun a => DFunLike.coe a.coeff 1)) / Nat.cast (Nat.card (q2 (q4.run
        (q10.run i))))) q13 (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q25) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
        (rawRank A) / hnatCast (hcard S)) _ (fun i => Nat.cast (Matrix.rank (Matrix.map (q11 i) fun a => DFunLike.coe a.coeff 1)) / Nat.cast (Nat.card (q2 (q4.run (q10.run i))))) (@Transfer.Prog.models_empty q10.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q28 (@Transfer.tr_std q10.stage ℝ 1) :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q29 :); have q33 := (fun (q31 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run q31))) (q5 (q10.run q31)) (q11 q31) :); have q34 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q27 q30) q33 :);
        (Transfer.doneBase q10.stage _ q34 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q9 q35 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q38 :)
      exact Transfer.doneClose _ _ q40); rename_i qc0; clear S qc0 ratio A; intro S capture A)
  constructor
  · positivity
  rw [Nat.card_eq_fintype_card]
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Matrix.rank_le_card_width _

theorem rank_hasSt (A : Op S K G) :
    HasSt ((A.rawRank : ℝˢ) / hcard S) A.rank := by
  apply has_sts
  rcases ratio A with ⟨h,k⟩
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast (rawRank A) / hnatCast (hcard S)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   have q6 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.one q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q3) }) 1 (Tropic.Step.one q5) 7 rfl rfl
   have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.one q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q3) }) 0 (Tropic.Op.sub q5 q3
     (Tropic.Step.one q5)) 7 rfl rfl
   have q8 := @Iff.mp (q3 ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 q3 (Tropic.Step.one q5))) (Tropic.Op.leSub q5 q3 (Tropic.Step.one q5)) k
   have q10 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.radd q5 _ _ _ q7 _ _ q6 q3 _ (@Tropic.spot_intro q5 _ 2 q3 7 rfl rfl) (@Tropic.Op.subRow q5 q3 _))
   have q12 := Tropic.Op.divRow q5 (hnatCast (rawRank A)) (hnatCast (hcard S))
   have q13 := Tropic.Step.inv_good q5 (hnatCast (hcard S)) (Tropic.Op.inv q5 (hnatCast (hcard S))) rfl true false
   have q14 := Tropic.Step.prod_sign q5 (hnatCast (rawRank A)) (Tropic.Op.inv q5 (hnatCast (hcard S))) q3 q12 false false (trop_hnatCast (rawRank A)) (Iff.mpr q13 (trop_hnatCast (hcard S)))
   have q17 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.one q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q3) }) 2 q3 7 rfl rfl
   have q18 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.one q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q3) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) 1))) 7 rfl rfl
   have q20 := fun (q1 : ¬Grow 2 q3 1) => have q9 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q6 q1) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
     (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q7 q8) :); have q16 := (fun (q11 : Tropic.Good q5 true true q3) => Tropic.Step.cmp_z q5 (Tropic.Step.two q5) q3 (Tropic.Step.one q5) q1 (Tropic.Step.sign_zero _ _ q14 q11) :);
     (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.one q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 2)) q17
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q9) 0 q18 q16 :)
   exact Classical.byContradiction q20)

theorem rank_nonneg (A : Op S K G) : 0 ≤ A.rank :=
  (HasSt.zero.le A.rank_hasSt).mpr (.of_le (ratio A).1)

theorem rank_le_one (A : Op S K G) : A.rank ≤ 1 :=
  (A.rank_hasSt.le HasSt.one).mpr (.of_le (ratio A).2)

@[simp] theorem rank_one [Nonempty S] : (1 : Op S K G).rank = 1 :=
  pure_one.rank_one isUnit_one

theorem rank_mono (h : A.rawRank ≤ B.rawRank) : A.rank ≤ B.rank := by
  apply (A.rank_hasSt.le B.rank_hasSt).mpr
  apply AlmostLE.of_le
  (suffices q0 : ∀ {x10 : Type}, ∀ (capture : Fintype x10), ∀ {x12 : Matrix x10 x10 (MonoidAlgebra K G)}, ∀ {x13 : Matrix x10 x10 (MonoidAlgebra K G)}, (Matrix.rank (Matrix.map x12 fun a => DFunLike.coe a.coeff 1) ≤ Matrix.rank
     (Matrix.map x13 fun a => DFunLike.coe a.coeff 1)) → @LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE (Nat.cast (Matrix.rank (Matrix.map x12 fun a => DFunLike.coe a.coeff 1)) / Nat.cast (Nat.card x10)) (Nat.cast
     (Matrix.rank (Matrix.map x13 fun a => DFunLike.coe a.coeff 1)) / Nat.cast (Nat.card x10)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q13 := opObj S K G
      let q30 : (Hy ℝ) := hnatCast (hcard S)
      have q31 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (rawRank A)) q30
      have q32 := @hnatCast._proof_1 ℝ Real.instNatCast (rawRank A)
      have q45 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (rawRank B)) q30
      have q46 := @hnatCast._proof_1 ℝ Real.instNatCast (rawRank B)
      have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q57 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q8 :); have q56 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i)))
        (MonoidAlgebra K G)) (q12 : Rep q10.stage A q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
        (Rep.reidx q3 q4) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) q14 (Rep.reidx (Rep.reidx q3 q4) q10) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q15 :); have q55 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run (q17.run i)))) (q2 (q4.run
        (q10.run (q17.run i)))) (MonoidAlgebra K G)) (q19 : Rep q17.stage B q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run i))))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run (q17.run i))) q20 (Rep.reidx
        (Rep.reidx q6 q10) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q13 _ A _ (fun i => q11 (q17.run i)) q21 (Rep.reidx q12 q17) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
        (@rawRank._proof_1 S K G qi1 qi2 qi3 A) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rawRank A) _ (fun i => Matrix.rank (Matrix.map (q11 (q17.run i)) fun a => DFunLike.coe a.coeff 1))
        (@Transfer.Prog.models_empty q17.stage) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 S K G qi1 qi2 qi3 B) _ (@Transfer.Prog.models_push _ _ _ q13 _ B _ q18 q21 q19) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rawRank B) _ (fun i => Matrix.rank (Matrix.map (q18 i) fun a => DFunLike.coe a.coeff 1)) q24 q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q26 :); have q54 := (fun (q28 : Reidx q17.stage) (q29 : ∀ (i : ShelfModel.Sample), Matrix.rank (Matrix.map (q11 (q17.run (q28.run i))) fun a => DFunLike.coe a.coeff 1) ≤ Matrix.rank (Matrix.map (q18 (q28.run i))
        fun a => DFunLike.coe a.coeff 1)) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) q28 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run
        (q10.run (q17.run (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run (q17.run (q28.run i)))) q34 (Rep.reidx
        (Rep.reidx (Rep.reidx q6 q10) q17) q28) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q13 _ A _ (fun i => q11 (q17.run (q28.run i))) q35 (Rep.reidx (Rep.reidx q12 q17) q28) :);
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 S K G qi1 qi2 qi3 A) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rawRank A) _ (fun i => Matrix.rank (Matrix.map (q11 (q17.run
        (q28.run i))) fun a => DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q28.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (rawRank A)) _ (fun i => Nat.cast (Matrix.rank (Matrix.map
        (q11 (q17.run (q28.run i))) fun a => DFunLike.coe a.coeff 1))) (@Transfer.Prog.models_empty q28.stage) (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q38) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 S) _ q34 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard S) _ (fun i => Nat.card (q2 (q4.run (q10.run (q17.run (q28.run i)))))) (@Transfer.Prog.models_empty q28.stage) q40 :);
        have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard S)) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q30 _ (fun i => Nat.cast (Nat.card (q2 (q4.run (q10.run
        (q17.run (q28.run i))))))) q39 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (rawRank A) / q30) _ (fun i => Nat.cast (Matrix.rank (Matrix.map (q11 (q17.run (q28.run i))) fun a =>
        DFunLike.coe a.coeff 1)) / Nat.cast (Nat.card (q2 (q4.run (q10.run (q17.run (q28.run i))))))) (@Transfer.Prog.models_empty q28.stage) (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q43) :); have q47 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (rawRank B) _ (fun i => Matrix.rank (Matrix.map (q18 (q28.run i)) fun a => DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (@rawRank._proof_1 S K G qi1 qi2 qi3 B) _ (@Transfer.Prog.models_push _ _ _ q13 _ B _ _ q35 (@Rep.reidx _ q13 _ B q18 q19 q28))) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (rawRank B)) _
        (fun i => Nat.cast (Matrix.rank (Matrix.map (q18 (q28.run i)) fun a => DFunLike.coe a.coeff 1))) (@Transfer.Prog.models_empty q28.stage) (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q47) :); have q49 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ q30 _ (fun i => Nat.cast (Nat.card (q2 (q4.run (q10.run (q17.run (q28.run i))))))) q48 q42 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (rawRank B) / q30) _ (fun i =>
        Nat.cast (Matrix.rank (Matrix.map (q18 (q28.run i)) fun a => DFunLike.coe a.coeff 1)) / Nat.cast (Nat.card (q2 (q4.run (q10.run (q17.run (q28.run i))))))) q44 (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q49) :);
        have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q50 :); have q53 := (Transfer.finish _ _ q51 (fun (q52 : ShelfModel.Sample) => q0 _ (q29 q52)) :); (Transfer.doneBase q28.stage _ q53 :) :);
        (Transfer.dischargeProof _ _ _ h _ q27 q54 :) :); (Transfer.discharge _ _ q13 _ _ q16 q55 :) :); (Transfer.discharge _ _ q13 _ _ q9 q56 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q59 :)
      exact Transfer.doneClose _ _ q61); rename_i qc0; clear S qc0 A B rank_mono h; intro S capture A B h)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)


theorem Pure.rank_mul_le_left (h : A.Pure) (k : B.Pure) : (A*B).rank ≤ A.rank := by
  apply rank_mono
  have e := h.matrix_mul k
  (suffices q0 : ∀ {x12 : Type}, ∀ (capture : Fintype x12), ∀ {x14 : Matrix x12 x12 (MonoidAlgebra K G)}, ∀ {x15 : Matrix x12 x12 (MonoidAlgebra K G)}, (@Eq (Matrix x12 x12 K) (@Matrix.map x12 x12 (MonoidAlgebra K G) K (@HMul.hMul
     (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G)
     (@instDistribOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) x14 x15) (fun a => DFunLike.coe a.coeff 1)) ((Matrix.map x14 fun a => DFunLike.coe a.coeff 1) * Matrix.map x15 fun a =>
     DFunLike.coe a.coeff 1)) → @LE.le ℕ _ (@Matrix.rank x12 x12 K _ _ (@Matrix.map x12 x12 (MonoidAlgebra K G) K (@HMul.hMul (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G))
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring
     (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) x14 x15) (fun a => DFunLike.coe a.coeff 1))) (Matrix.rank (Matrix.map x14 fun a => DFunLike.coe a.coeff 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q13 := opObj S K G
      let q20 := A * B
      have q22 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 A B
      let q23 := HMatrix S S (MonoidAlgebra K G)
      have q31 := @HMatrix.mul._proof_1 S S S K Field.toSemifield.toDivisionSemiring.toSemiring qi3 (matrix A) (matrix B)
      have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q58 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q8 :); have q57 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i)))
        (MonoidAlgebra K G)) (q12 : Rep q10.stage A q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
        (Rep.reidx q3 q4) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) q14 (Rep.reidx (Rep.reidx q3 q4) q10) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q15 :); have q56 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run (q17.run i)))) (q2 (q4.run
        (q10.run (q17.run i)))) (MonoidAlgebra K G)) (q19 : Rep q17.stage B q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run i))))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run i)))) q21
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run i)))) q24 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q10) q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run (q17.run i))) q25 (Rep.reidx (Rep.reidx q6 q10) q17) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q23 _ A _ (fun i => q11 (q17.run i)) q26 (Rep.reidx q12 q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q23 _ B _ q18 q27 q19 :); have q29 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q13
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) q20 (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩) (fun i => q11 (q17.run i) * q18 i) q21
        (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q28) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2 q20) _ q29 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2 A) _
        (@Transfer.Prog.models_push _ _ _ q13 _ A _ _ q21 (Rep.reidx q12 q17)) :); have q33 := (@Transfer.Prog.models_push q17.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 K) (HMatrix S S K) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin) (matrix A)
        (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩, q2 (q4.run (q10.run (q17.run i)))⟩, q2 (q4.run (q10.run (q17.run i)))⟩, q5 (q10.run (q17.run i))⟩) (fun i => Matrix.map (q11 (q17.run i)) fun a =>
        DFunLike.coe a.coeff 1) q26 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2 B) _ (@Transfer.Prog.models_push _ _ _ q13 _ B _ q18 q21 q19) :); have q35 := (@Transfer.Prog.models_push q17.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 K) (HMatrix S S K) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 K) (HMatrix S S K) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2)
        (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin) (matrix A)) (matrix B) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩, q2 (q4.run (q10.run
        (q17.run i)))⟩, q2 (q4.run (q10.run (q17.run i)))⟩, q5 (q10.run (q17.run i))⟩, Matrix.map (q11 (q17.run i)) fun a => DFunLike.coe a.coeff 1⟩) (fun i => Matrix.map (q18 i) fun a => DFunLike.coe a.coeff 1) q33 q34 :);
        have q36 := (Transfer.tr_eq _ _ (matrix q20) (matrix A * matrix B) _ _ q30 (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q35) :); have q55 := (fun (q37 : Reidx q17.stage) (q38 : ∀ (i : ShelfModel.Sample), (Matrix.map (q11 (q17.run
        (q37.run i)) * q18 (q37.run i)) fun a => DFunLike.coe a.coeff 1) = (Matrix.map (q11 (q17.run (q37.run i))) fun a => DFunLike.coe a.coeff 1) * Matrix.map (q18 (q37.run i)) fun a => DFunLike.coe a.coeff 1) => have q39 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) q37 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run (q37.run i)))))
        (@Transfer.Prog.models_empty q37.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run (q37.run i))))) q40 q39 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run (q37.run i))))) q41 q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
        (FintObj S) _ idxFin _ (fun i => q5 (q10.run (q17.run (q37.run i)))) q42 (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q10) q17) q37) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K G)) q23 _ A _ (fun i => q11 (q17.run (q37.run i))) q43 (@Rep.reidx _ q13 _ A _ (Rep.reidx q12 q17) q37) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q23 _ B _
        (fun i => q18 (q37.run i)) q44 (@Rep.reidx _ q13 _ B q18 q19 q37) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run (q17.run (q37.run i)))) q40 (@Rep.reidx _ _ _ _ _
        (Rep.reidx (Rep.reidx q6 q10) q17) q37) :); have q47 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q13 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxFin) q20 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run
        (q37.run i))))⟩, q5 (q10.run (q17.run (q37.run i)))⟩) (fun i => q11 (q17.run (q37.run i)) * q18 (q37.run i)) q46 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q45) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
        (@rawRank._proof_1 S K G qi1 qi2 qi3 q20) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rawRank q20) _ (fun i => Matrix.rank (Matrix.map (q11 (q17.run (q37.run i)) * q18 (q37.run i)) fun a =>
        DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q37.stage) q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 S K G qi1 qi2 qi3 A) _ (@Transfer.Prog.models_push _ _ _ q13 _ A _ _ q46
        (@Rep.reidx _ q13 _ A _ (Rep.reidx q12 q17) q37)) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rawRank A) _ (fun i => Matrix.rank (Matrix.map (q11 (q17.run (q37.run i))) fun a =>
        DFunLike.coe a.coeff 1)) q49 q50 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q51 :); have q54 := (Transfer.finish _ _ q52 (fun (q53 : ShelfModel.Sample) => q0 _ (q38 q53)) :);
        (Transfer.doneBase q37.stage _ q54 :) :); (Transfer.dischargeProof _ _ _ e _ q36 q55 :) :); (Transfer.discharge _ _ q13 _ _ q16 q56 :) :); (Transfer.discharge _ _ q13 _ _ q9 q57 :) :); (Transfer.discharge _ _ (FintObj S) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :)
      exact Transfer.doneClose _ _ q62); rename_i qc0; clear S qc0 A B rank_mul_le_left h k e; intro S capture A B e)
  rw [e]
  exact Matrix.rank_mul_le_left ..

theorem Pure.rank_mul_le_right (h : A.Pure) (k : B.Pure) : (A*B).rank ≤ B.rank := by
  apply rank_mono
  have e := h.matrix_mul k
  (suffices q0 : ∀ {x12 : Type}, ∀ (capture : Fintype x12), ∀ {x14 : Matrix x12 x12 (MonoidAlgebra K G)}, ∀ {x15 : Matrix x12 x12 (MonoidAlgebra K G)}, (@Eq (Matrix x12 x12 K) (@Matrix.map x12 x12 (MonoidAlgebra K G) K (@HMul.hMul
     (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G)
     (@instDistribOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) x14 x15) (fun a => DFunLike.coe a.coeff 1)) ((Matrix.map x14 fun a => DFunLike.coe a.coeff 1) * Matrix.map x15 fun a =>
     DFunLike.coe a.coeff 1)) → @LE.le ℕ _ (@Matrix.rank x12 x12 K _ _ (@Matrix.map x12 x12 (MonoidAlgebra K G) K (@HMul.hMul (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G))
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring
     (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) x14 x15) (fun a => DFunLike.coe a.coeff 1))) (Matrix.rank (Matrix.map x15 fun a => DFunLike.coe a.coeff 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q13 := opObj S K G
      let q20 := A * B
      have q22 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 A B
      let q23 := HMatrix S S (MonoidAlgebra K G)
      have q31 := @HMatrix.mul._proof_1 S S S K Field.toSemifield.toDivisionSemiring.toSemiring qi3 (matrix A) (matrix B)
      have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q58 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q8 :); have q57 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i)))
        (MonoidAlgebra K G)) (q12 : Rep q10.stage A q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
        (Rep.reidx q3 q4) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) q14 (Rep.reidx (Rep.reidx q3 q4) q10) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q15 :); have q56 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run (q17.run i)))) (q2 (q4.run
        (q10.run (q17.run i)))) (MonoidAlgebra K G)) (q19 : Rep q17.stage B q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run i))))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run i)))) q21
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run i)))) q24 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q10) q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run (q17.run i))) q25 (Rep.reidx (Rep.reidx q6 q10) q17) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q23 _ A _ (fun i => q11 (q17.run i)) q26 (Rep.reidx q12 q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q23 _ B _ q18 q27 q19 :); have q29 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q13
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) q20 (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩) (fun i => q11 (q17.run i) * q18 i) q21
        (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q28) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2 q20) _ q29 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2 A) _
        (@Transfer.Prog.models_push _ _ _ q13 _ A _ _ q21 (Rep.reidx q12 q17)) :); have q33 := (@Transfer.Prog.models_push q17.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 K) (HMatrix S S K) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin) (matrix A)
        (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩, q2 (q4.run (q10.run (q17.run i)))⟩, q2 (q4.run (q10.run (q17.run i)))⟩, q5 (q10.run (q17.run i))⟩) (fun i => Matrix.map (q11 (q17.run i)) fun a =>
        DFunLike.coe a.coeff 1) q26 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2 B) _ (@Transfer.Prog.models_push _ _ _ q13 _ B _ q18 q21 q19) :); have q35 := (@Transfer.Prog.models_push q17.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 K) (HMatrix S S K) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 K) (HMatrix S S K) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2)
        (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin) (matrix A)) (matrix B) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩, q2 (q4.run (q10.run
        (q17.run i)))⟩, q2 (q4.run (q10.run (q17.run i)))⟩, q5 (q10.run (q17.run i))⟩, Matrix.map (q11 (q17.run i)) fun a => DFunLike.coe a.coeff 1⟩) (fun i => Matrix.map (q18 i) fun a => DFunLike.coe a.coeff 1) q33 q34 :);
        have q36 := (Transfer.tr_eq _ _ (matrix q20) (matrix A * matrix B) _ _ q30 (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q35) :); have q55 := (fun (q37 : Reidx q17.stage) (q38 : ∀ (i : ShelfModel.Sample), (Matrix.map (q11 (q17.run
        (q37.run i)) * q18 (q37.run i)) fun a => DFunLike.coe a.coeff 1) = (Matrix.map (q11 (q17.run (q37.run i))) fun a => DFunLike.coe a.coeff 1) * Matrix.map (q18 (q37.run i)) fun a => DFunLike.coe a.coeff 1) => have q39 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) q37 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run (q37.run i)))))
        (@Transfer.Prog.models_empty q37.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run (q37.run i))))) q40 q39 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run (q37.run i))))) q41 q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
        (FintObj S) _ idxFin _ (fun i => q5 (q10.run (q17.run (q37.run i)))) q42 (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q10) q17) q37) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K G)) q23 _ A _ (fun i => q11 (q17.run (q37.run i))) q43 (@Rep.reidx _ q13 _ A _ (Rep.reidx q12 q17) q37) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q23 _ B _
        (fun i => q18 (q37.run i)) q44 (@Rep.reidx _ q13 _ B q18 q19 q37) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run (q17.run (q37.run i)))) q40 (@Rep.reidx _ _ _ _ _
        (Rep.reidx (Rep.reidx q6 q10) q17) q37) :); have q47 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q13 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxFin) q20 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run
        (q37.run i))))⟩, q5 (q10.run (q17.run (q37.run i)))⟩) (fun i => q11 (q17.run (q37.run i)) * q18 (q37.run i)) q46 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q45) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
        (@rawRank._proof_1 S K G qi1 qi2 qi3 q20) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rawRank q20) _ (fun i => Matrix.rank (Matrix.map (q11 (q17.run (q37.run i)) * q18 (q37.run i)) fun a =>
        DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q37.stage) q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 S K G qi1 qi2 qi3 B) _ (@Transfer.Prog.models_push _ _ _ q13 _ B _ _ q46
        (@Rep.reidx _ q13 _ B q18 q19 q37)) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rawRank B) _ (fun i => Matrix.rank (Matrix.map (q18 (q37.run i)) fun a => DFunLike.coe a.coeff 1)) q49 q50 :);
        have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q51 :); have q54 := (Transfer.finish _ _ q52 (fun (q53 : ShelfModel.Sample) => q0 _ (q38 q53)) :); (Transfer.doneBase q37.stage _ q54 :) :);
        (Transfer.dischargeProof _ _ _ e _ q36 q55 :) :); (Transfer.discharge _ _ q13 _ _ q16 q56 :) :); (Transfer.discharge _ _ q13 _ _ q9 q57 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :)
      exact Transfer.doneClose _ _ q62); rename_i qc0; clear S qc0 A B rank_mul_le_right h k e; intro S capture A B e)
  rw [e]
  exact Matrix.rank_mul_le_right ..

theorem rawRank_mask (f : IPred S) :
    (mask f : Op S K G).rawRank = (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => ℕ) (fun ρ => Nat.card { i // (delta% ρ.2) i }) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
      (delta% ρ.2) → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) f) (fixed ℕ) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                         (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                         (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q13 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop)
                                         (q9 : Rep q7.stage f q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                         (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ f _ q8 q10 q9 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) _
                                         (fixed ℕ) _ q11 (@Transfer.tr_std q7.stage Type ℕ) :); (Transfer.doneBase q7.stage _ q12 :) :); (Transfer.discharge _ _ (IPred S) _ _ q6 q13 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q14 :)
                                       exact Transfer.doneClose _ _ q16))) := by
  (suffices q0 : ∀ {x8 : Type}, ∀ (capture : Fintype x8), ∀ (x10 : DecidableEq x8), ∀ (x11 : x8 → Prop), @Eq ℕ (@Matrix.rank x8 x8 K _ _ (@Matrix.map x8 x8 (MonoidAlgebra K G) K (@Matrix.diagonal x8 (MonoidAlgebra K G) _ _ (fun (i : x8) =>
     @ite (MonoidAlgebra K G) (x11 i) (Classical.propDecidable (x11 i)) 1 0)) (fun a => DFunLike.coe a.coeff 1))) (Nat.card { i // x11 i }) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      have q38 := fun (q23 : ShelfModel.Stage) => have q36 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q23 S q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q24
        (@Transfer.Prog.models_empty q23) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q26 (@Transfer.tr_std q23 Type Prop) :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q35 := (fun (q29 : Reidx q23) (q30 : (i : ShelfModel.Sample) → q24 (q29.run i) → Prop) (q31 : Rep q29.stage f q30) =>
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q24 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q25 q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Prop) (IPred S) _ f _ q30 q32 q31 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) _ (fixed ℕ) _ q33 (@Transfer.tr_std q29.stage Type ℕ) :); (Transfer.doneBase q29.stage _ q34 :) :);
        (Transfer.discharge _ _ (IPred S) _ _ q28 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) Type) q36 :)
      have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q48 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q46 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q7.run i)))) idxDec q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10
        (@Transfer.tr_std q7.stage Type Prop) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q45 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q13.run i))) → Prop)
        (q15 : Rep q13.stage f q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q8 (q13.run i)) q16 (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → Prop) (IPred S) _ f _ q14 q17 q15 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 f) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _
        (fun i => q5 (q7.run (q13.run i))) q16 (Rep.reidx (Rep.reidx q6 q7) q13) :); have q21 := (@Transfer.Prog.models_push q13.stage ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))
        (opObj S K G) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxFin) (mask f) (fun i => ⟨⟨PUnit.unit, q2
        (q4.run (q7.run (q13.run i)))⟩, q5 (q7.run (q13.run i))⟩) (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q4.run (q7.run (q13.run i)))) (MonoidAlgebra K G) _ _ (fun (x29 : q2 (q4.run (q7.run (q13.run i)))) => @ite
        (MonoidAlgebra K G) (q14 i x29) (Classical.propDecidable (q14 i x29)) 1 0)) q20 q19 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 S K G qi1 qi2 qi3 (mask f)) _ q21 :);
        have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ q14 q16 q15) :); have q40 := (Transfer.tr_eq _ _ (rawRank (K := K) (G := G) (mask f)) _ _ _ q22 q39 :);
        have q43 := (fun (q41 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run (q13.run q41)))) (q5 (q7.run (q13.run q41))) (q8 (q13.run q41)) (q14 q41) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q40 q43) :) :);
        (Transfer.discharge _ _ (IPred S) _ _ q12 q45 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ S q2 q3 q4))) q46 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q48 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :)
      exact Transfer.doneClose _ _ q52); rename_i qc0; clear S qc0 rawRank_mask f; intro S capture capture f)
  classical
  let M := Matrix.diagonal (fun i => if f i then (1 : K) else 0)
  apply Eq.trans (b := M.rank)
  · congr 1
    ext i j
    simp [M, Matrix.diagonal_apply]
    split_ifs <;> simp [MonoidAlgebra.one_def]
  · simp [M, Matrix.rank_diagonal, Nat.card_eq_fintype_card]

theorem mask_rank_add (f g : IPred S) (h : mask f * (mask g : Op S K G) = 0) :
    (mask f + (mask g : Op S K G)).rank = (mask f : Op S K G).rank + (mask g : Op S K G).rank := by
  apply (rank_hasSt _).unique
  suffices ((mask f + (mask g : Op S K G)).rawRank : ℝˢ) =
      ((mask f : Op S K G).rawRank : ℝˢ) + ((mask g : Op S K G).rawRank : ℝˢ) by
    rw [this,add_div]; exact (rank_hasSt _).add (rank_hasSt _)

  have hfg : ∀ i, i ∈ f → i ∈ g → False := by
    intro i hi hj
    (suffices q0 : ∀ {x13 : Type}, ∀ (capture : Fintype x13), ∀ (x15 : DecidableEq x13), ∀ (x16 : x13 → Prop), ∀ (x17 : x13 → Prop), (@Eq (Matrix x13 x13 (MonoidAlgebra K G)) (@HMul.hMul (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13
       (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x13 x13 x13 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring
       (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) (@Matrix.diagonal x13 (MonoidAlgebra K G) _ _ (fun (x18 : x13) => @ite (MonoidAlgebra K G) (x16 x18) (Classical.propDecidable (x16 x18)) 1 0))
       (@Matrix.diagonal x13 (MonoidAlgebra K G) _ _ (fun (x18 : x13) => @ite (MonoidAlgebra K G) (x17 x18) (Classical.propDecidable (x17 x18)) 1 0))) (@OfNat.ofNat (Matrix x13 x13 (MonoidAlgebra K G)) (nat_lit 0) (@Zero.toOfNat0
       (Matrix x13 x13 (MonoidAlgebra K G)) (@Matrix.zero x13 x13 (MonoidAlgebra K G) (@AddZero.toZero (MonoidAlgebra K G) (@AddZeroClass.toAddZero (MonoidAlgebra K G) (@AddMonoid.toAddZeroClass
       (MonoidAlgebra K G) MonoidAlgebra.ring.toAddMonoid))))))) → ∀ (i : x13), x16 i → x17 i → False from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3
        let q11 := fixed Prop
        have q23 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (mask f) (mask g)
        have q35 := @HMatrix.instZeroEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddZeroClass.toZero
        have q77 := fun (q1 : ShelfModel.Stage) => have q75 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q73 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
          (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q71 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage
          (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q7.run i)))) idxDec q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run i)))
          (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i => Prop) q10 (@Transfer.tr_std q7.stage Type Prop) :);
          have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q70 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q14.run i))) → Prop) (q16 : Rep q14.stage f q15) =>
          have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :);
          have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i => Prop) q17 (@Transfer.tr_std q14.stage Type Prop) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :);
          have q69 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q14.run (q20.run i)))) → Prop) (q22 : Rep q20.stage g q21) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q7) q14) q20 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q14.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q24 :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q14.run (q20.run i))))) q25 q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q14.run (q20.run i))))) q26 q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q5 (q7.run (q14.run
          (q20.run i)))) q27 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q5 q6 q7) q14) q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q8 (q14.run
          (q20.run i))) q25 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q8 q9 q14) q20) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ f _ (fun i => q15 (q20.run i)) q29 (Rep.reidx q16 q20) :);
          have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 f) _ q30 :); have q32 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
          Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin) (mask f) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q14.run (q20.run i))))⟩, q2 (q4.run (q7.run (q14.run (q20.run i))))⟩, q2 (q4.run (q7.run (q14.run
          (q20.run i))))⟩, q5 (q7.run (q14.run (q20.run i)))⟩) (fun (x45 : ShelfModel.Sample) => @Matrix.diagonal (q2 (q4.run (q7.run (q14.run (q20.run x45))))) (MonoidAlgebra K G) _ _ (fun (x46 : q2 (q4.run (q7.run (q14.run
          (q20.run x45))))) => @ite (MonoidAlgebra K G) (q15 (q20.run x45) x46) (Classical.propDecidable (q15 (q20.run x45) x46)) 1 0)) q28 q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 g) _
          (@Transfer.Prog.models_push _ _ _ _ _ g _ q21 q29 q22) :); have q34 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2
          (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
          Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin) (mask f)) (mask g) (fun (x47 : ShelfModel.Sample) => @Sigma.mk ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
          Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q14.run (q20.run x47))))⟩, q2 (q4.run (q7.run (q14.run (q20.run x47))))⟩, q2 (q4.run (q7.run (q14.run (q20.run x47))))⟩, q5 (q7.run (q14.run
          (q20.run x47)))⟩) (@Matrix.diagonal (q2 (q4.run (q7.run (q14.run (q20.run x47))))) (MonoidAlgebra K G) _ _ (fun (x48 : q2 (q4.run (q7.run (q14.run (q20.run x47))))) => @ite (MonoidAlgebra K G) (q15 (q20.run x47) x48)
          (Classical.propDecidable (q15 (q20.run x47) x48)) 1 0))) (fun (x47 : ShelfModel.Sample) => @Matrix.diagonal (q2 (q4.run (q7.run (q14.run (q20.run x47))))) (MonoidAlgebra K G) _ _ (fun (x48 : q2 (q4.run (q7.run (q14.run
          (q20.run x47))))) => @ite (MonoidAlgebra K G) (q21 x47 x48) (Classical.propDecidable (q21 x47 x48)) 1 0)) q32 q33 :); have q36 := (Transfer.tr_eq (opObj S K G) _ (mask f * mask g) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q34)
          (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q26) :); have q68 := (fun (q37 : Reidx q20.stage) (q38 : ∀ (x51 : ShelfModel.Sample), @Eq (Matrix (q2 (q4.run (q7.run (q14.run (q20.run (q37.run x51)))))) (q2 (q4.run (q7.run (q14.run
          (q20.run (q37.run x51)))))) (MonoidAlgebra K G)) (@HMul.hMul (Matrix (q2 (q4.run (q7.run (q14.run (q20.run (q37.run x51)))))) (q2 (q4.run (q7.run (q14.run (q20.run (q37.run x51)))))) (MonoidAlgebra K G)) (Matrix (q2 (q4.run
          (q7.run (q14.run (q20.run (q37.run x51)))))) (q2 (q4.run (q7.run (q14.run (q20.run (q37.run x51)))))) (MonoidAlgebra K G)) (Matrix (q2 (q4.run (q7.run (q14.run (q20.run (q37.run x51)))))) (q2 (q4.run (q7.run (q14.run (q20.run
          (q37.run x51)))))) (MonoidAlgebra K G)) _ (@Matrix.diagonal (q2 (q4.run (q7.run (q14.run (q20.run (q37.run x51)))))) (MonoidAlgebra K G) _ _ (fun (x52 : q2 (q4.run (q7.run (q14.run (q20.run (q37.run x51)))))) => @ite
          (MonoidAlgebra K G) (q15 (q20.run (q37.run x51)) x52) (Classical.propDecidable (q15 (q20.run (q37.run x51)) x52)) 1 0)) (@Matrix.diagonal (q2 (q4.run (q7.run (q14.run (q20.run (q37.run x51)))))) (MonoidAlgebra K G) _ _ (fun
          (x52 : q2 (q4.run (q7.run (q14.run (q20.run (q37.run x51)))))) => @ite (MonoidAlgebra K G) (q21 (q37.run x51) x52) (Classical.propDecidable (q21 (q37.run x51) x52)) 1 0))) 0) => have q66 := (fun (q39 : Reidx q37.stage)
          (q40 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q14.run (q20.run (q37.run (q39.run i))))))) (q41 : Rep q39.stage i q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2
          (q4.run (q7.run (q14.run (q20.run (q37.run (q39.run i))))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ q24 q37) q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q11 _ (fun i => Prop) q42 (@Transfer.tr_std q39.stage Type Prop) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S q11) _ f _ (fun i => q15 (q20.run (q37.run (q39.run i)))) q43
          (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (Rep.reidx q16 q20) q37) q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ q40 q44 q41 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 S q11 f i) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Prop) q11 _ (ieval f i) _ (fun i => q15 (q20.run (q37.run (q39.run i))) (q40 i)) (@Transfer.Prog.models_empty q39.stage) q46 :);
          have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q47 :); have q65 := (fun (q49 : Reidx q39.stage) (q50 : ∀ (i : ShelfModel.Sample), q15 (q20.run (q37.run (q39.run (q49.run i)))) (q40 (q49.run i))) =>
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q14.run (q20.run (q37.run (q39.run (q49.run i)))))))) (@Transfer.Prog.models_empty q49.stage)
          (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ q24 q37) q39) q49) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i => Prop) q51
          (@Transfer.tr_std q49.stage Type Prop) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S q11) _ g _ (fun i => q21 (q37.run (q39.run (q49.run i)))) q52 (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g _
          (@Rep.reidx _ _ _ g q21 q22 q37) q39) q49) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ (fun i => q40 (q49.run i)) q53 (@Rep.reidx _ S _ i q40 q41 q49) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 S q11 g i) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Prop) q11 _ (ieval g i) _ (fun i => q21 (q37.run (q39.run (q49.run i))) (q40 (q49.run i))) (@Transfer.Prog.models_empty q49.stage) q55 :);
          have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q56 :); have q64 := (fun (q58 : Reidx q49.stage) (q59 : ∀ (i : ShelfModel.Sample), q21 (q37.run (q39.run (q49.run (q58.run i)))) (q40 (q49.run (q58.run i)))) =>
          have q62 := (fun (q60 : ShelfModel.Sample) => q0 _ _ _ _ (q38 (q39.run (q49.run (q58.run q60)))) _ (q50 (q58.run q60)) (q59 q60) :); have q63 := (Transfer.finish _ _ (@Transfer.tr_const q58.stage False) q62 :);
          (Transfer.doneBase q58.stage _ q63 :) :); (Transfer.dischargeProof _ _ _ hj _ q57 q64 :) :); (Transfer.dischargeProof _ _ _ hi _ q48 q65 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ _ _ S _ q24 q37) q66 :) :);
          (Transfer.dischargeProof _ _ _ h _ q36 q68 :) :); (Transfer.discharge _ _ (IPred S) _ _ q19 q69 :) :); (Transfer.discharge _ _ (IPred S) _ _ q13 q70 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ S q2 q3 q4))) q71 :) :); (Transfer.discharge _ _ (FintObj S) _ _
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q75 :)
        exact Transfer.doneClose _ _ q77); rename_i qc0; clear S qc0 mask_rank_add f g h i hi hj; intro S capture capture f g h i hi hj)
    have := congrArg (fun M => M i i) h
    simp [hi,hj] at this
  have he : mask f + (mask g : Op S K G) = mask (S := S) (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) × ((delta% (delta% ρ.1).2) → Prop)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Prop) (fun ρ i =>
    (delta% (delta% ρ.1).2) i ∨ (delta% ρ.2) i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    (delta% ρ.2) → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) f) g) (IPred S) (by
                                                             (set_option backward.isDefEq.respectTransparency false in
                                                              have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                                                                (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q23 := (fun (q7 : Reidx q1)
                                                                (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : Rep q7.stage f q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
                                                                (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q7.stage Type Prop) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q22 := (fun
                                                                (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) → Prop) (q15 : Rep q13.stage g q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :);
                                                                have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ f _ (fun i => q8 (q13.run i)) q16 (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _
                                                                (fun ρ => ρ.1.2 → Prop) (IPred S) _ g _ q14 q17 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q16
                                                                (@Transfer.tr_std q13.stage Type Prop) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q13.stage
                                                                ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∨ ρ.2 i) (Transfer.Prog.push
                                                                ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S)
                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) f) g) (IPred S) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run i))⟩, q8
                                                                (q13.run i)⟩, q14 i⟩) q18 q20 :); (Transfer.doneBase q13.stage _ q21 :) :); (Transfer.discharge _ _ (IPred S) _ _ q12 q22 :) :); (Transfer.discharge _ _
                                                                (IPred S) _ _ q6 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
                                                              exact Transfer.doneClose _ _ q26))) := by
    (suffices q0 : ∀ {x11 : Type}, ∀ (x12 : x11 → Prop), ∀ (x13 : x11 → Prop), (∀ (i : x11), x12 i → x13 i → False) → ∀ (capture : DecidableEq x11), @Eq (Matrix x11 x11 (MonoidAlgebra K G)) (@HAdd.hAdd (Matrix x11 x11 (MonoidAlgebra K G))
       (Matrix x11 x11 (MonoidAlgebra K G)) (Matrix x11 x11 (MonoidAlgebra K G)) (@instHAdd (Matrix x11 x11 (MonoidAlgebra K G)) (@Matrix.add x11 x11 (MonoidAlgebra K G) (@AddCommMagma.toAdd (MonoidAlgebra K G)
       (@AddCommSemigroup.toAddCommMagma (MonoidAlgebra K G) (@AddCommMonoid.toAddCommSemigroup (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommMonoid))))) (@Matrix.diagonal x11 (MonoidAlgebra K G) _ _ (fun (i : x11) => @ite
       (MonoidAlgebra K G) (x12 i) (Classical.propDecidable (x12 i)) 1 0)) (@Matrix.diagonal x11 (MonoidAlgebra K G) _ _ (fun (i : x11) => @ite (MonoidAlgebra K G) (x13 i) (Classical.propDecidable (x13 i)) 1 0))) (@Matrix.diagonal x11
       (MonoidAlgebra K G) _ _ (fun (i : x11) => @ite (MonoidAlgebra K G) ((fun i => x12 i ∨ x13 i) i) (Classical.propDecidable ((fun i => x12 i ∨ x13 i) i)) 1 0)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3
        have q40 := @HMatrix.instAddEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd (mask f) (mask g)
        let q50 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty S) f) g
        have q76 := fun (q51 : ShelfModel.Stage) => have q74 := (fun (q52 : ShelfModel.Sample → Type) (q53 : Rep q51 S q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q52
          (@Transfer.Prog.models_empty q51) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q54 (@Transfer.tr_std q51 Type Prop) :);
          have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q73 := (fun (q57 : Reidx q51) (q58 : (i : ShelfModel.Sample) → q52 (q57.run i) → Prop) (q59 : Rep q57.stage f q58) =>
          have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q52 (q57.run i)) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q53 q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q60 (@Transfer.tr_std q57.stage Type Prop) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :); have q72 := (fun (q63 : Reidx q57.stage)
          (q64 : (i : ShelfModel.Sample) → q52 (q57.run (q63.run i)) → Prop) (q65 : Rep q63.stage g q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q52 (q57.run (q63.run i)))
          (@Transfer.Prog.models_empty q63.stage) (Rep.reidx (Rep.reidx q53 q57) q63) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ f _ (fun i => q58 (q63.run i)) q66 (Rep.reidx q59 q63) :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ g _ q64 q67 q65 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q66
          (@Transfer.tr_std q63.stage Type Prop) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q69 :); have q71 := (@Transfer.Prog.fits q63.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∨ ρ.2 i) q50 (IPred S) (fun i => ⟨⟨⟨PUnit.unit, q52 (q57.run (q63.run i))⟩, q58 (q63.run i)⟩, q64 i⟩) q68 q70 :);
          (Transfer.doneBase q63.stage _ q71 :) :); (Transfer.discharge _ _ (IPred S) _ _ q62 q72 :) :); (Transfer.discharge _ _ (IPred S) _ _ q56 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 1) Type) q74 :)
        have q77 := Transfer.doneClose _ _ q76
        let q78 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∨ ρ.2 i) q50 (IPred S) q77
        have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :);
          have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q90 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : Rep q7.stage f q8) => have q10 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q7.stage Type Prop) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q89 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2
          (q7.run (q13.run i)) → Prop) (q15 : Rep q13.stage g q14) => have q33 := (fun (q16 : Obj.El S) (q17 : Reidx q13.stage) (q18 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q17.run i)))) (q19 : Rep q17.stage q16 q18) =>
          have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q17) :);
          have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q20 (@Transfer.tr_std q17.stage Type Prop) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
          (Arr S (fixed Prop)) _ f _ (fun i => q8 (q13.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q9 q13) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q16 _ q18 q22 q19 :);
          have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) f q16) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval f q16) _ (fun i => q8 (q13.run (q17.run i)) (q18 i))
          (@Transfer.Prog.models_empty q17.stage) q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Prop)) _ g _ (fun i => q14
          (q17.run i)) q21 (Rep.reidx q15 q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q16 _ q18 q27 q19 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) g q16) _ q28 :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval g q16) _ (fun i => q14 (q17.run i) (q18 i)) (@Transfer.Prog.models_empty q17.stage) q29 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2) _ _ q30 :); have q32 := (Transfer.tr_arrow (q16 ∈ g) _ _ _ q31 (@Transfer.tr_const q17.stage False) :); (Transfer.tr_arrow (q16 ∈ f) _ _ _ q26 q32 :) :); have q34 := (Transfer.tr_all _ _ (fun i => i ∈ f → i ∈ g → False)
          (fun i i_1 => q8 (q13.run i) i_1 → q14 i i_1 → False) (Rep.reidx (Rep.reidx q3 q7) q13) q33 :); have q88 := (fun (q35 : Reidx q13.stage) (q36 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q7.run (q13.run (q35.run i)))), q8 (q13.run
          (q35.run i)) i_1 → q14 (q35.run i) i_1 → False) => have q86 := (fun (q37 : Reidx q35.stage) (q38 : (i : ShelfModel.Sample) → DecidableEq (q2 (q7.run (q13.run (q35.run (q37.run i)))))) (q39 : Rep q37.stage (I := DecEqObj S)
          (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q7.run (q13.run (q35.run (q37.run i)))))) idxDec q38) => have q41 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q35) q37 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run (q35.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) q41 :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run (q35.run (q37.run i))))) q42 q41 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2)
          (DecEqObj S) _ idxDec _ q38 q42 q39 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ f _ (fun i => q8 (q13.run (q35.run (q37.run i)))) q44 (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q35) q37) :);
          have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 f) _ q45 :); have q47 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G))
          (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) (mask f)
          (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q13.run (q35.run (q37.run i))))⟩, q2 (q7.run (q13.run (q35.run (q37.run i))))⟩) (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q7.run (q13.run (q35.run (q37.run i)))))
          (MonoidAlgebra K G) _ _ (fun (x42 : q2 (q7.run (q13.run (q35.run (q37.run i))))) => @ite (MonoidAlgebra K G) (q8 (q13.run (q35.run (q37.run i))) x42) (Classical.propDecidable (q8 (q13.run (q35.run
          (q37.run i))) x42)) 1 0)) q43 q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 g) _ (@Transfer.Prog.models_push _ _ _ _ _ g _ _ q44 (@Rep.reidx _ _ _ g _
          (@Rep.reidx _ _ _ g q14 q15 q35) q37)) :); have q49 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G))
          (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) (mask f)) (mask g) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type)
          (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (⟨⟨PUnit.unit, q2 (q7.run (q13.run (q35.run (q37.run i))))⟩, q2 (q7.run (q13.run (q35.run (q37.run i))))⟩) (@Matrix.diagonal (q2 (q7.run (q13.run (q35.run (q37.run i)))))
          (MonoidAlgebra K G) _ _ (fun (x44 : q2 (q7.run (q13.run (q35.run (q37.run i))))) => @ite (MonoidAlgebra K G) (q8 (q13.run (q35.run (q37.run i))) x44) (Classical.propDecidable (q8 (q13.run (q35.run (q37.run i))) x44)) 1 0))) (fun
          (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q7.run (q13.run (q35.run (q37.run i))))) (MonoidAlgebra K G) _ _ (fun (x44 : q2 (q7.run (q13.run (q35.run (q37.run i))))) => @ite (MonoidAlgebra K G) (q14 (q35.run (q37.run i)) x44)
          (Classical.propDecidable (q14 (q35.run (q37.run i)) x44)) 1 0)) q47 q48 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ q77 _ (@Transfer.Prog.models_push _ _ _ _ _ g _ _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q42 (Rep.reidx
          (Rep.reidx (Rep.reidx q9 q13) q35) q37)) (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q14 q15 q35) q37)) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ q78 _ (fun i i_1 => q8 (q13.run (q35.run
          (q37.run i))) i_1 ∨ q14 (q35.run (q37.run i)) i_1) q44 q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 q78) _ q80 :); have q82 := (Transfer.tr_eq (opObj S K G) _ _ (mask q78) _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q49) q81 :); have q84 := (fun (q83 : ShelfModel.Sample) => q0 _ _ (q36 (q37.run q83)) (q38 q83) :); (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q82 q84) :) :);
          (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ S _ (Rep.reidx
          (Rep.reidx q3 q7) q13) q35))) q86 :) :); (Transfer.dischargeProof _ _ _ hfg _ q34 q88 :) :); (Transfer.discharge _ _ (IPred S) _ _ q12 q89 :) :); (Transfer.discharge _ _ (IPred S) _ _ q6 q90 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q91 :)
        exact Transfer.doneClose _ _ q93); rename_i qc0; clear S qc0 mask_rank_add f g h hfg; intro S f g hfg capture)
    rw [Matrix.diagonal_add]
    congr 1; funext i
    by_cases hi : f i
    · have : ¬ g i := hfg i hi
      simp [hi,this]
    · split_ifs <;> simp_all
  rw [he, rawRank_mask, rawRank_mask, rawRank_mask]
  have : HFinite S := inferInstance
  (suffices q0 : ∀ {S : Type} (f g : S → Prop), (∀ (i : S), f i → g i → False) → Finite S → Nat.cast (Nat.card { i : S // (fun (i : S) => f i ∨ g i) i }) = HAdd.hAdd (α := ℝ) (Nat.cast (Nat.card { i : S // f i })) (Nat.cast
     (Nat.card { i : S // g i })) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q40 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S
      let q41 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) q40 f
      let q42 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred S) q41 g
      have q68 := fun (q43 : ShelfModel.Stage) => have q66 := (fun (q44 : ShelfModel.Sample → Type) (q45 : Rep q43 S q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q44
        (@Transfer.Prog.models_empty q43) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q46 (@Transfer.tr_std q43 Type Prop) :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q65 := (fun (q49 : Reidx q43) (q50 : (i : ShelfModel.Sample) → q44 (q49.run i) → Prop) (q51 : Rep q49.stage f q50) =>
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q44 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q45 q49) :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q52 (@Transfer.tr_std q49.stage Type Prop) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q64 := (fun (q55 : Reidx q49.stage)
        (q56 : (i : ShelfModel.Sample) → q44 (q49.run (q55.run i)) → Prop) (q57 : Rep q55.stage g q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q44 (q49.run (q55.run i)))
        (@Transfer.Prog.models_empty q55.stage) (Rep.reidx (Rep.reidx q45 q49) q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ f _ (fun i => q50 (q55.run i)) q58 (Rep.reidx q51 q55) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ g _ q56 q59 q57 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q58
        (@Transfer.tr_std q55.stage Type Prop) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :); have q63 := (@Transfer.Prog.fits q55.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop))
        (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∨ ρ.2 i) q42 (IPred S) (fun i => ⟨⟨⟨PUnit.unit, q44 (q49.run (q55.run i))⟩, q50 (q55.run i)⟩, q56 i⟩) q60 q62 :); (Transfer.doneBase q55.stage _ q63 :) :); (Transfer.discharge _ _
        (IPred S) _ _ q54 q64 :) :); (Transfer.discharge _ _ (IPred S) _ _ q48 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type 1) Type) q66 :)
      have q69 := Transfer.doneClose _ _ q68
      let q70 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∨ ρ.2 i) q42 (IPred S) q69
      let q71 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) q40 q70
      have q87 := fun (q72 : ShelfModel.Stage) => have q85 := (fun (q73 : ShelfModel.Sample → Type) (q74 : Rep q72 S q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q73
        (@Transfer.Prog.models_empty q72) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q75 (@Transfer.tr_std q72 Type Prop) :);
        have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :); have q84 := (fun (q78 : Reidx q72) (q79 : (i : ShelfModel.Sample) → q73 (q78.run i) → Prop) (q80 : Rep q78.stage q70 q79) =>
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q73 (q78.run i)) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx q74 q78) :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Prop) (IPred S) _ q70 _ q79 q81 q80 :); have q83 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) _ (fixed ℕ) _ q82 (@Transfer.tr_std q78.stage Type ℕ) :); (Transfer.doneBase q78.stage _ q83 :) :);
        (Transfer.discharge _ _ (IPred S) _ _ q77 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72 (Type 1) Type) q85 :)
      have q88 := Transfer.doneClose _ _ q87
      let q89 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) q71 (fixed ℕ) q88
      have q112 := fun (q97 : ShelfModel.Stage) => have q110 := (fun (q98 : ShelfModel.Sample → Type) (q99 : Rep q97 S q98) => have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q98
        (@Transfer.Prog.models_empty q97) q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q100 (@Transfer.tr_std q97 Type Prop) :);
        have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q101 :); have q109 := (fun (q103 : Reidx q97) (q104 : (i : ShelfModel.Sample) → q98 (q103.run i) → Prop) (q105 : Rep q103.stage f q104) =>
        have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q98 (q103.run i)) (@Transfer.Prog.models_empty q103.stage) (Rep.reidx q99 q103) :); have q107 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Prop) (IPred S) _ f _ q104 q106 q105 :); have q108 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) _ (fixed ℕ) _ q107 (@Transfer.tr_std q103.stage Type ℕ) :);
        (Transfer.doneBase q103.stage _ q108 :) :); (Transfer.discharge _ _ (IPred S) _ _ q102 q109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 (Type 1) Type) q110 :)
      have q113 := Transfer.doneClose _ _ q112
      let q114 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) q41 (fixed ℕ) q113
      let q115 : (Hy ℝ) := hnatCast q114
      let q116 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) q40 g
      have q132 := fun (q117 : ShelfModel.Stage) => have q130 := (fun (q118 : ShelfModel.Sample → Type) (q119 : Rep q117 S q118) => have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q118
        (@Transfer.Prog.models_empty q117) q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q120 (@Transfer.tr_std q117 Type Prop) :);
        have q122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q121 :); have q129 := (fun (q123 : Reidx q117) (q124 : (i : ShelfModel.Sample) → q118 (q123.run i) → Prop) (q125 : Rep q123.stage g q124) =>
        have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q118 (q123.run i)) (@Transfer.Prog.models_empty q123.stage) (Rep.reidx q119 q123) :); have q127 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Prop) (IPred S) _ g _ q124 q126 q125 :); have q128 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) _ (fixed ℕ) _ q127 (@Transfer.tr_std q123.stage Type ℕ) :);
        (Transfer.doneBase q123.stage _ q128 :) :); (Transfer.discharge _ _ (IPred S) _ _ q122 q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q117 (Type 1) Type) q130 :)
      have q133 := Transfer.doneClose _ _ q132
      let q134 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) q116 (fixed ℕ) q133
      let q135 : (Hy ℝ) := hnatCast q134
      have q152 := fun (q1 : ShelfModel.Stage) => have q150 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :);
        have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q149 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : Rep q7.stage f q8) => have q10 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q7.stage Type Prop) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q148 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2
        (q7.run (q13.run i)) → Prop) (q15 : Rep q13.stage g q14) => have q33 := (fun (q16 : Obj.El S) (q17 : Reidx q13.stage) (q18 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q17.run i)))) (q19 : Rep q17.stage q16 q18) =>
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q17) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q20 (@Transfer.tr_std q17.stage Type Prop) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
        (Arr S (fixed Prop)) _ f _ (fun i => q8 (q13.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q9 q13) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q16 _ q18 q22 q19 :);
        have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) f q16) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval f q16) _ (fun i => q8 (q13.run (q17.run i)) (q18 i))
        (@Transfer.Prog.models_empty q17.stage) q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Prop)) _ g _ (fun i => q14
        (q17.run i)) q21 (Rep.reidx q15 q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q16 _ q18 q27 q19 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) g q16) _ q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval g q16) _ (fun i => q14 (q17.run i) (q18 i)) (@Transfer.Prog.models_empty q17.stage) q29 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2) _ _ q30 :); have q32 := (Transfer.tr_arrow (q16 ∈ g) _ _ _ q31 (@Transfer.tr_const q17.stage False) :); (Transfer.tr_arrow (q16 ∈ f) _ _ _ q26 q32 :) :); have q34 := (Transfer.tr_all _ _ (fun i => i ∈ f → i ∈ g → False)
        (fun i i_1 => q8 (q13.run i) i_1 → q14 i i_1 → False) (Rep.reidx (Rep.reidx q3 q7) q13) q33 :); have q147 := (fun (q35 : Reidx q13.stage) (q36 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q7.run (q13.run (q35.run i)))), q8 (q13.run
        (q35.run i)) i_1 → q14 (q35.run i) i_1 → False) => have q37 := (Transfer.tr_fact (IsHFinite S) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ S _ (Rep.reidx (Rep.reidx q3 q7) q13) q35))) :); have q146 := (fun (q38 : Reidx q35.stage) (q39 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q13.run (q35.run (q38.run i)))))) => have q90 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q35) q38 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run (q35.run (q38.run i)))))
        (@Transfer.Prog.models_empty q38.stage) q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ f _ (fun i => q8 (q13.run (q35.run (q38.run i)))) q91 (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q35) q38) :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ g _ (fun i => q14 (q35.run (q38.run i))) q92 (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q14 q15 q35) q38) :); have q94 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Prop) (IPred S) _ q70 _ (fun i i_1 => q8 (q13.run (q35.run (q38.run i))) i_1 ∨ q14 (q35.run (q38.run i)) i_1) q91 (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q93) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q89 _ (fun i => Nat.card { i_1 // q8 (q13.run (q35.run (q38.run i))) i_1 ∨ q14 (q35.run (q38.run i)) i_1 }) (@Transfer.Prog.models_empty q38.stage) (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q94) :);
        have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q89) _ q95 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q114) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q114 _ _ (@Transfer.Prog.models_empty q38.stage) (@Transfer.Prog.rep_read _ _ _ _ q41 _ q113 _ q92)) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q115 _ (fun i => Nat.cast
        (Nat.card { i_1 // q8 (q13.run (q35.run (q38.run i))) i_1 })) (@Transfer.Prog.models_empty q38.stage) q136 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ q133 _ (@Transfer.Prog.models_push _ _ _ _ q40 g _ _ q91
        (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q14 q15 q35) q38)) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q134 _ (fun i => Nat.card { i_1 // q14 (q35.run (q38.run i)) i_1 })
        (@Transfer.Prog.models_empty q38.stage) q138 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q134) _ q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q135 _
        (fun i => Nat.cast (Nat.card { i_1 // q14 (q35.run (q38.run i)) i_1 })) q137 q140 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q115 q135) _ q141 :); have q144 := (fun
        (q143 : ShelfModel.Sample) => q0 _ _ (q36 (q38.run q143)) (q39 q143) :); have q145 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hnatCast q89) _ _ _ q96 q142) q144 :); (Transfer.doneBase q38.stage _ q145 :) :);
        (Transfer.dischargeProof _ _ _ this _ q37 q146 :) :); (Transfer.dischargeProof _ _ _ hfg _ q34 q147 :) :); (Transfer.discharge _ _ (IPred S) _ _ q12 q148 :) :); (Transfer.discharge _ _ (IPred S) _ _ q6 q149 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q150 :)
      exact Transfer.doneClose _ _ q152); rename_i qc0; clear S qc0 mask_rank_add f g h hfg he this; intro S f g hfg this)
  classical
  let := Fintype.ofFinite S
  simp only [Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.card_subtype_or_disjoint f g
    (fun _ h k i hi => hfg i (h i hi) (k i hi))

end OAI.NumberTheory.ShaFiniteness.Op
