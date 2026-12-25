-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.NSA.RSum

/-!
Small telescoping sums in a residue. For the OAI.NumberTheory.RankCircuits project.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.NSA

open Growth HMeasure

variable {G : Scale} {f : ℕˢ → G.R}

lemma Legal.sum_step (hf : Legal f) (n : ℕˢ) [G.Small (HFin n)] :
    Scale.sum (fun i : HFin n => f (hval i + 1) - f (hval i)) = f n - f 0 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q26 : (Hy ℝ) := hnatCast (hcard (HFin n))
   let q27 := fixed ℝ
   have q28 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (HFin n))
   let q39 := q26 + 1
   have q48 := @Nat.cast_one ℝ Real.instRing.toAddGroupWithOne.toAddMonoidWithOne
   have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q38 := (fun (q4 : Obj.El (HFinset (fixed ℕ))) (q5 : Reidx q1) (q6 : ShelfModel.Sample → Finset ℕ)
     (q7 : Rep q5.stage q4 q6) => have q19 := (fun (q8 : Obj.El (fixed ℕ)) (q9 : Reidx q5.stage) (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q9.stage q8 q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
     (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type ℕ) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (fixed ℕ)) _ q4 _ (fun i => q6
     (q9.run i)) q12 (Rep.reidx q7 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℕ) _ q8 _ q10 q13 q11 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q14 :);
     have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ q10 (@Transfer.Prog.models_empty q9.stage) q11 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q5.run (q9.run i))) q16
     (Rep.reidx (Rep.reidx q3 q5) q9) :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); (Transfer.tr_iff _ _ _ _ q15 q18 :) :); have q20 := (@Transfer.tr_all q5.stage (fixed ℕ) (fun i => ℕ) (fun i =>
     i ∈ q4 ↔ i ≤ n) (fun i i_1 => i_1 ∈ q6 i ↔ i_1 ≤ q2 (q5.run i)) (@Transfer.tr_std q5.stage Type ℕ) q19 :); have q21 := (@hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card q4) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
     Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage Type ℕ) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset
     (fixed ℕ)) _ q4 _ q6 q22 q7 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 (fixed ℕ) q4) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card q4) _ (fun i => Finset.card
     (q6 i)) (@Transfer.Prog.models_empty q5.stage) q24 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
     have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 (q5.run i)))
     (@Transfer.Prog.models_empty q5.stage) q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (HFin n)) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (HFin n)) _ (fun i => Nat.card
     (Fin (q2 (q5.run i)))) (@Transfer.Prog.models_empty q5.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ q26 _ (fun i => Nat.cast (Nat.card (Fin (q2 (q5.run i))))) (@Transfer.Prog.models_empty q5.stage)
     (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q33) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ 1 _ (fun i => 1) q34 (@Transfer.tr_std q5.stage ℝ 1) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
     (@instAddHy._proof_1 ℝ Real.instAdd q26 1) _ q35 :); have q37 := (Transfer.tr_eq _ _ (hnatCast (HFinset.card q4)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q25) q36 :); (Transfer.tr_and _ _ _ _ q20 q37 :) :);
     have q40 := (Transfer.tr_ex (HFinset (fixed ℕ)) _ (fun s => (∀ (i : Obj.El (fixed ℕ)), i ∈ s ↔ i ≤ n) ∧ hnatCast (HFinset.card s) = q39) (fun (i : ShelfModel.Sample) => fun (s : Finset ℕ) => @And (∀ (i_1 : ℕ), i_1 ∈ s ↔ i_1 ≤ q2 i)
     (@Eq ℝ (Nat.cast (Finset.card s)) (Nat.cast (Nat.card (Fin (q2 i))) + 1))) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
     (@Transfer.tr_std q1 Type ℕ))) q38 :); have q56 := (fun (q41 : ShelfModel.Sample) => have q46 := (fun (q42 : ℕ) => have q43 := (@Order.lt_add_one_iff _ q42 (q2 q41) _ _ _ _ Nat.instNoMaxOrder :); have q44 := (Eq.trans (propext
     (@Finset.mem_range (q2 q41 + 1) q42)) (propext q43) :); have q45 := (congrFun' (@congrArg _ (Prop → Prop) _ _ Iff q44) (q42 ≤ q2 q41) :); (Eq.trans q45 (iff_self (q42 ≤ q2 q41)) :) :); have q47 := (of_eq_true (Eq.trans
     (forall_congr q46) (implies_true ℕ)) :); have q49 := (@congrArg _ ℝ _ _ (HAdd.hAdd (Nat.cast (q2 q41))) q48 :); have q50 := (Eq.trans (@Eq.trans ℝ _ _ _ (@congrArg ℕ ℝ _ _ _ (@Finset.card_range _)) (@Nat.cast_add ℝ _ _ _)) q49 :);
     have q51 := (@Nat.card_eq_fintype_card (Fin (q2 q41)) (Fin.fintype (q2 q41)) :); have q52 := (@congrArg _ ℝ _ _ Nat.cast (Eq.trans q51 (Fintype.card_fin (q2 q41))) :); have q53 := (congrFun' (@congrArg _
     (ℝ → ℝ) _ _ HAdd.hAdd q52) 1 :); have q54 := (Eq.trans (congr (@congrArg _ (ℝ → Prop) _ _ Eq q50) q53) (@eq_self ℝ (Nat.cast (q2 q41) + 1)) :); (@Exists.intro (Finset ℕ) (fun (s : Finset ℕ) => @And (∀ (i : ℕ), i ∈ s ↔ i ≤ q2 q41)
     (@Eq ℝ (Nat.cast (Finset.card s)) (Nat.cast (Nat.card (Fin (q2 q41))) + 1))) (Finset.range (q2 q41 + 1)) (And.intro q47 (of_eq_true q54)) :) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q40 q56) :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q58 :)
   have q68 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q69 : Tropic.Kit := { K := Obj.El q27, field := instFieldHy, order := instLinearOrderHy, strict := q68 }
   let q70 := Tropic.Step.one q69
   have q72 := fun (q67 : Tropic.Good q69 false false q70) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q67)
   let q74 := Tropic.Step.two q69
   have q75 := Tropic.spot_intro q69 ({ base := 7, env := Tropic.fork q69 0 (fun h => q70) (Tropic.fork q69 1 (fun h => q39) fun h => q26) }) 2 q26 7 rfl rfl
   have q76 := Tropic.spot_intro q69 ({ base := 7, env := Tropic.fork q69 0 (fun h => q70) (Tropic.fork q69 1 (fun h => q39) fun h => q26) }) 0 q70 7 rfl rfl
   have q77 := Tropic.spot_intro q69 ({ base := 7, env := Tropic.fork q69 0 (fun h => q70) (Tropic.fork q69 1 (fun h => q39) fun h => q26) }) 1 q39 7 rfl rfl
   have q78 := Tropic.Lin.radd _ _ _ _ q75 _ _ q76 _ _ q77 (@Eq.refl (Obj.El q27) q39)
   have q79 := Tropic.Lin.ofZero _ _ false q39 _ (Tropic.Lin.rzNeg _ _ _ q78)
   have q89 := Tropic.checked q69 ({ base := 7, env := Tropic.fork q69 0 (fun h => q70) (Tropic.fork q69 1 (fun h => q39) fun h => q26) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q91 := fun (q66 : ¬Scale.Mod G q39) => have q82 := (fun (q80 : Tropic.Cmp q69 q74 q39 q70) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q69 _ _ _ q70 _ q76 q39 _ q77 q66 q72 _ (@Tropic.Mag.weak q69 _ _ q74 q39 _ q77 q70 _ q76 q80
     (@Tropic.Step.cmp_z q69 _ q39 q70 q66) (@Tropic.Mag.twoMark q69 _)) (@Tropic.checked q69 _ _ 7 rfl rfl)) :); have q85 := (fun (q73 : ¬Tropic.Cmp q69 q74 q39 q26) => have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q76 q82) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q75 q73) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q69 _ 1 q39 7 rfl rfl) _
     (Tropic.Lin.plus _ _ _ _ _ q79 _ q83) 0 (@Tropic.checked q69 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q69 (Scale.v G) q39 q70 q66) :) :); have q86 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q85) (Tropic.Step.cmp_z q69
     (Scale.v G) q39 q70 q66) :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _ q75 _ _ q76 (@Scale.small_mod _ _ qi1) q86 (Tropic.Mag.rootMark q69 (Scale.v G)) :); have q88 := (Tropic.Mag.plus _ _ _ _ q87 _
     (@Tropic.Mag.weak q69 _ _ q74 q39 _ q77 q26 _ q75 (Classical.byContradiction q85) (Tropic.Step.cmp_z q69 (Scale.v G) q39 q70 q66) (@Tropic.Mag.twoMark q69 _)) :);
     have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ q76 _ _ q77 q66 q72 _ q88 q89 :); (Tropic.Mag.finish _ _ q90 :)
   let q96 := Arr (fixed ℕ) q27
   let q99 := Scale.sum fun (i : Obj.El (HFin n)) => f (hval i + OfNat.ofNat (nat_lit 1)) - f (hval i)
   have q118 := fun (q105 : ShelfModel.Stage) => have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q105) (@Transfer.tr_std q105 ℕ 0) :); have q116 := (fun
     (q106 : ShelfModel.Sample → ℕ) (q107 : Rep q105 n q106) => have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q106 q108 q107 :); have q110 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q109 :);
     have q114 := (fun (q111 : ShelfModel.Sample) => have q113 := (fun (q112 : ¬0 ≤ q106 q111) => (by linarith : False) :); (Decidable.byContradiction q113 :) :); (Transfer.doneBase q105 _ (Transfer.finish _ _ q110 q114) :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q105 Type ℕ) q116 :)
   let q120 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q68 }
   let q121 := Tropic.Step.one q120
   let q125 := Tropic.Step.two q120
   let q126 := Scale.R.val q99
   let q127 := Tropic.Op.sub q120 q126 (Scale.R.val (f n) - Scale.R.val (f 0))
   have q128 := Tropic.Op.subRow q120 q126 (Scale.R.val (f n) - Scale.R.val (f 0))
   have q129 := instHFiniteHFin n
   have q162 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
   let q299 := count (HFinset.univ (HFin n))
   have q329 := @instSubHy._proof_1 ℝ Real.instSub
   have q409 := fun (q61 : Obj.El (HFinset (fixed ℕ))) (q62 : (∀ (i : Obj.El (fixed ℕ)), i ∈ q61 ↔ i ≤ n) ∧ hnatCast (HFinset.card q61) = q39) => have q101 := (@congrArg _ (Obj.El (fixed ℕ) → Prop) _ _ Membership.mem (@supp_count
     (fixed ℕ) q61) :); have q407 := (fun (q63 : ∀ (i : Obj.El (fixed ℕ)), i ∈ q61 ↔ i ≤ n) (q64 : hnatCast (HFinset.card q61) = q39) => have q65 := (@congrArg _ Prop _ _ (fun _a => Scale.Mod G _a) q64 :); have q92 := (Scale.Light.mk
     (Eq.mpr (id q65) (Classical.byContradiction q91)) :); have q93 := (@Scale.Small.testable _ _ (@Scale.light_small _ _ _ q92) :); have q94 := (@Scale.instSlimSupportCountOfTestableISubPred _ _ q93 :);
     have q405 : (∀ (q95 : Obj.El q96), (∀ x ∈ supp (count q61), AlmostEq (Scale.v G) (ieval q95 x) (Scale.R.val (f x))) → q99 = f n - f 0) := (fun (q95 : Obj.El q96) (q97 : ∀ x ∈ supp (count q61), AlmostEq (Scale.v G) (ieval q95 x)
     (Scale.R.val (f x))) => have q104 := (fun (q100 : Obj.El (fixed ℕ)) => have q102 := (Eq.trans (congrFun' q101 q100) (propext (q63 q100)) :); have q103 := (@Eq.refl Prop (AlmostEq (Scale.v G) (ieval q95 q100) (Scale.R.val (f q100))) :);
     (implies_congr q102 q103 :) :); have q119 := (Eq.mp (forall_congr q104) q97 _ (Transfer.doneClose _ _ q118) :); let q122 := (ieval q95 0 :); have q123 := (@Iff.mp _ (¬Tropic.Cmp q120 (Scale.v G) q121 (q122 - Scale.R.val (f 0)))
     (@Iff.refl _) q119 :); let q130 := (hsum fun (i : Obj.El (HFin n)) => ieval q95 (hval i + OfNat.ofNat (nat_lit 1)) - ieval q95 (hval i) :); let q131 := (q130 - q126 :); have q132 := (Tropic.spot_intro q120
     ({ base := 27, env := Tropic.fork q120 6 (Tropic.fork q120 2 (Tropic.fork q120 0 (fun h => q122 - Scale.R.val (f 0)) (Tropic.fork q120 1 (fun h => q121) fun h => q127)) (Tropic.fork q120 4 (Tropic.fork q120 3 (fun h => Scale.R.val
          (f n) - Scale.R.val (f 0)) fun h => Scale.R.val (f 0)) (Tropic.fork q120 5 (fun h => Scale.R.val (f n)) fun h => q126))) (Tropic.fork q120 9 (Tropic.fork q120 7 (fun h => q131) (Tropic.fork q120 8 (fun h => q130) fun h =>
     ieval q95 n - q122)) (Tropic.fork q120 11 (Tropic.fork q120 10 (fun h => q122) fun h => ieval q95 n) (Tropic.fork q120 12 (fun h => Tropic.Op.sub q120 q130 (ieval q95 n - q122)) fun h => ieval q95 n - Scale.R.val
     (f n)))) }) 2 q127 27 rfl rfl :); have q133 := (Tropic.spot_intro q120 ({ base := 27, env := Tropic.fork q120 6 (Tropic.fork q120 2 (Tropic.fork q120 0 (fun h => q122 - Scale.R.val (f 0)) (Tropic.fork q120 1 (fun h => q121) fun h =>
                                                                                 q127)) (Tropic.fork q120 4 (Tropic.fork q120 3 (fun h => Scale.R.val (f n) - Scale.R.val (f 0)) fun h => Scale.R.val (f 0)) (Tropic.fork q120 5 (fun h =>
                                                                                 Scale.R.val (f n)) fun h => q126))) (Tropic.fork q120 9 (Tropic.fork q120 7 (fun h => q131) (Tropic.fork q120 8 (fun h => q130) fun h => ieval q95 n - q122))
     (Tropic.fork q120 11 (Tropic.fork q120 10 (fun h => q122) fun h => ieval q95 n) (Tropic.fork q120 12 (fun h => Tropic.Op.sub q120 q130 (ieval q95 n - q122)) fun h => ieval q95 n - Scale.R.val (f n)))) }) 3 (Scale.R.val
     (f n) - Scale.R.val (f 0)) 27 rfl rfl :); have q134 := (Tropic.spot_intro q120 ({ base := 27, env := Tropic.fork q120 6 (Tropic.fork q120 2 (Tropic.fork q120 0 (fun h => q122 - Scale.R.val (f 0)) (Tropic.fork q120 1 (fun h => q121)
                                                                                         fun h => q127)) (Tropic.fork q120 4 (Tropic.fork q120 3 (fun h => Scale.R.val (f n) - Scale.R.val (f 0)) fun h => Scale.R.val (f 0))
                                                                                         (Tropic.fork q120 5 (fun h => Scale.R.val (f n)) fun h => q126))) (Tropic.fork q120 9 (Tropic.fork q120 7 (fun h => q131) (Tropic.fork q120 8 (fun h =>
     q130) fun h => ieval q95 n - q122)) (Tropic.fork q120 11 (Tropic.fork q120 10 (fun h => q122) fun h => ieval q95 n) (Tropic.fork q120 12 (fun h => Tropic.Op.sub q120 q130 (ieval q95 n - q122)) fun h => ieval q95 n - Scale.R.val
     (f n)))) }) 6 q126 27 rfl rfl :); have q135 := (Tropic.Lin.radd _ _ _ _ q132 _ _ q133 _ _ q134 q128 :); have q136 := (Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q120 _ q131 _
     (@Tropic.spot_intro q120 _ 7 q131 27 rfl rfl) q126 _ q134 q130 _ (@Tropic.spot_intro q120 _ 8 q130 27 rfl rfl) (@Tropic.Op.subRow q120 q130 q126)) :); have q137 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q135) _ q136 :);
     have q138 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q120 _ _ _ (@Tropic.spot_intro q120 _ 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q120 _ 4 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q120 _ 5 _ 27 rfl rfl)
     (@Tropic.Op.subRow q120 _ _)) _ q137 :); have q139 := (Tropic.spot_intro q120 ({ base := 27, env := Tropic.fork q120 6 (Tropic.fork q120 2 (Tropic.fork q120 0 (fun h => q122 - Scale.R.val (f 0)) (Tropic.fork q120 1 (fun h => q121)
                                                                                        fun h => q127)) (Tropic.fork q120 4 (Tropic.fork q120 3 (fun h => Scale.R.val (f n) - Scale.R.val (f 0)) fun h => Scale.R.val (f 0)) (Tropic.fork q120 5
                                                                                        (fun h => Scale.R.val (f n)) fun h => q126))) (Tropic.fork q120 9 (Tropic.fork q120 7 (fun h => q131) (Tropic.fork q120 8 (fun h => q130) fun h =>
     ieval q95 n - q122)) (Tropic.fork q120 11 (Tropic.fork q120 10 (fun h => q122) fun h => ieval q95 n) (Tropic.fork q120 12 (fun h => Tropic.Op.sub q120 q130 (ieval q95 n - q122)) fun h => ieval q95 n - Scale.R.val (f n)))) }) 9
     (ieval q95 n - q122) 27 rfl rfl :); have q140 := (Tropic.spot_intro q120 ({ base := 27, env := Tropic.fork q120 6 (Tropic.fork q120 2 (Tropic.fork q120 0 (fun h => q122 - Scale.R.val (f 0)) (Tropic.fork q120 1 (fun h => q121) fun h =>
                                                                                   q127)) (Tropic.fork q120 4 (Tropic.fork q120 3 (fun h => Scale.R.val (f n) - Scale.R.val (f 0)) fun h => Scale.R.val (f 0)) (Tropic.fork q120 5 (fun h =>
                                                                                   Scale.R.val (f n)) fun h => q126))) (Tropic.fork q120 9 (Tropic.fork q120 7 (fun h => q131) (Tropic.fork q120 8 (fun h => q130) fun h => ieval q95 n - q122))
     (Tropic.fork q120 11 (Tropic.fork q120 10 (fun h => q122) fun h => ieval q95 n) (Tropic.fork q120 12 (fun h => Tropic.Op.sub q120 q130 (ieval q95 n - q122)) fun h => ieval q95 n - Scale.R.val (f n)))) }) 10 q122 27 rfl rfl :);
     have q141 := (Tropic.spot_intro q120 ({ base := 27, env := Tropic.fork q120 6 (Tropic.fork q120 2 (Tropic.fork q120 0 (fun h => q122 - Scale.R.val (f 0)) (Tropic.fork q120 1 (fun h => q121) fun h => q127)) (Tropic.fork q120 4
                                               (Tropic.fork q120 3 (fun h => Scale.R.val (f n) - Scale.R.val (f 0)) fun h => Scale.R.val (f 0)) (Tropic.fork q120 5 (fun h => Scale.R.val (f n)) fun h => q126))) (Tropic.fork q120 9
     (Tropic.fork q120 7 (fun h => q131) (Tropic.fork q120 8 (fun h => q130) fun h => ieval q95 n - q122)) (Tropic.fork q120 11 (Tropic.fork q120 10 (fun h => q122) fun h => ieval q95 n) (Tropic.fork q120 12 (fun h =>
     Tropic.Op.sub q120 q130 (ieval q95 n - q122)) fun h => ieval q95 n - Scale.R.val (f n)))) }) 11 (ieval q95 n) 27 rfl rfl :); have q142 := (Tropic.Lin.radd _ _ _ _ q139 _ _ q140 _ _ q141 (Tropic.Op.subRow q120 (ieval q95 n) q122) :);
     have q143 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q120 _ 12 _ 27 rfl rfl) _ _ q139 _ _ (@Tropic.spot_intro q120 _ 8 q130 27 rfl rfl) (Tropic.Op.subRow q120 q130 (ieval q95 n - q122)) :); have q144 := (Tropic.Lin.rzPlus _ _ _
     (Tropic.Lin.rzNeg _ _ _ q142) _ q143 :); have q145 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q120 _ _ _ (@Tropic.spot_intro q120 _ 13 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q120 _ 5 _ 27 rfl rfl) _ _ q141
     (@Tropic.Op.subRow q120 _ _)) _ (@Tropic.Lin.rzNeg q120 _ _ (@Tropic.Lin.radd q120 _ _ _ (@Tropic.spot_intro q120 _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q120 _ 4 _ 27 rfl rfl) q122 _ q140 (@Tropic.Op.subRow q120 q122 _))) :);
     have q146 := (Tropic.Lin.rzPlus _ _ _ q138 _ (Tropic.Lin.rzPlus _ _ _ q144 _ q145) :); have q173 := (fun (q148 : Probe) => have q171 := (fun (q149 : Probe) (q150 : Obj.El (Arr q149.obj q148.obj)) (q151 : Obj.El q149.obj → Obj.El
     (HFin n)) (q152 : Plot q151) => have q155 := (fun (q153 : Obj.El q149.obj) => @instSubHy._proof_1 ℝ Real.instSub (ieval q95 (hval (q151 q153) + 1)) (ieval q95 (hval (q151 q153))) :); have q156 := (@legal_auto _ _ _ (instAllLegalEl
     (fixed (Option Unit))) Transfer.Prog.empty q149 :); have q159 := (fun (q157 : Obj.El q149.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q151 q157)) 1 :); have q161 := (fun (q160 : Obj.El q149.obj) => @hval._proof_1 n (q151 q160) :);
     have q163 := (@legal_auto _ _ _ q162 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q149 :); have q164 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q163 q152 :);
     have q165 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q151 i)) q156 (@Transfer.Prog.plot_read _ _ _ _ _ _ q161 q164) :); have q166 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 1 q149 :);
     have q167 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q159 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q165 q166) :); have q168 := (Plot.app (@legal_ieval_const (fixed ℕ) q27 q95 q149) q167 :); have q169 := (@Plot.app _ _ _ _ _ _ _ _
     (@legal_ieval_const (fixed ℕ) q27 q95 q149) (fun i => hval (q151 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q161 q164) :); have q170 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q156 q168) q169 :);
     (@Transfer.Prog.plot_read _ _ _ _ _ _ q155 q170 :) :); (@plot_fun q148 (fun i => Obj.El (HFin n)) (fun i x => Obj.El q27) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (HFin n)) (fun i x =>
     instLawElInternalSpaceDyn q27) (fun i i_1 => ieval q95 (hval i_1 + 1) - ieval q95 (hval i_1)) q171 :) :);
     have q267 : (∀ (q174 : Obj.El (HFin n)), AlmostEq (Scale.v G) (ieval q95 (hval q174 + 1) - ieval q95 (hval q174)) (Scale.R.val (f (hval q174 + 1) - f (hval q174)))) := (fun (q174 : Obj.El (HFin n)) => let q176 := (hval q174 + 1 :);
     let q177 := (ieval q95 q176 - ieval q95 (hval q174) :); let q178 := (Scale.R.val (f q176 - f (hval q174)) :); have q202 := (fun (q179 : ShelfModel.Stage) => have q200 := (fun (q180 : ShelfModel.Sample → ℕ) (q181 : Rep q179 n q180) =>
     have q182 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q180 (@Transfer.Prog.models_empty q179) q181 :); have q183 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q182 :); have q199 := (fun (q184 : Reidx q179)
     (q185 : (i : ShelfModel.Sample) → Fin (q180 (q184.run i))) (q186 : Rep q184.stage q174 q185) => have q187 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q180 (q184.run i))
     (@Transfer.Prog.models_empty q184.stage) (Rep.reidx q181 q184) :); have q188 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q174 _ q185 q187 q186 :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _
     (@hval._proof_1 n q174) _ q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q174) _ (fun i => (q185 i).val) (@Transfer.Prog.models_empty q184.stage) q189 :); have q191 := (Transfer.Prog.models_push _
     (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q190 (@Transfer.tr_std q184.stage ℕ 1) :); have q192 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval q174) 1) _ q191 :); have q193 := (Transfer.Prog.models_push _
     (fun ρ => ℕ) (fixed ℕ) _ q176 _ (fun i => (q185 i).val + 1) (@Transfer.Prog.models_empty q184.stage) q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q180 (q184.run i)) q193
     (Rep.reidx q181 q184) :); have q195 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q194 :); have q197 := (fun (q196 : ShelfModel.Sample) => @Fin.isLt (q180 (q184.run q196)) (q185 q196) :); (Transfer.doneBase q184.stage _
     (Transfer.finish _ _ q195 q197) :) :); (Transfer.discharge _ _ (HFin n) _ _ q183 q199 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q179 Type ℕ) q200 :) :); have q203 := (Eq.mp (forall_congr q104) q97 _
     (Transfer.doneClose _ _ q202) :); let q204 := (ieval q95 q176 - Scale.R.val (f q176) :); have q205 := (@Iff.mp _ (¬Tropic.Cmp q120 (Scale.v G) q121 q204) (@Iff.refl _) q203 :); let q207 := (q177 - q178 :);
     have q208 := (Tropic.Op.subRow q120 (ieval q95 q176) (ieval q95 (hval q174)) :); have q209 := (Tropic.spot_intro q120
     ({ base := 19, env := Tropic.fork q120 4 (Tropic.fork q120 1 (Tropic.fork q120 0 (fun h => q204) fun h => q121) (Tropic.fork q120 2 (fun h => q207) (Tropic.fork q120 3 (fun h => q177) fun h => ieval q95 (hval q174))))
          (Tropic.fork q120 6 (Tropic.fork q120 5 (fun h => ieval q95 q176) fun h => Scale.R.val (f q176) - Scale.R.val (f (hval q174))) (Tropic.fork q120 7 (fun h => Scale.R.val (f (hval q174))) (Tropic.fork q120 8 (fun h => Scale.R.val
     (f q176)) fun h => ieval q95 (hval q174) - Scale.R.val (f (hval q174))))) }) 3 q177 19 rfl rfl :); have q210 := (Tropic.spot_intro q120
     ({ base := 19, env := Tropic.fork q120 4 (Tropic.fork q120 1 (Tropic.fork q120 0 (fun h => q204) fun h => q121) (Tropic.fork q120 2 (fun h => q207) (Tropic.fork q120 3 (fun h => q177) fun h => ieval q95 (hval q174))))
          (Tropic.fork q120 6 (Tropic.fork q120 5 (fun h => ieval q95 q176) fun h => Scale.R.val (f q176) - Scale.R.val (f (hval q174))) (Tropic.fork q120 7 (fun h => Scale.R.val (f (hval q174))) (Tropic.fork q120 8 (fun h => Scale.R.val
     (f q176)) fun h => ieval q95 (hval q174) - Scale.R.val (f (hval q174))))) }) 4 (ieval q95 (hval q174)) 19 rfl rfl :); have q211 := (Tropic.spot_intro q120
     ({ base := 19, env := Tropic.fork q120 4 (Tropic.fork q120 1 (Tropic.fork q120 0 (fun h => q204) fun h => q121) (Tropic.fork q120 2 (fun h => q207) (Tropic.fork q120 3 (fun h => q177) fun h => ieval q95 (hval q174))))
          (Tropic.fork q120 6 (Tropic.fork q120 5 (fun h => ieval q95 q176) fun h => Scale.R.val (f q176) - Scale.R.val (f (hval q174))) (Tropic.fork q120 7 (fun h => Scale.R.val (f (hval q174))) (Tropic.fork q120 8 (fun h => Scale.R.val
     (f q176)) fun h => ieval q95 (hval q174) - Scale.R.val (f (hval q174))))) }) 5 (ieval q95 q176) 19 rfl rfl :); have q212 := (Tropic.Lin.radd _ _ _ _ q209 _ _ q210 _ _ q211 q208 :); have q213 := (Tropic.Op.subRow q120 (Scale.R.val
     (f q176)) (Scale.R.val (f (hval q174))) :); have q214 := (Tropic.spot_intro q120 ({ base := 19, env := Tropic.fork q120 4 (Tropic.fork q120 1 (Tropic.fork q120 0 (fun h => q204) fun h => q121) (Tropic.fork q120 2 (fun h => q207)
                                                                                           (Tropic.fork q120 3 (fun h => q177) fun h => ieval q95 (hval q174)))) (Tropic.fork q120 6 (Tropic.fork q120 5 (fun h => ieval q95 q176) fun h =>
     Scale.R.val (f q176) - Scale.R.val (f (hval q174))) (Tropic.fork q120 7 (fun h => Scale.R.val (f (hval q174))) (Tropic.fork q120 8 (fun h => Scale.R.val (f q176)) fun h => ieval q95 (hval q174) - Scale.R.val (f (hval q174))))) }) 6
     (Scale.R.val (f q176) - Scale.R.val (f (hval q174))) 19 rfl rfl :); have q215 := (Tropic.spot_intro q120
     ({ base := 19, env := Tropic.fork q120 4 (Tropic.fork q120 1 (Tropic.fork q120 0 (fun h => q204) fun h => q121) (Tropic.fork q120 2 (fun h => q207) (Tropic.fork q120 3 (fun h => q177) fun h => ieval q95 (hval q174))))
          (Tropic.fork q120 6 (Tropic.fork q120 5 (fun h => ieval q95 q176) fun h => Scale.R.val (f q176) - Scale.R.val (f (hval q174))) (Tropic.fork q120 7 (fun h => Scale.R.val (f (hval q174))) (Tropic.fork q120 8 (fun h => Scale.R.val
     (f q176)) fun h => ieval q95 (hval q174) - Scale.R.val (f (hval q174))))) }) 7 (Scale.R.val (f (hval q174))) 19 rfl rfl :); have q216 := (Tropic.spot_intro q120
     ({ base := 19, env := Tropic.fork q120 4 (Tropic.fork q120 1 (Tropic.fork q120 0 (fun h => q204) fun h => q121) (Tropic.fork q120 2 (fun h => q207) (Tropic.fork q120 3 (fun h => q177) fun h => ieval q95 (hval q174))))
          (Tropic.fork q120 6 (Tropic.fork q120 5 (fun h => ieval q95 q176) fun h => Scale.R.val (f q176) - Scale.R.val (f (hval q174))) (Tropic.fork q120 7 (fun h => Scale.R.val (f (hval q174))) (Tropic.fork q120 8 (fun h => Scale.R.val
     (f q176)) fun h => ieval q95 (hval q174) - Scale.R.val (f (hval q174))))) }) 8 (Scale.R.val (f q176)) 19 rfl rfl :); have q217 := (Tropic.Lin.radd _ _ _ _ q214 _ _ q215 _ _ q216 q213 :); have q218 := (Tropic.Lin.rzPlus _ _ _ q212 _
     (Tropic.Lin.rzNeg _ _ _ q217) :); have q219 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q120 _ _ _ (@Tropic.spot_intro q120 _ 9 _ 19 rfl rfl) _ _ q215 _ _ q210 (@Tropic.Op.subRow q120 _ _)) _ (@Tropic.Lin.rzNeg q120 _ _
     (@Tropic.Lin.radd q120 _ q204 _ (@Tropic.spot_intro q120 _ 0 q204 19 rfl rfl) _ _ q216 _ _ q211 (@Tropic.Op.subRow q120 _ _))) :); have q220 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q120 _ q207 _
     (@Tropic.spot_intro q120 _ 2 q207 19 rfl rfl) _ _ q214 q177 _ q209 (@Tropic.Op.subRow q120 q177 _)) _ q219 :); have q221 := (Tropic.Lin.ofZero _ _ false q207 _ (Tropic.Lin.rzPlus _ _ _ q218 _ q220) :); have q244 := (fun
     (q223 : ShelfModel.Stage) => have q242 := (fun (q224 : ShelfModel.Sample → ℕ) (q225 : Rep q223 n q224) => have q226 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q224 (@Transfer.Prog.models_empty q223) q225 :);
     have q227 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q226 :); have q241 := (fun (q228 : Reidx q223) (q229 : (i : ShelfModel.Sample) → Fin (q224 (q228.run i))) (q230 : Rep q228.stage q174 q229) =>
     have q231 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q224 (q228.run i)) (@Transfer.Prog.models_empty q228.stage) (Rep.reidx q225 q228) :); have q232 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
     (HFin n) _ q174 _ q229 q231 q230 :); have q233 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n q174) _ q232 :); have q234 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q174) _ (fun i => (q229 i).val)
     (@Transfer.Prog.models_empty q228.stage) q233 :); have q235 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q224 (q228.run i)) q234 (Rep.reidx q225 q228) :); have q236 := (Transfer.Prog.tr_readProp _ (fun ρ =>
     ρ.1.2 ≤ ρ.2) _ _ q235 :); have q239 := (fun (q237 : ShelfModel.Sample) => LT.lt.le (@Fin.isLt (q224 (q228.run q237)) (q229 q237)) :); (Transfer.doneBase q228.stage _ (Transfer.finish _ _ q236 q239) :) :); (Transfer.discharge _ _
     (HFin n) _ _ q227 q241 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q223 Type ℕ) q242 :) :); have q245 := (Eq.mp (forall_congr q104) q97 _ (Transfer.doneClose _ _ q244) :); have q246 := (@Iff.mp _ (¬Tropic.Cmp q120
     (Scale.v G) q121 (ieval q95 (hval q174) - Scale.R.val (f (hval q174)))) (@Iff.refl _) q245 :); have q250 := (Tropic.spot_intro q120
     ({ base := 19, env := Tropic.fork q120 4 (Tropic.fork q120 1 (Tropic.fork q120 0 (fun h => q204) fun h => q121) (Tropic.fork q120 2 (fun h => q207) (Tropic.fork q120 3 (fun h => q177) fun h => ieval q95 (hval q174))))
          (Tropic.fork q120 6 (Tropic.fork q120 5 (fun h => ieval q95 q176) fun h => Scale.R.val (f q176) - Scale.R.val (f (hval q174))) (Tropic.fork q120 7 (fun h => Scale.R.val (f (hval q174))) (Tropic.fork q120 8 (fun h => Scale.R.val
     (f q176)) fun h => ieval q95 (hval q174) - Scale.R.val (f (hval q174))))) }) 9 (ieval q95 (hval q174) - Scale.R.val (f (hval q174))) 19 rfl rfl :); have q251 := (Tropic.spot_intro q120
     ({ base := 19, env := Tropic.fork q120 4 (Tropic.fork q120 1 (Tropic.fork q120 0 (fun h => q204) fun h => q121) (Tropic.fork q120 2 (fun h => q207) (Tropic.fork q120 3 (fun h => q177) fun h => ieval q95 (hval q174))))
          (Tropic.fork q120 6 (Tropic.fork q120 5 (fun h => ieval q95 q176) fun h => Scale.R.val (f q176) - Scale.R.val (f (hval q174))) (Tropic.fork q120 7 (fun h => Scale.R.val (f (hval q174))) (Tropic.fork q120 8 (fun h => Scale.R.val
     (f q176)) fun h => ieval q95 (hval q174) - Scale.R.val (f (hval q174))))) }) 1 q121 19 rfl rfl :); have q253 := (Tropic.checked q120
     ({ base := 19, env := Tropic.fork q120 4 (Tropic.fork q120 1 (Tropic.fork q120 0 (fun h => q204) fun h => q121) (Tropic.fork q120 2 (fun h => q207) (Tropic.fork q120 3 (fun h => q177) fun h => ieval q95 (hval q174))))
          (Tropic.fork q120 6 (Tropic.fork q120 5 (fun h => ieval q95 q176) fun h => Scale.R.val (f q176) - Scale.R.val (f (hval q174))) (Tropic.fork q120 7 (fun h => Scale.R.val (f (hval q174))) (Tropic.fork q120 8 (fun h => Scale.R.val
     (f q176)) fun h => ieval q95 (hval q174) - Scale.R.val (f (hval q174))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl :);
     have q257 := (Tropic.spot_intro q120 ({ base := 19, env := Tropic.fork q120 4 (Tropic.fork q120 1 (Tropic.fork q120 0 (fun h => q204) fun h => q121) (Tropic.fork q120 2 (fun h => q207) (Tropic.fork q120 3 (fun h => q177) fun h =>
                                               ieval q95 (hval q174)))) (Tropic.fork q120 6 (Tropic.fork q120 5 (fun h => ieval q95 q176) fun h => Scale.R.val (f q176) - Scale.R.val (f (hval q174))) (Tropic.fork q120 7 (fun h => Scale.R.val
     (f (hval q174))) (Tropic.fork q120 8 (fun h => Scale.R.val (f q176)) fun h => ieval q95 (hval q174) - Scale.R.val (f (hval q174))))) }) 0 q204 19 rfl rfl :); have q264 := (Tropic.checked q120
     ({ base := 19, env := Tropic.fork q120 4 (Tropic.fork q120 1 (Tropic.fork q120 0 (fun h => q204) fun h => q121) (Tropic.fork q120 2 (fun h => q207) (Tropic.fork q120 3 (fun h => q177) fun h => ieval q95 (hval q174))))
          (Tropic.fork q120 6 (Tropic.fork q120 5 (fun h => ieval q95 q176) fun h => Scale.R.val (f q176) - Scale.R.val (f (hval q174))) (Tropic.fork q120 7 (fun h => Scale.R.val (f (hval q174))) (Tropic.fork q120 8 (fun h => Scale.R.val
     (f q176)) fun h => ieval q95 (hval q174) - Scale.R.val (f (hval q174))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl :);
     have q266 := (fun (q175 : ¬AlmostEq (Scale.v G) q177 q178) => have q248 := (fun (q247 : ¬Tropic.Cmp q120 (Scale.v G) q121 q207) => q175 (@Iff.mpr _ _ (@Iff.refl _) q247) :); have q249 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q248) (Tropic.Step.cmp_z _ _ _ _ q205) :); have q255 := (fun (q222 : Tropic.Cmp q120 q125 q207 (ieval q95 (hval q174) - Scale.R.val (f (hval q174)))) => have q252 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q120 _ _ _ q121 _ q251 q207 _ (@Tropic.spot_intro q120 _ 2 q207 19 rfl rfl) (Classical.byContradiction q248) (Tropic.Step.cmp_z _ _ _ _ q205) (@Tropic.Mag.rootMark q120 _)) _ (@Tropic.Mag.weak q120 _ _ q125 q207 _
     (@Tropic.spot_intro q120 _ 2 q207 19 rfl rfl) _ _ q250 q222 q249 (@Tropic.Mag.twoMark q120 _)) :); have q254 := (Tropic.Mag.forceOut _ _ _ _ _ _ q250 _ _ q251 q246 (Tropic.Step.cmp_link _ _ _ _ q222 q249) _ q252 q253 :);
     (Tropic.Mag.finish _ _ q254 :) :); have q256 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q250 q255 :); have q261 := (fun (q206 : ¬Tropic.Cmp q120 q125 q207 q204) => have q258 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q257 q206 :);
     have q259 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q256 (Tropic.Pack.spot (Nat.pow 19 0)) q258 :); (Tropic.Lin.finish q120
     ({ base := 19, env := Tropic.fork q120 4 (Tropic.fork q120 1 (Tropic.fork q120 0 (fun h => q204) fun h => q121) (Tropic.fork q120 2 (fun h => q207) (Tropic.fork q120 3 (fun h => q177) fun h => ieval q95 (hval q174))))
          (Tropic.fork q120 6 (Tropic.fork q120 5 (fun h => ieval q95 q176) fun h => Scale.R.val (f q176) - Scale.R.val (f (hval q174))) (Tropic.fork q120 7 (fun h => Scale.R.val (f (hval q174))) (Tropic.fork q120 8 (fun h => Scale.R.val
     (f q176)) fun h => ieval q95 (hval q174) - Scale.R.val (f (hval q174))))) }) false q207 false (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q120 _ 2 q207 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q221 _ q259) 0 (@Tropic.checked q120 _ _ 19 rfl rfl) q249 :) :); have q262 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q261) q249 :);
     have q263 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q120 _ _ _ q121 _ q251 q207 _ (@Tropic.spot_intro q120 _ 2 q207 19 rfl rfl) (Classical.byContradiction q248) (Tropic.Step.cmp_z _ _ _ _ q205) (@Tropic.Mag.rootMark q120 _)) _
     (@Tropic.Mag.weak q120 _ _ q125 q207 _ (@Tropic.spot_intro q120 _ 2 q207 19 rfl rfl) q204 _ q257 (Classical.byContradiction q261) q249 (@Tropic.Mag.twoMark q120 _)) :);
     have q265 := (Tropic.Mag.forceOut _ _ _ _ _ _ q257 _ _ q251 q205 q262 _ q263 q264 :); (Tropic.Mag.finish _ _ q265 :) :); (Classical.byContradiction q266 :) :); have q268 := (@Iff.mp _ (¬Tropic.Cmp q120 (Scale.v G) q121 q131)
     (@Iff.refl _) (@Scale.sum_approx _ _ qi1 _ q129 _ q173 q267) :); have q282 := (Tropic.spot_intro q120
     ({ base := 27, env := Tropic.fork q120 6 (Tropic.fork q120 2 (Tropic.fork q120 0 (fun h => q122 - Scale.R.val (f 0)) (Tropic.fork q120 1 (fun h => q121) fun h => q127)) (Tropic.fork q120 4 (Tropic.fork q120 3 (fun h => Scale.R.val
          (f n) - Scale.R.val (f 0)) fun h => Scale.R.val (f 0)) (Tropic.fork q120 5 (fun h => Scale.R.val (f n)) fun h => q126))) (Tropic.fork q120 9 (Tropic.fork q120 7 (fun h => q131) (Tropic.fork q120 8 (fun h => q130) fun h =>
     ieval q95 n - q122)) (Tropic.fork q120 11 (Tropic.fork q120 10 (fun h => q122) fun h => ieval q95 n) (Tropic.fork q120 12 (fun h => Tropic.Op.sub q120 q130 (ieval q95 n - q122)) fun h => ieval q95 n - Scale.R.val
     (f n)))) }) 7 q131 27 rfl rfl :); let q300 := (opackOn (HFinset.pred (supp q299)) fun i => ieval q95 (hval i + 1) - ieval q95 (hval i) :); have q334 := (@instSubHy._proof_1 ℝ Real.instSub (ieval q95 n) q122 :); have q382 := (fun
     (q285 : ShelfModel.Stage) => have q380 := (fun (q286 : ShelfModel.Sample → ℕ) (q287 : Rep q285 n q286) => have q288 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q286 (@Transfer.Prog.models_empty q285) q287 :);
     have q289 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q288 :); have q290 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q286 i))
     (@Transfer.Prog.models_empty q285) q289 :); have q291 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q290 :); have q378 := (fun (q292 : Reidx q285) (q293 : ∀ (i : ShelfModel.Sample), Finite (Fin (q286 (q292.run i)))) =>
     have q294 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q292.stage) (@Transfer.tr_std q292.stage Type ℕ) :); have q295 := (Transfer.Prog.models_push _
     (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ (fun i => ℝ) q294 (@Transfer.tr_std q292.stage Type ℝ) :); have q296 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q295 :); have q301 := (Transfer.Prog.models_push _
     (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q286 (q292.run i)) (@Transfer.Prog.models_empty q292.stage) (Rep.reidx q287 q292) :); have q302 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q301 :);
     have q303 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q286 (q292.run i))) (@Transfer.Prog.models_empty q292.stage) q302 :);
     have q304 := (@Transfer.Prog.models_assumeProof q292.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin n)) q129 (fun i =>
     ⟨PUnit.unit, Fin (q286 (q292.run i))⟩) q293 q303 :); have q305 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q129) _ q304 :); have q306 := (@Transfer.Prog.models_push q292.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
     Finset ρ.2) (HFinset (HFin n)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin n)) (HFinset.univ (HFin n)) (fun i => ⟨PUnit.unit, Fin (q286 (q292.run i))⟩) (fun
     (i : ShelfModel.Sample) => @Finset.univ (Fin (q286 (q292.run i))) (Fintype.ofFinite (Fin (q286 (q292.run i))))) q303 q305 :); have q307 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 (HFin n) (HFinset.univ (HFin n))) _ q306 :);
     have q308 := (@Transfer.Prog.models_push q292.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure (HFin n)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin n)) q299
     (fun i => ⟨PUnit.unit, Fin (q286 (q292.run i))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (Fin (q286 (q292.run i))) (@Finset.univ (Fin (q286 (q292.run i))) (Fintype.ofFinite (Fin (q286 (q292.run i)))))) q303 q307 :);
     have q377 := (fun (q297 : ShelfModel.Sample → ℕ → ℝ) (q298 : Rep q292.stage q95 q297) =>
     have q330 : (∀ (q309 : Obj.El (HFin n)) (q310 : Reidx q292.stage) (q311 : (i : ShelfModel.Sample) → Fin (q286 (q292.run (q310.run i)))), Rep q310.stage (α := fun (i : ShelfModel.Sample) => Fin (q286 (q292.run
       (q310.run i)))) q309 q311 → Rep q310.stage (α := fun (i : ShelfModel.Sample) => ℝ) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) =>
       HSub.hSub (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) q27 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) q27 Transfer.Prog.empty (ieval q95 (hval q309 + OfNat.ofNat
       (nat_lit 1)))) (ieval q95 (hval q309))) q27 (q329 (ieval q95 (hval q309 + OfNat.ofNat (nat_lit 1))) (ieval q95 (hval q309)))) fun (i : ShelfModel.Sample) => HSub.hSub (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk
       (β := fun (ρ : Unit) => ℝ) () (q297 (q310.run i) ((q311 i).val + OfNat.ofNat (nat_lit 1)))) (q297 (q310.run i) (q311 i).val)).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q297
       (q310.run i) ((q311 i).val + OfNat.ofNat (nat_lit 1)))) (q297 (q310.run i) (q311 i).val)).2) := (fun (q309 : Obj.El (HFin n)) (q310 : Reidx q292.stage) (q311 : (i : ShelfModel.Sample) → Fin (q286 (q292.run (q310.run i))))
     (q312 : Rep q310.stage q309 q311) => let q313 := (hval q309 + 1 :); have q314 := (@instSubHy._proof_1 ℝ Real.instSub (ieval q95 q313) (ieval q95 (hval q309)) :); have q315 := (Transfer.Prog.models_push _ (fun ρ => Type)
     (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q310.stage) (@Transfer.tr_std q310.stage Type ℕ) :); have q316 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q27 _
     (fun i => ℝ) q315 (@Transfer.tr_std q310.stage Type ℝ) :); have q317 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q96 _ q95 _ (fun i => q297 (q310.run i)) q316 (Rep.reidx q298 q310) :);
     have q318 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q286 (q292.run (q310.run i))) (@Transfer.Prog.models_empty q310.stage) (Rep.reidx (Rep.reidx q287 q292) q310) :);
     have q319 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q309 _ q311 q318 q312 :); have q320 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n q309) _ q319 :); have q321 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
     (fixed ℕ) _ (hval q309) _ (fun i => (q311 i).val) (@Transfer.Prog.models_empty q310.stage) q320 :); have q322 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q321 (@Transfer.tr_std q310.stage ℕ 1) :);
     have q323 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval q309) 1) _ q322 :); have q324 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q313 _ (fun i => (q311 i).val + 1) q317 q323 :);
     have q325 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q27 q95 q313) _ q324 :); have q326 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (ieval q95 q313) _ (fun i => q297 (q310.run i) ((q311 i).val + 1))
     (@Transfer.Prog.models_empty q310.stage) q325 :); have q327 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q27 q95 (hval q309)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q317 q320) :);
     have q328 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (ieval q95 (hval q309)) _ (fun i => q297 (q310.run i) (q311 i).val) q326 q327 :); (Transfer.Prog.rep_read _ _ _ _ _ q314 _ q328 :) :); have q331 := (opackOn_rep (HFin n) _
     (fun i => ieval q95 (hval i + 1) - ieval q95 (hval i)) _ _ (fun i i_1 => q297 i (i_1.val + 1) - q297 i i_1.val) q302 (@Transfer.tr_std q292.stage Type ℝ) q330 (HFinset.pred (supp q299)) :); have q332 := (Transfer.Prog.models_push _
     (fun ρ => ρ.1.2 → ℝ) (Arr (HFin n) q27) _ q300 _ (fun i i_1 => q297 i (i_1.val + 1) - q297 i i_1.val) q308 q331 :); have q333 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 (HFin n) q299 q300) _ q332 :);
     have q335 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q27 q95 n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ _ _ q96 _ q95 _ q297 q295 q298) (Rep.reidx q287 q292)) :);
     have q336 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (ieval q95 n) _ (fun i => q297 i (q286 (q292.run i))) (@Transfer.Prog.models_empty q292.stage) q335 :); have q337 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
     (fixed ℕ) q27 q95 0) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q96 _ q95 _ q297 q295 q298) (@Transfer.tr_std _ ℕ _)) :); have q338 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ q122 _
     (fun i => q297 i 0) q336 q337 :); have q339 := (Transfer.tr_eq _ _ q130 _ _ _ q333 (Transfer.Prog.rep_read _ _ _ _ _ q334 _ q338) :);
     have q375 : (∀ (q340 : ShelfModel.Sample), @Eq ℝ (@FMeasure.eval (Fin (q286 (q292.run q340))) (@FMeasure.count (Fin (q286 (q292.run q340))) (@Finset.univ (Fin (q286 (q292.run q340))) (Fintype.ofFinite (Fin (q286 (q292.run q340))))))
       (fun i => q297 q340 (i.val + 1) - q297 q340 i.val)) (q297 q340 (q286 (q292.run q340)) - q297 q340 0)) := (fun (q340 : ShelfModel.Sample) => let q341 := (q286 (q292.run q340) :); have q342 := (HFinset.univ._proof_1
     (⟨⟨PUnit.unit, Fin q341⟩, q293 q340⟩) :); have q343 := (@FMeasure.eval_count (Fin q341) (@Finset.univ (Fin q341) (Fintype.ofFinite (Fin q341))) (fun i => q297 q340 (i.val + 1) - q297 q340 i.val) :); have q344 := (@congrArg _ Prop _ _
     (fun _a => _a = q297 q340 q341 - q297 q340 0) q343 :); let q345 := (@Finset.sum (Fin q341) ℝ _ (@Finset.univ (Fin q341) (Fintype.ofFinite (Fin q341))) (fun i => q297 q340 (i.val + 1) - q297 q340 i.val) :);
     have q346 := (@Finset.sum_range_sub ℝ Real.instAddCommGroup (q297 q340) q341 :); have q347 := (@congrArg _ Prop _ _ (fun _a => q345 = _a) (Eq.symm q346) :); have q348 := (@Lean.Meta.FastSubsingleton.elim _ (Fintype.instFastSubsingleton
     (Fin q341)) (Fintype.ofFinite (Fin q341)) (Fin.fintype q341) :); have q352 := (@Eq.refl (Fintype (Fin q341)) (Fintype.ofFinite (Fin q341)) :); have q353 := (@HEq.refl (Finset (Fin q341)) (@Finset.univ (Fin q341) (Fintype.ofFinite
     (Fin q341))) :); have q354 := (fun (q350 : Fintype.ofFinite (Fin q341) = Fintype.ofFinite (Fin q341)) (q351 : q350 ≍ q352) => q353 :); have q356 := (fun (q349 : Fin.fintype q341 = Fintype.ofFinite (Fin q341)) => @Eq.ndrec (Fintype
     (Fin q341)) (Fintype.ofFinite (Fin q341)) (fun (x118 : Fintype (Fin q341)) => ∀ (x119 : Fintype.ofFinite (Fin q341) = x118), (x119 ≍ q352) → @HEq (Finset (Fin q341)) (@Finset.univ (Fin q341) (Fintype.ofFinite (Fin q341))) (Finset
     (Fin q341)) Finset.univ) q354 (Fin.fintype q341) (Eq.symm q349) q348 :); have q357 := (@Eq.casesOn (Fintype (Fin q341)) (Fintype.ofFinite (Fin q341)) (fun (x119 : Fintype (Fin q341)) => fun (x : Fintype.ofFinite (Fin q341) = x119) =>
     (Fin.fintype q341 = x119) → (q348 ≍ x) → @HEq (Finset (Fin q341)) (@Finset.univ (Fin q341) (Fintype.ofFinite (Fin q341))) (Finset (Fin q341)) (@Finset.univ (Fin q341) (Fin.fintype q341))) (Fin.fintype q341) q348 q356 rfl
     (@HEq.refl _ q348) :); have q361 := (fun (q358 : Fin q341) (q359 : q358 ∈ Finset.univ) => @Eq.refl ℝ (q297 q340 (q358.val + 1) - q297 q340 q358.val) :); let q363 := (∑ i : Fin q341, (q297 q340 (i.val + OfNat.ofNat
     (nat_lit 1)) - q297 q340 i.val) :); have q366 := (@Eq.refl ℝ q345 :); have q367 := (@HEq.refl Prop (q345 = ∑ i ∈ Finset.range q341, (q297 q340 (i + 1) - q297 q340 i)) :); have q368 := (fun (q364 : q345 = q345) (q365 : q364 ≍ q366) =>
     q367 :); have q370 := (fun (q362 : q363 = q345) => @Eq.ndrec ℝ q345 (fun a' => ∀ (e_2 : q345 = a'), e_2 ≍ q366 → (q345 = ∑ i ∈ Finset.range q341, (q297 q340 (i + 1) - q297 q340 i)) ≍ (a' = ∑ i ∈ Finset.range q341, (q297 q340
     (i + 1) - q297 q340 i))) q368 q363 (Eq.symm q362) (Finset.sum_congr (eq_of_heq q357) q361) :); have q371 := (Finset.sum_congr (eq_of_heq q357) q361 :); have q372 := (@Eq.casesOn ℝ q345 (fun a x =>
     q363 = a → q371 ≍ x → (q345 = ∑ i ∈ Finset.range q341, (q297 q340 (i + 1) - q297 q340 i)) ≍ (q363 = ∑ i ∈ Finset.range q341, (q297 q340 (i + 1) - q297 q340 i))) q363 (Finset.sum_congr (eq_of_heq q357) q361) q370 rfl (@HEq.refl _
     (Finset.sum_congr (eq_of_heq q357) q361)) :); have q373 := (@Fin.sum_univ_eq_sum_range ℝ Real.instAddCommMonoid (fun i => q297 q340 (i + 1) - q297 q340 i) q341 :); (Eq.mpr (id q344) (Eq.mpr (id q347) (Eq.mpr
     (eq_of_heq q372) q373)) :) :); (Transfer.doneBase q292.stage _ (Transfer.finish _ _ q339 q375) :) :); (Transfer.dischargeFixed _ _ q96 _ _ q296 q377 :) :); (Transfer.dischargeProof _ _ _ (id q129) _ (Transfer.tr_fact (IsHFinite
     (HFin n)) _ q291) q378 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q285 Type ℕ) q380 :) :); have q383 := (@Iff.mp _ (Tropic.Good q120 false false (Tropic.Op.sub q120 q130 (ieval q95 n - q122)))
     (Tropic.Op.eqSub q120 q130 (ieval q95 n - q122)) (Transfer.doneClose _ _ q382) :); have q384 := (Tropic.spot_intro q120
     ({ base := 27, env := Tropic.fork q120 6 (Tropic.fork q120 2 (Tropic.fork q120 0 (fun h => q122 - Scale.R.val (f 0)) (Tropic.fork q120 1 (fun h => q121) fun h => q127)) (Tropic.fork q120 4 (Tropic.fork q120 3 (fun h => Scale.R.val
          (f n) - Scale.R.val (f 0)) fun h => Scale.R.val (f 0)) (Tropic.fork q120 5 (fun h => Scale.R.val (f n)) fun h => q126))) (Tropic.fork q120 9 (Tropic.fork q120 7 (fun h => q131) (Tropic.fork q120 8 (fun h => q130) fun h =>
     ieval q95 n - q122)) (Tropic.fork q120 11 (Tropic.fork q120 10 (fun h => q122) fun h => ieval q95 n) (Tropic.fork q120 12 (fun h => Tropic.Op.sub q120 q130 (ieval q95 n - q122)) fun h => ieval q95 n - Scale.R.val (f n)))) }) 12
     (Tropic.Op.sub q120 q130 (ieval q95 n - q122)) 27 rfl rfl :); have q385 := (Tropic.Lin.ofGood _ _ false q127 true _ _ q384 q383 :); have q387 := (Eq.mp (forall_congr q104) q97 _ (@le_rfl (Obj.El (fixed ℕ)) instPreorderHy n) :);
     have q388 := (@Iff.mp _ (¬Tropic.Cmp q120 (Scale.v G) q121 (ieval q95 n - Scale.R.val (f n))) (@Iff.refl _) q387 :); have q389 := (Tropic.spot_intro q120
     ({ base := 27, env := Tropic.fork q120 6 (Tropic.fork q120 2 (Tropic.fork q120 0 (fun h => q122 - Scale.R.val (f 0)) (Tropic.fork q120 1 (fun h => q121) fun h => q127)) (Tropic.fork q120 4 (Tropic.fork q120 3 (fun h => Scale.R.val
          (f n) - Scale.R.val (f 0)) fun h => Scale.R.val (f 0)) (Tropic.fork q120 5 (fun h => Scale.R.val (f n)) fun h => q126))) (Tropic.fork q120 9 (Tropic.fork q120 7 (fun h => q131) (Tropic.fork q120 8 (fun h => q130) fun h =>
     ieval q95 n - q122)) (Tropic.fork q120 11 (Tropic.fork q120 10 (fun h => q122) fun h => ieval q95 n) (Tropic.fork q120 12 (fun h => Tropic.Op.sub q120 q130 (ieval q95 n - q122)) fun h => ieval q95 n - Scale.R.val (f n)))) }) 13
     (ieval q95 n - Scale.R.val (f n)) 27 rfl rfl :); have q390 := (Tropic.spot_intro q120 ({ base := 27, env := Tropic.fork q120 6 (Tropic.fork q120 2 (Tropic.fork q120 0 (fun h => q122 - Scale.R.val (f 0)) (Tropic.fork q120 1 (fun h =>
                                                                                                q121) fun h => q127)) (Tropic.fork q120 4 (Tropic.fork q120 3 (fun h => Scale.R.val (f n) - Scale.R.val (f 0)) fun h => Scale.R.val (f 0))
                                                                                                (Tropic.fork q120 5 (fun h => Scale.R.val (f n)) fun h => q126))) (Tropic.fork q120 9 (Tropic.fork q120 7 (fun h => q131) (Tropic.fork q120 8
     (fun h => q130) fun h => ieval q95 n - q122)) (Tropic.fork q120 11 (Tropic.fork q120 10 (fun h => q122) fun h => ieval q95 n) (Tropic.fork q120 12 (fun h => Tropic.Op.sub q120 q130 (ieval q95 n - q122)) fun h =>
     ieval q95 n - Scale.R.val (f n)))) }) 1 q121 27 rfl rfl :); have q392 := (Tropic.checked q120
     ({ base := 27, env := Tropic.fork q120 6 (Tropic.fork q120 2 (Tropic.fork q120 0 (fun h => q122 - Scale.R.val (f 0)) (Tropic.fork q120 1 (fun h => q121) fun h => q127)) (Tropic.fork q120 4 (Tropic.fork q120 3 (fun h => Scale.R.val
          (f n) - Scale.R.val (f 0)) fun h => Scale.R.val (f 0)) (Tropic.fork q120 5 (fun h => Scale.R.val (f n)) fun h => q126))) (Tropic.fork q120 9 (Tropic.fork q120 7 (fun h => q131) (Tropic.fork q120 8 (fun h => q130) fun h =>
     ieval q95 n - q122)) (Tropic.fork q120 11 (Tropic.fork q120 10 (fun h => q122) fun h => ieval q95 n) (Tropic.fork q120 12 (fun h => Tropic.Op.sub q120 q130 (ieval q95 n - q122)) fun h => ieval q95 n - Scale.R.val (f n)))) })
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) 27 rfl rfl :); have q396 := (Tropic.spot_intro q120
     ({ base := 27, env := Tropic.fork q120 6 (Tropic.fork q120 2 (Tropic.fork q120 0 (fun h => q122 - Scale.R.val (f 0)) (Tropic.fork q120 1 (fun h => q121) fun h => q127)) (Tropic.fork q120 4 (Tropic.fork q120 3 (fun h => Scale.R.val
          (f n) - Scale.R.val (f 0)) fun h => Scale.R.val (f 0)) (Tropic.fork q120 5 (fun h => Scale.R.val (f n)) fun h => q126))) (Tropic.fork q120 9 (Tropic.fork q120 7 (fun h => q131) (Tropic.fork q120 8 (fun h => q130) fun h =>
     ieval q95 n - q122)) (Tropic.fork q120 11 (Tropic.fork q120 10 (fun h => q122) fun h => ieval q95 n) (Tropic.fork q120 12 (fun h => Tropic.Op.sub q120 q130 (ieval q95 n - q122)) fun h => ieval q95 n - Scale.R.val (f n)))) }) 0
     (q122 - Scale.R.val (f 0)) 27 rfl rfl :); have q404 := (fun (q98 : ¬q99 = f n - f 0) => have q271 := (fun (q269 : Tropic.Good q120 false false q127) => q98 (@Iff.mpr _ _ (@RTrop.eq G q99 _) (@Iff.mpr _ _
     (@Tropic.Op.eqSub q120 q126 _) q269)) :); have q274 := (fun (q273 : q126 = Scale.R.val (f n - f 0)) => q98 (@Iff.mpr _ _ (@RTrop.eq G q99 _) q273) :); have q275 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q99 (f n - f 0)) (Iff.mpr
     (@Iff.refl _) q274) :); have q277 := (fun (q272 : ¬Tropic.Cmp q120 (Scale.v G) q121 q127) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q126 - Scale.R.val (f n - f 0))) (@Iff.refl _) q275 (@Iff.mpr _ _ (@Iff.refl _) q272) :);
     have q278 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q120 _ 1 q121 27 rfl rfl) _ _ q132 (Classical.byContradiction q277) (@Tropic.Step.cmp_z q120 _ q121 _ q123) (Tropic.Mag.rootMark q120 (Scale.v G)) :); have q281 := (fun
     (q147 : Tropic.Cmp q120 q125 q127 q131) => have q279 := (Tropic.Mag.plus _ _ _ _ q278 _ (@Tropic.Mag.weak q120 _ _ q125 q127 _ q132 q131 _ (@Tropic.spot_intro q120 _ 7 q131 27 rfl rfl) q147 q271 (@Tropic.Mag.twoMark q120 _)) :);
     have q280 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q120 _ 7 q131 27 rfl rfl) _ _ (@Tropic.spot_intro q120 _ 1 q121 27 rfl rfl) q268 (Tropic.Step.cmp_link _ _ _ _ q147 q271) _ q279
     (@Tropic.checked q120 _ _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q280 :) :); have q283 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q282 q281 :); have q284 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q127 _ q146)
     (Tropic.Pack.spot (Nat.pow 27 7)) q283 :); have q394 := (fun (q386 : Tropic.Cmp q120 q125 q127 (ieval q95 n - Scale.R.val (f n))) => have q391 := (Tropic.Mag.plus _ _ _ _ q278 _
     (@Tropic.Mag.weak q120 _ _ q125 q127 _ q132 _ _ q389 q386 q271 (@Tropic.Mag.twoMark q120 _)) :); have q393 := (Tropic.Mag.forceOut _ _ _ _ _ _ q389 _ _ q390 q388 (Tropic.Step.cmp_link _ _ _ _ q386 q271) _ q391 q392 :);
     (Tropic.Mag.finish _ _ q393 :) :); have q395 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q389 q394 :); have q401 := (fun (q124 : ¬Tropic.Cmp q120 q125 q127 (q122 - Scale.R.val (f 0))) =>
     have q397 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q396 q124 :); have q398 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q395 (Tropic.Pack.spot (Nat.pow 27 0)) q397 :);
     have q399 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q385 _ q398 :); (Tropic.Lin.finish q120
     ({ base := 27, env := Tropic.fork q120 6 (Tropic.fork q120 2 (Tropic.fork q120 0 (fun h => q122 - Scale.R.val (f 0)) (Tropic.fork q120 1 (fun h => q121) fun h => q127)) (Tropic.fork q120 4 (Tropic.fork q120 3 (fun h => Scale.R.val
          (f n) - Scale.R.val (f 0)) fun h => Scale.R.val (f 0)) (Tropic.fork q120 5 (fun h => Scale.R.val (f n)) fun h => q126))) (Tropic.fork q120 9 (Tropic.fork q120 7 (fun h => q131) (Tropic.fork q120 8 (fun h => q130) fun h =>
     ieval q95 n - q122)) (Tropic.fork q120 11 (Tropic.fork q120 10 (fun h => q122) fun h => ieval q95 n) (Tropic.fork q120 12 (fun h => Tropic.Op.sub q120 q130 (ieval q95 n - q122)) fun h => ieval q95 n - Scale.R.val
     (f n)))) }) false q127 true (Tropic.Pack.spot (Nat.pow 27 2)) (@Tropic.spot_intro q120 _ 2 q127 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot
     (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot
     (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))))))) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Lin.plus _ _ _ _ _ q284 _ q399) 0 (@Tropic.checked q120 _ _ 27 rfl rfl) q271 :) :); have q402 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q401) q271 :); have q403 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) q123 q402 _ (@Tropic.Mag.plus q120 _ _ _ q278 _
     (@Tropic.Mag.weak q120 _ _ q125 q127 _ q132 _ _ q396 (Classical.byContradiction q401) q271 (@Tropic.Mag.twoMark q120 _))) (@Tropic.checked q120 _ _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q403 :) :);
     (Classical.byContradiction q404 :) :); (@Exists.casesOn _ _ (fun x => q99 = f n - f 0) (@approxRes_on _ _ _ q94 _ hf) q405 :) :); (@And.casesOn _ _ (fun x => q99 = f n - f 0) q62 q407 :)
   exact @Exists.casesOn _ _ (fun x => q99 = f n - f 0) (Transfer.doneClose _ _ q60) q409)

lemma Legal.ascend (hf : Legal f) {n : ℕˢ} (hn : G.Mod n)
    (h : ∀ i < n, f i ≤ f (i+1)) :
    f 0 ≤ f n := by
  have := Scale.small_hFin hn
  rw [← sub_nonneg, ← hf.sum_step]
  refine Scale.sum_nonneg (I := HFin n) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (hf J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2)
                                              (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
                                              ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                              (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) (legal_auto 1 J))))) (Plot.app (hf J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›)))) ?_
  intro i
  exact sub_nonneg.mpr (h (hval i) (by (suffices q0 : ∀ {n : ℕ} (i : Fin n), i.val < n from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q18 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2
                                             (q6.run i))) (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                             have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q10 :);
                                             have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q11 :); have q13 := (Transfer.Prog.models_push _
                                             (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) q12 (Rep.reidx q3 q6) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q16 := (fun
                                             (q15 : ShelfModel.Sample) => @q0 (q2 (q6.run q15)) (q7 q15) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q14 q16) :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q18 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                           exact Transfer.doneClose _ _ q21); clear n hn h this i; intro n i); exact i.isLt))

lemma Legal.descend (hf : Legal f) {n : ℕˢ} (hn : G.Mod n)
    (h : ∀ i < n, f (i+1) ≤ f i) :
    f n ≤ f 0 :=
  neg_le_neg_iff.mp (Legal.ascend (f := fun i => -f i) (by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_neg J) (Plot.app (hf J) ‹Plot x›)) hn
    (fun i hi => neg_le_neg (h i hi)))

end OAI.NumberTheory.RankCircuits.NSA
