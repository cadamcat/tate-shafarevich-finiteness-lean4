-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Charge
public import OAI.NumberTheory.EllipticRank.XTR.Stack
public import OAI.NumberTheory.EllipticRank.XTR.Empirical
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Pack

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

theorem freeze (coarse : ledgerD ≤ G) (dim : V.dim = 1)
    {J I : NSA.Obj.{0}} [Air I] [Testable J] [Nonempty J]
    (F : I → J → V.Flag) (lf : Legal F) (wf : ∀ i j, (F i j).Within 0 1)
    (δ : G.R) (p : 0 < δ) (m : ledgerD.Mod δ.val⁻¹) :
    ∃ (W : C.Obj) (Y : I → W.Flag),
      Stack V W ∧ 1 ≤ W.dim ∧ ledgerD.Mod W.dim.val ∧
      Legal Y ∧ (∀ i, (Y i).Within 0 1) ∧
      (∀ i i', F i = F i' → Y i = Y i') ∧
      ∀ i i', |e (Y i) (Y i') / W.dim - ravg (fun j => e (F i j) (F i' j))| ≤ δ := by
  let c (z : I ×ᵢ I) (j : J) := e (F (ifst z) j) (F (isnd z) j)
  have small z j : ledgerD.Mod (c z j).val := by
    have u : c z j ≤ 1 := e_unit dim (wf ..) (wf ..)
    have n : 0 ≤ c z j := e_nonneg ..
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.R.val (c z j)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Q 510000000
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
     let q9 := Tropic.Step.one q5
     have q10 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) q6 q9 (@And.right _ _ (@QS_cmp _)) q8
     have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q9) }) 2 (Tropic.Op.sub q5 q2 q9) 7 rfl rfl
     have q13 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 1)) (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q9)) (Tropic.Op.leSub q5 q2 q9) (Iff.mp (@RTrop.le G (c z j) 1) u)
     have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q9) }) 0 q9 7 rfl rfl
     have q18 := @Iff.mp _ (Tropic.Good q5 true false q2) (@RTrop.le G 0 (c z j)) n
     have q23 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q9) }) 1 q2 7 rfl rfl
     have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q9) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
     have q27 := fun (q1 : ¬Scale.Mod ledgerD q2) => have q20 := (fun (q17 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 (Scale.v ledgerD) q2 q9 q1 (Tropic.Step.sign_zero _ _ q18 q17) :); have q22 := (fun (q11 : ¬Tropic.Cmp q5
       (Tropic.Step.two q5) q2 q9) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
       (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q12 q13) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q9 _
       (@Tropic.spot_intro q5 _ 0 q9 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 q9))) _ q15 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2)
       fun h => Tropic.Op.sub q5 q2 q9) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot
       (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q16 0
       (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q14 (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 (Scale.v ledgerD) q2 q9 q1) (Tropic.Mag.twoMark q5 (Scale.v ledgerD)) :);
       have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q23 q1 q10 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
     exact Classical.byContradiction q27)
  obtain ⟨K,d,g,k,n,x,a⟩ := Scale.empirical coarse ((Air.log _).mono root_le_ledger)
    (HDist.unif J) c (by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Plot.app (legal_e J_2) (legal_auto V J_2)) (Plot.app (Plot.app (lf J_2) (Transfer.Prog.plot_read
                           ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                           ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2)
                           (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))))) ‹Plot x_1›)) (Plot.app (Plot.app (lf J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))))) ‹Plot x_1›)) small δ p m
  let W := Πₕ _ : K, V
  have eq : W.dim = G.res (hcard K) := by
    unfold W; rw [dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) _,dim,Scale.sum_const,mul_one]
  have low : (1:ℝˢ) ≤ hcard K := by
    (suffices q0 : ∀ (x29 : Type), (Finite x29) → (Nonempty x29) → @LE.le ℝ _ 1 (Nat.cast (Nat.card x29)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 K q2) => have q4 := (Transfer.tr_fact (IsHFinite K) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ K _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q21 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q19 := (fun (q7 : Reidx q5.stage)
          (q8 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run (q7.run i)))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 1) :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ (fun i => q2 (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :);
          have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 K) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard K) _ (fun i => Nat.card (q2 (q5.run (q7.run i))))
          (@Transfer.Prog.models_empty q7.stage) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard K)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
          (hcard K)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q7.run i))))) q9 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q17 := (fun (q16 : ShelfModel.Sample) => q0 _ (q6 (q7.run q16))
          (q8 q16) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.dischargeProof _ _ _ n _ (Transfer.tr_nonempty _ _ (Rep.reidx q3 q5)) q19 :) :); (Transfer.dischargeProof _ _ _ k _ q4 q21 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
        exact Transfer.doneClose _ _ q24); clear K d g k n x a W eq; intro K k n); exact_mod_cast Nat.card_pos
  have cm := ledgerD.small_mod K
  let Y (i : I) : W.Flag := Flag.pi (l := by exact fun I => plot_fun fun J r x a => legal_auto V J) (lx := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (lf J_1) (legal_auto i J_1)) (Plot.app
    (legal_ieval_const x J_1) ‹Plot x_1›)) (fun b => F i (x b))
  refine ⟨W,Y,(Stack.refl V).power K, by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Hy ℝ) := hnatCast (hcard K)
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          let q6 := Tropic.Step.one q5
                                          let q8 := Q 510000000
                                          have q10 := fun (q7 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                            (Tropic.Step.of_zero q5 q8 true q7)
                                          have q11 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) q8 q6 (@And.right _ _ (@QS_cmp _)) q10
                                          let q13 := Tropic.Step.two q5
                                          let q14 := q2 - Scale.R.val (Scale.res G q2)
                                          let q15 := Scale.R.val (Obj.dim W)
                                          let q16 := Tropic.Op.sub q5 q6 q15
                                          let q17 := Tropic.Step.cost q5 (Scale.v ledgerD)
                                          have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q19 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q6) fun h => q16)) (Tropic.fork q5 3 (fun h =>
                                                                             q17) (Tropic.fork q5 4 (fun h => Scale.v ledgerD) fun h => q2))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => 2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 2
                                            (Scale.v ledgerD)) fun h => q8)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q6 q2) fun h => q15) (Tropic.fork q5 11 (fun h => Tropic.Op.sub q5 q15 (Scale.R.val
                                            (Scale.res G q2))) fun h => Scale.R.val (Scale.res G q2)))) }
                                          have q21 := Tropic.spot_intro q5 q19 9 (Tropic.Op.sub q5 q6 q2) 17 rfl rfl
                                          have q22 := @Iff.mp (1 ≤ q2) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 q2)) (Tropic.Op.leSub q5 q6 q2) low
                                          have q26 := fun (q12 : ¬Tropic.Cmp q5 q13 q6 q2) => have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q19 5 q2 17 rfl rfl) q12 :); have q23 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q21 q22) :); have q24 := (Tropic.Lin.plus _ _ _ _ _
                                            (@Tropic.Lin.ofZero q5 _ _ q6 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 9 _ 17 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 5 q2 17 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 1 q6 17 rfl rfl)
                                            (@Tropic.Op.subRow q5 q6 q2))) _ q23 :); (Tropic.Lin.finish q5 q19 true q6 true (Tropic.Pack.spot (Nat.pow 17 1)) (@Tropic.spot_intro q5 _ 1 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))
                                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) q24 0
                                                                                        (@Tropic.checked q5 q19 _ 17 rfl rfl) (Tropic.Step.pos_one q5) :)
                                          have q27 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q11
                                          have q28 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q19 1 q6 17 rfl rfl)
                                          have q29 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q28)
                                          have q30 := Tropic.spot_intro q5 q19 4 (Scale.v ledgerD) 17 rfl rfl
                                          have q32 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q19 _ (@Tropic.Lin.rscale q5 q19 _ _ (@Tropic.spot_intro q5 q19 6 _ 17 rfl rfl) q6 _ (Tropic.spot_intro q5 q19 1 q6 17 rfl rfl) 1 2
                                            (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 7 _ 17 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro q5 q19 6 _ 17 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                          have q33 := Tropic.spot_intro q5 q19 7 (Tropic.Op.sub q5 2 (Scale.v ledgerD)) 17 rfl rfl
                                          have q34 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v ledgerD))) (Tropic.Op.leSub q5 2 (Scale.v ledgerD)) (Scale.two_le (QS 510000000))
                                          have q37 := fun (q31 : ¬Tropic.Promo q5 true q6 (Scale.v ledgerD)) => have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))
                                            (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q30 q31) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q33 q34) :);
                                            (Tropic.Lin.finish q5 q19 true q6 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q5 q19 1 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                               (Tropic.Pack.spot (Nat.pow 17 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7))
                                               (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q35) 1 (@Tropic.checked q5 q19 _ 17 rfl rfl) (Tropic.Step.pos_one q5) :)
                                          have q38 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q37)
                                          have q39 := Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q5 q19 1 q6 17 rfl rfl) coarse (Tropic.Step.cmp_link _ q13 _ _ q38 q11) (Tropic.Mag.rootMark q5 (Scale.v G))
                                          have q41 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q28)
                                          have q44 := fun (q42 : Tropic.Good q5 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q42)
                                          have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q8 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                          have q49 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) 17 rfl rfl
                                          have q51 := fun (q40 : Tropic.Cmp q5 q13 q17 q6) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q17 17 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 17 rfl rfl) q40 q44
                                            (Tropic.Mag.rootMark q5 q13) :); have q46 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q17 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q41 _ q45)
                                            (@Tropic.checked q5 q19 _ 17 rfl rfl) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 8 q8 17 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 17 rfl rfl) (@And.right _ _
                                            (@QS_cmp _)) q10 q46 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q19 8 q8 17 rfl rfl) q48 q11 _ q47 q49 :);
                                            (Tropic.Mag.finish _ _ q50 :)
                                          have q52 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q5 q19 3 q17 17 rfl rfl) _ _ q30 (Tropic.Step.cost_ub _ _ q51) q44 (Tropic.Mag.twoMark q5 (Scale.v G))
                                          have q53 := Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.plus _ _ _ _ q39 _ q52)
                                          have q54 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q17 17 rfl rfl) _ q53 (@Tropic.checked q5 q19 _ 17 rfl rfl)
                                          have q55 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 5 q2 17 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 17 rfl rfl) cm q27 q54
                                          have q57 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 17 rfl rfl) _ _
                                            (@Tropic.spot_intro q5 _ 5 q2 17 rfl rfl) q3 q11 _ q55 (@Tropic.checked q5 q19 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :)
                                          have q58 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q57)
                                          have q59 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q14) (@Iff.refl _) q58
                                          have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q16 _ (Tropic.spot_intro q5 q19 2 q16 17 rfl rfl) q15 _ (@Tropic.spot_intro q5 q19 10 q15 17 rfl rfl) q6 _
                                            (Tropic.spot_intro q5 q19 1 q6 17 rfl rfl) (@Tropic.Op.subRow q5 q6 q15))) _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 11 _ 17 rfl rfl) _ _
                                            (@Tropic.spot_intro q5 q19 12 _ 17 rfl rfl) q15 _ (@Tropic.spot_intro q5 q19 10 q15 17 rfl rfl) (@Tropic.Op.subRow q5 q15 _)))
                                          have q62 := Tropic.Lin.rzPlus _ _ _ q61 _ (@Tropic.Lin.rzPlus q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ q21 q2 _ (Tropic.spot_intro q5 q19 5 q2 17 rfl rfl) q6 _
                                            (Tropic.spot_intro q5 q19 1 q6 17 rfl rfl) (@Tropic.Op.subRow q5 q6 q2)) _ (@Tropic.Lin.radd q5 q19 q14 _ (@Tropic.spot_intro q5 q19 0 q14 17 rfl rfl) _ _
                                            (@Tropic.spot_intro q5 q19 12 _ 17 rfl rfl) q2 _ (Tropic.spot_intro q5 q19 5 q2 17 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                                          have q63 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q15 _) (@Iff.mp _ _ (@RTrop.eq G _ _) eq))
                                          have q64 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q5 q19 11 _ 17 rfl rfl) q63
                                          have q65 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q62) (Tropic.Pack.spot (Nat.pow 17 11)) q64
                                          have q78 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 1) q15))
                                          have q88 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 17 2)))))) 17 rfl rfl
                                          have q90 := fun (q1 : ¬1 ≤ Obj.dim W) => have q70 := (fun (q68 : Tropic.Good q5 true true q16) => have q69 := (Iff.mpr (@RTrop.le G 1 (Obj.dim W)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q15) q68) :);
                                            (q1 q69 :) :); have q72 := (fun (q60 : ¬Tropic.Promo q5 true q16 q14) => have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q14 17 rfl rfl) q60 :);
                                            have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) (@Tropic.Lin.ofGood q5 q19 _ q16 _ _ _ q21 q22) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 17 0))) q66 :); (Tropic.Lin.finish q5 q19 true q16 true (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q5 q19 2 q16 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))
                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))))))
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.spot (Nat.pow 17 11)))
                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q67) 0
                                            (@Tropic.checked q5 q19 _ 17 rfl rfl) q70 :) :); have q73 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72) :); have q76 := (fun (q74 : Tropic.Good q5 false false q16) =>
                                            have q75 := (@Iff.mpr (@LE.le (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q15) (Tropic.Good q5 true true q16) (Tropic.Op.leSub q5 q6 q15) (Tropic.Step.of_zero _ _ true q74) :); (q1 (Iff.mpr
                                            (@RTrop.le G 1 (Obj.dim W)) q75) :) :); have q82 := (fun (q79 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 1) q15) => have q80 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
                                            (@Tropic.Op.eqSub q5 q6 q15) q79) :); have q81 := (@Iff.mpr (@LE.le (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q15) (Tropic.Good q5 true true q16) (Tropic.Op.leSub q5 q6 q15) q80 :); (q1 (Iff.mpr
                                            (@RTrop.le G 1 (Obj.dim W)) q81) :) :); have q83 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 1 (Obj.dim W)) (Iff.mpr q78 q82) :); have q85 := (fun (q77 : ¬Tropic.Cmp q5 (Scale.v G) q6 q16) =>
                                            @Iff.mp _ (@Not (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q15))))
                                            (@Iff.refl _) q83 (@Iff.mpr _ _ (@Iff.refl _) q77) :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 q16 17 rfl rfl)
                                            (Classical.byContradiction q85) q11 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q87 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q5 q19 2 q16 17 rfl rfl) _ _
                                            (Tropic.spot_intro q5 q19 0 q14 17 rfl rfl) q73 q76 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q14 17 rfl rfl) _ _
                                            (Tropic.spot_intro q5 q19 1 q6 17 rfl rfl) q59 (Tropic.Step.cmp_link _ q13 _ _ q73 q76) _ (Tropic.Mag.plus _ _ _ _ q86 _ q87) q88 :); (Tropic.Mag.finish _ _ q89 :)
                                          exact Classical.byContradiction q90), by (set_option backward.isDefEq.respectTransparency false in
                                                                                    let q2 := Scale.R.val (Obj.dim W)
                                                                                    let q3 : (Hy ℝ) := hnatCast (hcard K)
                                                                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                    let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                    let q7 := Tropic.Step.one q6
                                                                                    let q9 := Q 510000000
                                                                                    have q11 := fun (q8 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9)
                                                                                      (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q9 true q8)
                                                                                    have q12 := Tropic.Step.cmp_link q6 (Scale.v ledgerD) q9 q7 (@And.right _ _ (@QS_cmp _)) q11
                                                                                    let q14 := Tropic.Step.two q6
                                                                                    let q15 := q3 - Scale.R.val (Scale.res G q3)
                                                                                    let q16 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q7) fun h => q2))
                                                                                                                       (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => Tropic.Op.sub q6 q7 q3) (Tropic.fork q6 5 (fun h =>
                                                                                      Tropic.Op.sub q6 q2 (Scale.R.val (Scale.res G q3))) fun h => Scale.R.val (Scale.res G q3))) }
                                                                                    have q18 := Tropic.spot_intro q6 q16 4 (Tropic.Op.sub q6 q7 q3) 11 rfl rfl
                                                                                    have q19 := @Iff.mp (1 ≤ q3) (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 q3)) (Tropic.Op.leSub q6 q7 q3) low
                                                                                    have q23 := fun (q13 : ¬Tropic.Cmp q6 q14 q7 q3) => have q17 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q16 3 q3 11 rfl rfl) q13 :);
                                                                                      have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                                      (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q18 q19) :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q7 _ (@Tropic.Lin.radd q6 _ _ _
                                                                                      (@Tropic.spot_intro q6 _ 4 _ 11 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 3 q3 11 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl)
                                                                                      (@Tropic.Op.subRow q6 q7 q3))) _ q20 :); (Tropic.Lin.finish q6 q16 true q7 true (Tropic.Pack.spot (Nat.pow 11 1))
                                                                                                                                  (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                  (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                  (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                                                                                                                  (Tropic.Pack.spot (Nat.pow 11 4))))) q21 0 (@Tropic.checked q6 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                                                                                    have q24 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q12
                                                                                    have q25 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v G) (Scale.v ledgerD))
                                                                                    have q26 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 3 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) cm q24
                                                                                      (Tropic.Mag.rightMark _ _ _ _ q25)
                                                                                    have q33 := Tropic.spot_intro q6 q16 6 (Scale.R.val (Scale.res G q3)) 11 rfl rfl
                                                                                    have q34 := Tropic.Op.subRow q6 q3 (Scale.R.val (Scale.res G q3))
                                                                                    have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 0 q15 11 rfl rfl) _ _ q33 _ _ (Tropic.spot_intro q6 q16 3 q3 11 rfl rfl) q34
                                                                                    have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 5 _ 11 rfl rfl) _ _
                                                                                      (@Tropic.spot_intro q6 q16 6 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q6 q16 2 q2 11 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) _ q35
                                                                                    have q37 := Tropic.spot_intro q6 q16 5 (Tropic.Op.sub q6 q2 (Scale.R.val (Scale.res G q3))) 11 rfl rfl
                                                                                    have q38 := Tropic.Op.eqSub q6 q2 (Scale.R.val (Scale.res G q3))
                                                                                    have q39 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q2 (Scale.R.val (Scale.res G q3)))) q38 (@Iff.mp _ _ (@RTrop.eq G _ _) eq)
                                                                                    have q40 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q36) (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q37 q39)
                                                                                    have q55 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                      (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                                                    have q57 := fun (q1 : ¬Scale.Mod ledgerD q2) => have q29 := (fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                      (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 q3 11 rfl rfl) q4 q12 _ q26 (@Tropic.checked q6 q16 _ 11 rfl rfl) :);
                                                                                      have q28 := (Tropic.Mag.joinOut _ _ _ _ q27 (@Tropic.Mag.forceOut q6 q16 _ _ q7 _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) q2 _
                                                                                      (@Tropic.spot_intro q6 q16 2 q2 11 rfl rfl) q1 q12 _ (@Tropic.Mag.weak q6 q16 _ _ q2 _ (@Tropic.spot_intro q6 q16 2 q2 11 rfl rfl) q7 _
                                                                                      (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) (@Scale.R.mod G _) (@Tropic.Step.cmp_z q6 _ q2 q7 q1) (@Tropic.Mag.leftMark q6 _ _ _ q25))
                                                                                      (@Tropic.checked q6 q16 _ 11 rfl rfl)) :); (Tropic.Mag.finish _ _ q28 :) :); have q30 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q3)
                                                                                      (Classical.byContradiction q29) :); have q31 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q30 :); have q46 := (fun
                                                                                      (q41 : Tropic.Cmp q6 q14 q2 q3) => have q42 := (Tropic.Step.cmp_link _ _ _ _ q41 (Tropic.Step.cmp_z q6 (Scale.v ledgerD) q2 q7 q1) :);
                                                                                      have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 3 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) cm q42
                                                                                      (Tropic.Mag.rootMark q6 (Scale.v ledgerD)) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 2 q2 11 rfl rfl) _ _
                                                                                      (Tropic.spot_intro q6 q16 3 q3 11 rfl rfl) q41 (Tropic.Step.cmp_z q6 (Scale.v ledgerD) q2 q7 q1) (Tropic.Mag.twoMark q6 (Scale.v ledgerD)) :);
                                                                                      have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q2 11 rfl rfl) q1 q12 _
                                                                                      (Tropic.Mag.plus _ _ _ _ q43 _ q44) (@Tropic.checked q6 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :);
                                                                                      have q47 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q16 3 q3 11 rfl rfl) q46 :); have q51 := (fun
                                                                                      (q32 : ¬Tropic.Cmp q6 q14 q2 q15) => have q48 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q16 0 q15 11 rfl rfl) q32 :);
                                                                                      have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q48 :);
                                                                                      (Tropic.Lin.finish q6 q16 false q2 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q16 2 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 6)))
                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                                                                                      (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                      (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q49) 0 (@Tropic.checked q6 q16 _ 11 rfl rfl)
                                                                                      (Tropic.Step.cmp_z q6 (Scale.v ledgerD) q2 q7 q1) :) :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) (Tropic.Step.cmp_z q6
                                                                                      (Scale.v ledgerD) q2 q7 q1) :); have q53 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) _ _
                                                                                      (Tropic.spot_intro q6 q16 2 q2 11 rfl rfl) q1 q12 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 2 q2 11 rfl rfl) _ _
                                                                                      (Tropic.spot_intro q6 q16 0 q15 11 rfl rfl) (Classical.byContradiction q51) (Tropic.Step.cmp_z q6 (Scale.v ledgerD) q2 q7 q1) (Tropic.Mag.twoMark q6
                                                                                      (Scale.v G)) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q15 11 rfl rfl) _ _
                                                                                      (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) q31 q52 _ (Tropic.Mag.plus _ _ _ _ q53 _ q54) q55 :); (Tropic.Mag.finish _ _ q56 :)
                                                                                    exact Classical.byContradiction q57), by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_pi J_1) (legal_auto K J_1)) (plot_proof fun i => g)) (plot_fun fun J r x a => legal_auto V J)) (plot_fun fun J_2 r x_2 a => Plot.app (Plot.app (lf J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) (Plot.app (legal_ieval_const x J_2) ‹Plot x_2›))) (plot_proof fun i I => plot_fun fun J r x a => legal_auto V J)) (plot_proof fun i I_2 => plot_fun fun J_2 r x_2 a => Plot.app (Plot.app (lf J_2) (legal_auto (x_1 i) J_2)) (Plot.app (legal_ieval_const x J_2) ‹Plot x_2›)),
    fun _ => Flag.within_pi (fun _ => wf ..), ?_, ?_⟩
  · intro i j h; unfold Y; simp [h]
  · intro i j
    unfold e Y
    rw [Flag.d_sq_pi,eq, ← rexpect_unif (by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (Plot.app (Plot.app (lf J_1) (legal_auto i J_1))
      (Plot.app (legal_ieval_const x J_1) ‹Plot x_1›))) (Plot.app (Plot.app (lf J_1) (legal_auto j J_1)) (Plot.app (legal_ieval_const x J_1) ‹Plot x_1›))))]
    simpa [c,e] using a (ipair i j)
