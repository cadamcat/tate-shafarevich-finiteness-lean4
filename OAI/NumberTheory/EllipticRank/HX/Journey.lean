-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.HX.Advance
public import OAI.NumberTheory.EllipticRank.HX.Tel
public import OAI.NumberTheory.RankCircuits.HX.Leak
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits

namespace NSA
theorem Legal.pay_steps {G : Scale} {n : ℕˢ} {f : ℕˢ → G.R} (hf : Legal f)
    (hn : G.Mod n) (p : G.R) (h : ∀ i < n, f (i+1) ≤ f i + p) :
    f n ≤ f 0 + G.res n * p := by
  have := Scale.small_hFin hn
  rw [← sub_le_iff_le_add', ← hf.sum_step,
    show G.res n * p = Scale.sum (fun _ : HFin n => p) by
      rw [Scale.sum_const, show hcard (HFin n) = n by (suffices q0 : ∀ {n : ℕ}, Nat.card (Fin n) = n from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                            (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (HFin n)) _ q6 :);
                                                            have q9 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hcard (HFin n)) _ _ _ q7 q3) (fun (q8 : ShelfModel.Sample) => @q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                                                          exact Transfer.doneClose _ _ q12); clear n hn h this; intro n); simp]]
  exact Scale.sum_mono (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (hf J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push
                             ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
                             (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) (legal_auto 1 J))))) (Plot.app (hf J)
    (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›)))) (by exact fun I => plot_fun fun J r x a => legal_auto p J)
    (fun i => sub_le_iff_le_add'.mpr (h _ (by (suffices q0 : ∀ {n : ℕ} (i : Fin n), i.val < n from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q18 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2
                                                    (q6.run i))) (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                                    (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q10 :);
                                                    have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q11 :); have q13 := (Transfer.Prog.models_push _
                                                    (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) q12 (Rep.reidx q3 q6) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q16 := (fun
                                                    (q15 : ShelfModel.Sample) => @q0 (q2 (q6.run q15)) (q7 q15) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q14 q16) :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q18 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                                  exact Transfer.doneClose _ _ q21); clear n hn h this i; intro n i); exact i.isLt)))

end NSA
namespace HX.Hom
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y Z : C.Obj}

theorem self_image (U : X.Sub) : (id X).image U = U := by ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_join, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]

variable (n : ℕˢ) (hn : G.Mod n)

theorem rank_after_le (f : X ⟶ₕ Y) (g : Y ⟶ₕ Z) :
    (g.comp f).rank ≤ f.rank := by
  unfold rank range; rw [image_comp]
  exact dim_image_le ..

variable (f : ℕˢ → (X ⟶ₕ X)) (hf : Legal f)

/-- Naturality. -/
theorem advance_square (g : ℕˢ → (Y ⟶ₕ Y)) (hg : Legal g)
    (a : ℕˢ → (X ⟶ₕ Y))
    (h : ∀ i < n, (a (i+1)).comp (f i) = (g i).comp (a i))
    (ha : Legal a) :
    (a n).comp (advance n hn f hf n) = (advance n hn g hg n).comp (a 0) := by
  let E i := (a i).comp (advance n hn f hf i) - (advance n hn g hg i).comp (a 0)
  have z : E 0 = 0 := by simp [E]
  have hz : (E n).rank ≤ (E 0).rank := by
    apply Legal.descend (f := fun i => (E i).rank) (by unfold E; exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (legal_rank J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_sub J)
      (legal_auto X J)) (legal_auto Y J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto X J)) (legal_auto Y J)) (Plot.app (ha J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
      (Plot.app (legal_advance J) (legal_auto X J)) (legal_auto n J)) (plot_proof fun i => hn)) (hf J)) (plot_proof fun i => hf)) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J))
      (legal_auto Y J)) (legal_auto Y J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_advance J) (legal_auto Y J)) (legal_auto n J)) (plot_proof fun i => hn)) (hg J)) (plot_proof fun i => hg)) ‹Plot x›)) (legal_auto
      (a 0) J)))) hn
    intro i hi
    have e : E (i+1) = (g i).comp (E i) := by
      unfold E
      rw [advance_succ _ _ _ _ i hi,advance_succ _ _ _ _ i hi,
        ← comp_assoc,h i hi]
      ext; simp
    rw [e]
    exact rank_after_le ..
  rw [z, rank_zero] at hz
  exact sub_eq_zero.mp (rank_eq_zero.mp (le_antisymm hz (rank_nonneg _)))

variable (U : ℕˢ → X.Sub)
    (h : ∀ i < n, (f i).image (U i) ≤ U (i+1))
include h

theorem advance_in {k : ℕˢ} (hk : k ≤ n)
    (hU : Legal U) :
    (advance n hn f hf k).image (U 0) ≤ U k := by
  let A i := (advance n hn f hf i).image (U 0)
  have z : A 0 = U 0 := by simp [A,self_image]
  have m : G.Mod k := by
    have e : 0 ≤ (k:ℝˢ) ∧ (k:ℝˢ) ≤ n := by (suffices q0 : ∀ {x16 : ℕ}, ∀ (x17 : ℕ), (x16 ≤ x17) → @And (@LE.le ℝ _ 0 (Nat.cast x16)) (@LE.le ℝ _ (Nat.cast x16) (Nat.cast x17)) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q24 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :);
                                                 have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q23 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) =>
                                                 have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℝ 0) :);
                                                 have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                                 have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast k) _ (fun i =>
                                                 Nat.cast (q2 (q9.run i))) q11 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                 (hnatCast k) _ (fun i => Nat.cast (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4
                                                 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q17 :);
                                                 have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q4 (q9.run i))) q16 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                 ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q15 q20) (fun (q21 : ShelfModel.Sample) => q0 _ (q10 q21)) :); (Transfer.doneBase q9.stage _ q22 :) :);
                                                 (Transfer.dischargeProof _ _ _ hk _ q8 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
                                               exact Transfer.doneClose _ _ q28); clear n hn h advance_in k hk A z; intro k n hk); norm_cast; omega
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast k
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
     have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) }) 2 (hnatCast n) 7 rfl rfl
     have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) }) 3 (Tropic.Op.sub q5 q2
       (hnatCast n)) 7 rfl rfl
     have q12 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast n))) (Tropic.Op.leSub q5 q2 (hnatCast n)) (And.right e)
     have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) }) 0 q6 7 rfl rfl
     have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) }) 1 q2 7 rfl rfl
     have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) }) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have q27 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => have q16 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast k) q15 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q16 :) :); have q19 := (fun
       (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast n)) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q9) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _
       (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q13 :); (Tropic.Lin.finish q5
       ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1))
       (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q14 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19)
       (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q21 hn q20 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.weak q5 _ _ _ q2 _
       (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q10 (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q24 q1 q8 _ q23 q25 :);
       (Tropic.Mag.finish _ _ q26 :)
     exact Classical.byContradiction q27)
  have hz : (A k).leak (U k) ≤ (A 0).leak (U 0) := by
    apply Legal.descend (f := fun i => (A i).leak (U i)) (by unfold A; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto X J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J)
                                                               (legal_auto X J)) (legal_auto X J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_advance J) (legal_auto X J)) (legal_auto n J)) (plot_proof fun i => hn))
                                                               (hf J)) (plot_proof fun i => hf)) ‹Plot x›)) (legal_auto (U 0) J))) (Plot.app (hU J) ‹Plot x›)) m
    intro i hi
    have lt : i < n := hi.trans_le hk
    unfold A
    rw [advance_succ _ _ _ _ i lt,image_comp]
    exact (Sub.leak_anti_right _ (h i lt)).trans (leak_image_le ..)
  rw [z, Sub.leak_eq_zero.mpr le_rfl] at hz
  exact Sub.leak_eq_zero.mp (le_antisymm hz (Sub.leak_nonneg ..))

/-- Cokernel cost. -/
theorem advance_short (p : G.R)
    (step : ∀ i < n, (U (i+1)).dim - ((f i).image (U i)).dim ≤ p)
    (hU : Legal U) :
    (U n).dim - ((advance n hn f hf n).image (U 0)).dim ≤ G.res n * p := by
  let A i := (advance n hn f hf i).image (U 0)
  have z : A 0 = U 0 := by simp [A,self_image]
  calc
    _ ≤ (U n).leak (A n) :=
      sub_le_iff_le_add'.mpr (Sub.dim_le_add_leak _ _)
    _ ≤ (U 0).leak (A 0) + G.res n * p := by
      apply Legal.pay_steps (f := fun i => (U i).leak (A i)) (by unfold A; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto X J)) (Plot.app (hU J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app
        (Plot.app (legal_image J) (legal_auto X J)) (legal_auto X J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_advance J) (legal_auto X J)) (legal_auto n J)) (plot_proof fun i => hn)) (hf J)) (plot_proof fun i =>
        hf)) ‹Plot x›)) (legal_auto (U 0) J))) hn
      intro i hi
      refine (Sub.leak_triangle _ ((f i).image (U i)) _).trans ?_
      rw [add_comm]
      apply add_le_add
      · unfold A; rw [advance_succ _ _ _ _ i hi,image_comp]
        exact leak_image_le ..
      · rw [Sub.leak,inf_eq_right.mpr (h i hi)]
        exact step i hi
    _ = _ := by rw [z,Sub.leak_eq_zero.mpr le_rfl,zero_add]

/-- Kernel cost. -/
theorem advance_null (p : G.R)
    (step : ∀ i < n, (U i ⊓ (f i).ker).dim ≤ p)
    (hU : Legal U) :
    (U 0 ⊓ (advance n hn f hf n).ker).dim ≤ G.res n * p := by
  let A i := (advance n hn f hf i).image (U 0)
  have z : A 0 = U 0 := by simp [A,self_image]
  have cost : -(A n).dim ≤ -(A 0).dim + G.res n * p := by
    apply Legal.pay_steps (f := fun i => -(A i).dim) (by unfold A; exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_neg J) (Plot.app (Plot.app (Sub.legal_dim J) (legal_auto X J)) (Plot.app (Plot.app (Plot.app (Plot.app
      (legal_image J) (legal_auto X J)) (legal_auto X J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_advance J) (legal_auto X J)) (legal_auto n J)) (plot_proof fun i => hn)) (hf J)) (plot_proof fun i =>
      hf)) ‹Plot x›)) (legal_auto (U 0) J)))) hn
    intro i hi
    have le : A i ≤ U i := advance_in (hU := by exact fun I => hU I) n hn f hf U h hi.le
    have e : A (i+1) = (f i).image (A i) := by
      unfold A; rw [advance_succ _ _ _ _ i hi,image_comp]
    rw [e]
    have k : (A i ⊓ (f i).ker).dim ≤ p :=
      (Sub.dim_mono (inf_le_inf_right _ le)).trans (step i hi)
    linarith only [k,(f i).dim_inf_ker_add_image (A i)]
  rw [z] at cost
  unfold A at cost
  linarith only [cost,(advance n hn f hf n).dim_inf_ker_add_image (U 0)]

end HX.Hom
end OAI.NumberTheory.RankCircuits
