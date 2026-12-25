-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Whole
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G H : Scale}

structure FitsZ (G : Scale) (n : ℤˢ) : Prop where
  nn : 0 ≤ n
  mod : G.Mod n

namespace FitsZ
variable {m n : ℤˢ}

theorem zero : FitsZ G 0 := ⟨le_rfl, by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                    have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                    have q6 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                                    exact Classical.byContradiction q6)⟩

theorem add (a : FitsZ G m) (b : FitsZ G n) : FitsZ G (m+n) :=
  ⟨add_nonneg a.nn b.nn,by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                       let q2 : (Hy ℝ) := hintCast m + hintCast n
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       let q6 := Tropic.Step.one q5
                                       have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                       let q10 := Tropic.Step.two q5
                                       have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast n) fun h => hintCast m) }) 3
                                         (hintCast m) 7 rfl rfl
                                       have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast n) fun h => hintCast m) }) 2
                                         (hintCast n) 7 rfl rfl
                                       have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast n) fun h => hintCast m) }) 1 q2 7 rfl rfl
                                       have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (Obj.El (fixed ℝ)) q2)
                                       have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                       have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast n) fun h => hintCast m) }) 0 q6 7 rfl rfl
                                       have q27 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast n) fun h => hintCast m) }) (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                       have q29 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q16 : Tropic.Cmp q5 q10 q2 (hintCast m)) => have q17 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ q11 q6 _
                                         (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) (@mod G m a) (@Tropic.Step.cmp_link q5 q10 q2 _ q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1)) (@Tropic.Mag.rootMark q5 _)) _
                                         (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q11 q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) _ _ q13 q1 q8 _ q17 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q18 :) :); have q22 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 (hintCast n)) =>
                                         have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q19) (Tropic.Pack.spot (Nat.pow 7 2))
                                         (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q9) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0
                                         (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z q5
                                         (Scale.v G) q2 q6 q1) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q24 (mod b) q23 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q26 := (Tropic.Mag.plus _ _ _ _ q25 _
                                         (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q12 (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                         have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q13 q1 q8 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                       exact Classical.byContradiction q29)⟩

theorem subsize (a : FitsZ G m) (h : 0 ≤ n) (k : n ≤ m) : FitsZ G n := by
  have : 0 ≤ (n:ℝˢ) := by exact_mod_cast h
  have : (n:ℝˢ) ≤ m := by exact_mod_cast k
  exact ⟨h,by (set_option backward.isDefEq.respectTransparency false in
               rename_i qi1
               let q2 : (Hy ℝ) := hintCast n
               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
               let q6 := Tropic.Step.one q5
               have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
               have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast m) fun h => Tropic.Op.sub q5 q2 (hintCast m)) }) 2
                 (hintCast m) 7 rfl rfl
               have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast m) fun h => Tropic.Op.sub q5 q2 (hintCast m)) }) 3 (Tropic.Op.sub q5 q2
                 (hintCast m)) 7 rfl rfl
               have q12 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hintCast m))) (Tropic.Op.leSub q5 q2 (hintCast m)) this
               have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast m) fun h => Tropic.Op.sub q5 q2 (hintCast m)) }) 0 q6 7 rfl rfl
               have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast m) fun h => Tropic.Op.sub q5 q2 (hintCast m)) }) 1 q2 7 rfl rfl
               have q26 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast m) fun h => Tropic.Op.sub q5 q2 (hintCast m)) }) (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
               have q28 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 (Tropic.Step.sign_zero q5 q2 qi1 q15) :); have q19 := (fun
                 (q9 : ¬Tropic.Promo q5 true q2 (hintCast m)) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q10 q9) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _
                 (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q13 :); (Tropic.Lin.finish q5
                 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast m) fun h => Tropic.Op.sub q5 q2 (hintCast m)) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1))
                 (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q14 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.promo_cmp _ _ _ _
                 (Classical.byContradiction q19) :); have q21 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q20 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q22 (mod a) q21
                 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q5 _ _ _ q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q10 q20 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1)
                 (@Tropic.Mag.twoMark q5 _)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q25 q1 q8 _ q24 q26 :); (Tropic.Mag.finish _ _ q27 :)
               exact Classical.byContradiction q28)⟩

theorem mono (a : FitsZ G m) (gh : G ≤ H) : FitsZ H m := ⟨a.nn,a.mod.mono gh⟩

theorem seg (a : FitsZ G m) : G.Small (ZSeg 0 m) :=
  ZSeg.small _ _ (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                 have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                 have q6 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                 exact Classical.byContradiction q6)) a.mod
theorem ne (a : FitsZ G m) : Nonempty (ZSeg 0 m) := ⟨ZSeg.mk 0 le_rfl a.nn⟩

end FitsZ

theorem descendNat (gh : G ≤ H) {n : ℕˢ} (mn : G.Mod n)
    (f : ℕˢ → H.R) (h : ∀ i < n, f (i+1) ≤ₐ[H.res G.v] f i)
    (lf : Legal f) :
    f n ≤ₐ[H.res G.v] f 0 := by
  have s := Scale.small_hFin mn
  have := s.mono gh
  have e := Scale.sum_nonpos_thru gh
    (fun i : HFin n => f (hval i + 1) - f (hval i)) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (lf J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ =>
                                                          ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
                                                          ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
                                                          (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) (legal_auto 1 J))))) (Plot.app (lf J) (Transfer.Prog.plot_read
      ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
      (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›)))) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
       let q7 := Scale.R.val (Scale.res H (Scale.v G))
       let q8 := Tropic.Step.one q6
       let q37 := Tropic.Step.cost q6 (Scale.v G)
       let q38 := Scale.v G - q7
       have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q49 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
       let q53 := Tropic.Step.two q6
       have q97 := fun (q95 : Tropic.Good q6 false false q37) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q95)
       have q111 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v G))) (Tropic.Op.leSub q6 2 (Scale.v G)) (Scale.two_le G)
       have q176 : (∀ (q1 : Obj.El (HFin n)), AlmostLE (Scale.v G) (Scale.R.val (f (hval q1 + 1) - f (hval q1))) 0) := fun (q1 : Obj.El (HFin n)) => let q3 := (Scale.R.val (f (hval q1 + 1) - f (hval q1)) :); let q9 := (@max (Obj.El
         (fixed ℝ)) _ q3 (@Scale.R.val H 0) :); have q30 := (fun (q10 : ShelfModel.Stage) => have q28 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q10 n q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q11
         (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q27 := (fun (q15 : Reidx q10) (q16 : (i : ShelfModel.Sample) → Fin (q11 (q15.run i)))
         (q17 : Rep q15.stage q1 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q11 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q12 q15) :);
         have q19 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q1 _ q16 q18 q17 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n q1) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ (hval q1) _ (fun i => (q16 i).val) (@Transfer.Prog.models_empty q15.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q11 (q15.run i)) q21 (Rep.reidx q12 q15) :);
         have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q22 :); have q25 := (fun (q24 : ShelfModel.Sample) => @Fin.isLt (q11 (q15.run q24)) (q16 q24) :); (Transfer.doneBase q15.stage _
         (Transfer.finish _ _ q23 q25) :) :); (Transfer.discharge _ _ (HFin n) _ _ q14 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℕ) q28 :) :); have q32 := (fun (q4 : Tropic.Cmp q6 q7 q8 q9) => Iff.mp
         (@Iff.refl _) (h _ (Transfer.doneClose _ _ q30)) (@Iff.mpr _ _ (@RTrop.grow H _ _ _) q4) :); let q34 := (q3 - 0 :); let q35 := (max q34 0 :); let q36 := (Tropic.Op.sub q6 q35 (Tropic.Step.zero q6) :);
         let q40 : (Tropic.Basis q6) := (({ base := 19, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q37) fun h => q8) (Tropic.fork q6 2 (fun h => q9) fun h => q35)) (Tropic.fork q6 5
                                              (Tropic.fork q6 4 (fun h => q36) fun h => q38) (Tropic.fork q6 6 (fun h => Scale.v G) fun h => 2))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 2
         (Scale.v G)) fun h => q7) (Tropic.fork q6 10 (fun h => Tropic.Step.zero q6) fun h => Tropic.Step.cost q6 q7)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q34) fun h => Scale.R.val (f (hval q1 + 1)) - Scale.R.val (f (hval q1)))
         (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 q35 q34) fun h => Tropic.Op.sub q6 q9 (Scale.R.val (f (hval q1 + 1)) - Scale.R.val (f (hval q1)))))) } : (Tropic.Basis q6)) :); have q41 := (Tropic.spot_intro q6 q40 10
         (Tropic.Step.zero q6) 19 rfl rfl :); have q42 := (Tropic.spot_intro q6 q40 13 (Scale.R.val (f (hval q1 + 1)) - Scale.R.val (f (hval q1))) 19 rfl rfl :); have q43 := (Tropic.Op.subRow q6 (Scale.R.val (f (hval q1 + 1)) - Scale.R.val
         (f (hval q1))) (Tropic.Step.zero q6) :); have q44 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q40 12 q34 19 rfl rfl) _ _ q41 _ _ q42 q43 :); have q45 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q40 14 _ 19 rfl rfl) _ _
         (Tropic.spot_intro q6 q40 12 q34 19 rfl rfl) _ _ (Tropic.spot_intro q6 q40 3 q35 19 rfl rfl) (Tropic.Op.subRow q6 q35 q34) :); have q46 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q44) _ q45 :);
         have q47 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q40 _ (@Tropic.Lin.radd q6 q40 q36 _ (@Tropic.spot_intro q6 q40 4 q36 19 rfl rfl) _ _ q41 q35 _ (Tropic.spot_intro q6 q40 3 q35 19 rfl rfl) (@Tropic.Op.subRow q6 q35 _))) _
         (@Tropic.Lin.rzNeg q6 q40 _ (@Tropic.Lin.radd q6 q40 _ _ (@Tropic.spot_intro q6 q40 15 _ 19 rfl rfl) _ _ q42 q9 _ (@Tropic.spot_intro q6 q40 2 q9 19 rfl rfl) (@Tropic.Op.subRow q6 q9 _))) :);
         have q48 := (Tropic.Lin.ofZero _ _ true q36 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q47) :); have q50 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q41 q49) 2 :);
         have q54 := (Tropic.Lin.ofZero _ _ false q35 _ (@Tropic.Lin.rzNeg q6 q40 _ (@Tropic.Lin.radd q6 q40 q36 _ (@Tropic.spot_intro q6 q40 4 q36 19 rfl rfl) _ _ q41 q35 _ (Tropic.spot_intro q6 q40 3 q35 19 rfl rfl)
         (@Tropic.Op.subRow q6 q35 _))) :); have q55 := (Tropic.Lin.ofGood _ _ false q35 false _ _ q41 rfl :); have q69 := (Tropic.Lin.ofGood _ _ true q36 false _ _ (@Tropic.spot_intro q6 q40 15 _ 19 rfl rfl) (@Tropic.Op.maxX q6 _ _) :);
         have q81 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q40 1 q8 19 rfl rfl) :); have q82 := (Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q81) :); have q85 := (Tropic.Lin.rscale _ _ _ _
         (Tropic.spot_intro q6 q40 7 2 19 rfl rfl) _ _ (Tropic.spot_intro q6 q40 1 q8 19 rfl rfl) _ _ (Tropic.Op.castRow q6 2) :); have q86 := (Tropic.Lin.rzPlus _ _ _ q85 _ (@Tropic.Lin.rzPlus q6 q40 _ (@Tropic.Lin.radd q6 q40 _ _
         (@Tropic.spot_intro q6 q40 8 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q40 6 _ 19 rfl rfl) _ _ (Tropic.spot_intro q6 q40 7 2 19 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.radd q6 q40 q38 _
         (Tropic.spot_intro q6 q40 5 q38 19 rfl rfl) q7 _ (@Tropic.spot_intro q6 q40 9 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q40 6 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ q7))) :); have q91 := (Tropic.spot_intro q6 q40 6
         (Scale.v G) 19 rfl rfl :); have q105 := (Tropic.spot_intro q6 q40 11 (Tropic.Step.cost q6 q7) 19 rfl rfl :); have q106 := (Tropic.Mag.marked _ _ _ _ _ q105 (Tropic.Mag.rootMark q6 q7) :);
         have q109 := (Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q6 q40 _ q85 _ (@Tropic.Lin.radd q6 q40 _ _ (@Tropic.spot_intro q6 q40 8 _ 19 rfl rfl) _ _ q91 _ _ (Tropic.spot_intro q6 q40 7 2 19 rfl rfl)
         (@Tropic.Op.subRow q6 _ _))) :); have q110 := (Tropic.spot_intro q6 q40 8 (Tropic.Op.sub q6 2 (Scale.v G)) 19 rfl rfl :); have q114 := (fun (q108 : ¬Tropic.Promo q6 true q8 (Scale.v G)) => have q112 := (Tropic.Lin.plus _ _ _ _
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q91 q108) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q110 q111) :);
         (Tropic.Lin.finish q6 q40 true q8 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q6 q40 1 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 1)
         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Lin.plus _ _ _ _ _ q109 _ q112) 1 (@Tropic.checked q6 q40 _ 19 rfl rfl)
         (Tropic.Step.pos_one q6) :) :); have q115 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q114) :); have q116 := (Tropic.Step.cmp_link _ q53 _ _ q115 (Tropic.Step.cmp_z _ _ _ _ q32) :);
         have q128 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q114) :); have q132 := (Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q81) :); have q133 := (Tropic.Mag.scaleLB _ _ (Scale.v H) _ _
         (Tropic.spot_intro q6 q40 0 q37 19 rfl rfl) :); have q173 := (Tropic.checked q6 q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))))) 19 rfl rfl :); have q175 := (fun (q2 : ¬AlmostLE (Scale.v G) q3 0) => have q59 := (fun (q58 : ¬Tropic.Cmp q6
         (Scale.v G) q8 q35) => q2 (@Iff.mpr _ _ (@Iff.refl _) q58) :); have q60 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) (Tropic.Step.cmp_z _ _ _ _ q32) :); have q62 := (fun (q52 : ¬Tropic.Cmp q6 q53 q35 q36) =>
         have q56 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q40 4 q36 19 rfl rfl) q52 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 10)) q55 (Tropic.Pack.spot (Nat.pow 19 4)) q56 :);
         (Tropic.Lin.finish q6 q40 false q35 false (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q6 q40 3 q35 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
         (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q57) 0
         (@Tropic.checked q6 q40 _ 19 rfl rfl) q60 :) :); have q65 := (fun (q51 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q35 q34)) => have q63 := (Tropic.Op.maxComp q6 q34 (Tropic.Step.zero q6) q51 :); (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q62) q60 q63 :) :); have q66 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q65) :); have q67 := (Tropic.Lin.ofGood _ _ _ q36 _ _ _ (@Tropic.spot_intro q6 q40 14 _ 19 rfl rfl) q66 :);
         have q76 := (fun (q73 : Tropic.Good q6 true true q36) => have q74 := (Tropic.Step.sign_zero _ q36 (Tropic.Op.maxY q6 q34 (Tropic.Step.zero q6)) q73 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q60 q74 :) :);
         have q78 := (fun (q33 : ¬Tropic.Promo q6 true q36 q9) => have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q40 2 q9 19 rfl rfl) q33 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 2))) q68 (Tropic.Pack.spot (Nat.pow 19 15)) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) q67 _ q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _
         (Tropic.Lin.plus _ _ _ _ _ q48 _ q50) _ q71 :); (Tropic.Lin.finish q6 q40 true q36 true (Tropic.Pack.spot (Nat.pow 19 4)) (@Tropic.spot_intro q6 _ 4 q36 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot
         (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 10)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.spot (Nat.pow 19 15))))) q72 0 (@Tropic.checked q6 q40 _ 19 rfl rfl) q76 :) :); have q79 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q78) :);
         have q80 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q60 :); have q142 := (fun (q88 : ¬Tropic.Good q6 false false q7) => have q107 := (Tropic.Mag.weak _ _ _ q53 _ _
         (Tropic.spot_intro q6 q40 9 q7 19 rfl rfl) _ _ q105 (Tropic.Step.cost_lb q6 q7) q88 (Tropic.Mag.twoMark q6 q7) :); have q136 := (fun (q89 : Tropic.Promo q6 true q36 q9) => have q93 := (Tropic.Step.cmp_link _ q53 _ _
         (Tropic.Step.promo_cmp _ _ _ _ q89) q80 :); have q103 := (fun (q94 : Tropic.Cmp q6 q53 q37 q8) => have q98 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q40 0 q37 19 rfl rfl) _ _
         (Tropic.spot_intro q6 q40 1 q8 19 rfl rfl) q94 q97 (Tropic.Mag.twoMark q6 q7) :); have q99 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q40 0 q37 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q82 _ q98)
         (@Tropic.checked q6 q40 _ 19 rfl rfl) :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q40 1 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q40 3 q35 19 rfl rfl) (Classical.byContradiction q59)
         (Tropic.Step.cmp_z _ _ _ _ q32) q99 :); have q101 := (Tropic.Mag.plus _ _ _ _ q100 _ (@Tropic.Mag.plus q6 q40 q7 _ (@Tropic.Mag.weak q6 q40 q7 q53 q35 _ (Tropic.spot_intro q6 q40 3 q35 19 rfl rfl) q36 _
         (Tropic.spot_intro q6 q40 4 q36 19 rfl rfl) (Classical.byContradiction q62) q60 (Tropic.Mag.twoMark q6 q7)) _ (@Tropic.Mag.weak q6 q40 q7 q53 q36 _ (Tropic.spot_intro q6 q40 4 q36 19 rfl rfl) q9 _
         (Tropic.spot_intro q6 q40 2 q9 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q89) q80 (Tropic.Mag.twoMark q6 q7))) :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q40 2 q9 19 rfl rfl) _ _
         (Tropic.spot_intro q6 q40 1 q8 19 rfl rfl) q32 q93 _ q101 (@Tropic.checked q6 q40 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q102 :) :); have q104 := (Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q6 q40 0 q37 19 rfl rfl) _ _ q91
         (Tropic.Step.cost_ub _ _ q103) q97 (Tropic.Mag.twoMark q6 q7) :); have q123 := (fun (q92 : Tropic.Cmp q6 q53 (Scale.v G) q7) => have q117 := (Tropic.Mag.weak _ _ _ _ _ _ q91 _ _ (Tropic.spot_intro q6 q40 9 q7 19 rfl rfl) q92 q116
         (Tropic.Mag.twoMark q6 q7) :); have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q104 _ q106) _ (Tropic.Mag.plus _ _ _ _ q107 _ q117) :); have q119 := (Tropic.Mag.forceMark _ _ _ _ _
         (Tropic.spot_intro q6 q40 0 q37 19 rfl rfl) _ q118 (@Tropic.checked q6 q40 _ 19 rfl rfl) :); have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q40 1 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q40 3 q35 19 rfl rfl)
         (Classical.byContradiction q59) (Tropic.Step.cmp_z _ _ _ _ q32) q119 :); have q121 := (Tropic.Mag.plus _ _ _ _ q120 _ (@Tropic.Mag.plus q6 q40 q7 _ (@Tropic.Mag.weak q6 q40 q7 q53 q35 _
         (Tropic.spot_intro q6 q40 3 q35 19 rfl rfl) q36 _ (Tropic.spot_intro q6 q40 4 q36 19 rfl rfl) (Classical.byContradiction q62) q60 (Tropic.Mag.twoMark q6 q7)) _ (@Tropic.Mag.weak q6 q40 q7 q53 q36 _
         (Tropic.spot_intro q6 q40 4 q36 19 rfl rfl) q9 _ (Tropic.spot_intro q6 q40 2 q9 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q89) q80 (Tropic.Mag.twoMark q6 q7))) :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q6 q40 2 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q40 1 q8 19 rfl rfl) q32 q93 _ q121 (@Tropic.checked q6 q40 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q122 :) :);
         have q124 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q40 9 q7 19 rfl rfl) q123 :); have q130 := (fun (q90 : ¬Tropic.Promo q6 true (Scale.v G) q38) => have q125 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q6 q40 5 q38 19 rfl rfl) q90 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q124 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q125 :);
         have q127 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q40 _ _ _ (@Tropic.Lin.radd q6 q40 q38 _ (Tropic.spot_intro q6 q40 5 q38 19 rfl rfl) q7 _ (Tropic.spot_intro q6 q40 9 q7 19 rfl rfl) _ _ q91
         (@Tropic.Op.subRow q6 _ q7))) _ q126 :); (Tropic.Lin.finish q6 q40 true (Scale.v G) true (Tropic.Pack.spot (Nat.pow 19 6)) q91 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5))
         (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) q127 0
         (@Tropic.checked q6 q40 _ 19 rfl rfl) q128 :) :); have q131 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q130) :); have q134 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q133) _
         (@Tropic.Mag.plus q6 q40 _ _ (@Tropic.Mag.weak q6 q40 _ q53 q37 _ (Tropic.spot_intro q6 q40 0 q37 19 rfl rfl) _ _ q91 (Tropic.Step.cost_ub _ _ q103) q97 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q40 _ q53 _ _ q91 q38 _
         (Tropic.spot_intro q6 q40 5 q38 19 rfl rfl) q131 q116 (@Tropic.Mag.twoMark q6 _))) :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q40 5 q38 19 rfl rfl) _ _ (Tropic.spot_intro q6 q40 1 q8 19 rfl rfl)
         (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) gh)) (Tropic.Step.cmp_link _ q53 _ _ q131 q116) _ q134 (@Tropic.checked q6 q40 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q135 :) :);
         have q137 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q40 2 q9 19 rfl rfl) q136 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q137 (Tropic.Pack.spot
         (Nat.pow 19 15)) q69 :); have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) q67 _ q138 :); have q140 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q48 _ q50) _ q139 :);
         (Tropic.Lin.finish q6 q40 true q36 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q6 q40 4 q36 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14))
         (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot
         (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 19 2))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 10)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 2))) (Tropic.Pack.spot (Nat.pow 19 15))))) q140 0 (@Tropic.checked q6 q40 _ 19 rfl rfl) q76 :) :); have q143 := (Tropic.Step.of_zero q6 q7 true (Classical.byContradiction q142) :); have q144 := (fun
         (q87 : Tropic.Promo q6 true q8 q7) => Tropic.Step.promo_sign _ _ _ _ q87 q143 :); have q145 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q40 9 q7 19 rfl rfl) q144 :); have q146 := (Tropic.Lin.plus _ _ _ _ _
         (Tropic.Lin.ofZero _ _ true q8 _ q86) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q145 :); have q150 := (fun (q84 : ¬Tropic.Promo q6 true q8 q38) => have q147 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q6 q40 5 q38 19 rfl rfl) q84 :); have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q110 q111) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 5))) q147 :); (Tropic.Lin.finish q6 q40 true q8 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q6 q40 1 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
         (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))
         (Tropic.Lin.plus _ _ _ _ _ q146 _ q148) 1 (@Tropic.checked q6 q40 _ 19 rfl rfl) (Tropic.Step.pos_one q6) :) :); have q151 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q150) :);
         have q152 := (Tropic.Step.cmp_link _ q53 _ _ q151 (Tropic.Step.cmp_z _ _ _ _ q32) :); have q157 := (fun (q155 : Tropic.Cmp q6 q53 (Scale.v G) q7) => Tropic.Step.cmp_link _ _ _ _ q155 q116 (Classical.byContradiction q142) :);
         have q158 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q40 9 q7 19 rfl rfl) q157 :); have q163 := (fun (q154 : ¬Tropic.Promo q6 true (Scale.v G) q38) => have q159 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q6 q40 5 q38 19 rfl rfl) q154 :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q158 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q159 :);
         have q161 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q40 _ _ _ (@Tropic.Lin.radd q6 q40 q38 _ (Tropic.spot_intro q6 q40 5 q38 19 rfl rfl) q7 _ (Tropic.spot_intro q6 q40 9 q7 19 rfl rfl) _ _ q91
         (@Tropic.Op.subRow q6 _ q7))) _ q160 :); (Tropic.Lin.finish q6 q40 true (Scale.v G) true (Tropic.Pack.spot (Nat.pow 19 6)) q91 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5))
         (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) q161 0
         (@Tropic.checked q6 q40 _ 19 rfl rfl) q128 :) :); have q164 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q163) :); have q165 := (Tropic.Mag.weak _ _ _ q53 _ _ q91 _ _
         (Tropic.spot_intro q6 q40 5 q38 19 rfl rfl) q164 q116 (Tropic.Mag.twoMark q6 (Scale.v H)) :); have q168 := (fun (q83 : ¬Tropic.Cmp q6 q53 q37 q8) => have q153 := (Tropic.Mag.weak _ _ _ q53 _ _
         (Tropic.spot_intro q6 q40 0 q37 19 rfl rfl) _ _ q91 (Tropic.Step.cost_ub _ _ q83) q97 (Tropic.Mag.twoMark q6 (Scale.v H)) :); have q166 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q133) _
         (Tropic.Mag.plus _ _ _ _ q153 _ q165) :); have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q40 5 q38 19 rfl rfl) _ _ (Tropic.spot_intro q6 q40 1 q8 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
         (@Scale.res_approx H _) gh)) q152 _ q166 (@Tropic.checked q6 q40 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q167 :) :); have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q40 0 q37 19 rfl rfl) _ _
         (Tropic.spot_intro q6 q40 1 q8 19 rfl rfl) (Classical.byContradiction q168) q97 (Tropic.Mag.twoMark q6 q7) :); have q170 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q40 0 q37 19 rfl rfl) _
         (Tropic.Mag.plus _ _ _ _ q82 _ q169) (@Tropic.checked q6 q40 _ 19 rfl rfl) :); have q171 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q40 1 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q40 3 q35 19 rfl rfl)
         (Classical.byContradiction q59) (Tropic.Step.cmp_z _ _ _ _ q32) q170 :); have q172 := (Tropic.Mag.plus _ _ _ _ q171 _ (@Tropic.Mag.plus q6 q40 q7 _ (@Tropic.Mag.weak q6 q40 q7 q53 q35 _
         (Tropic.spot_intro q6 q40 3 q35 19 rfl rfl) q36 _ (Tropic.spot_intro q6 q40 4 q36 19 rfl rfl) (Classical.byContradiction q62) q60 (Tropic.Mag.twoMark q6 q7)) _ (@Tropic.Mag.weak q6 q40 q7 q53 q36 _
         (Tropic.spot_intro q6 q40 4 q36 19 rfl rfl) q9 _ (Tropic.spot_intro q6 q40 2 q9 19 rfl rfl) q79 q80 (Tropic.Mag.twoMark q6 q7))) :); have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q40 2 q9 19 rfl rfl) _ _
         (Tropic.spot_intro q6 q40 1 q8 19 rfl rfl) q32 (Tropic.Step.cmp_link _ q53 _ _ q79 q80) _ q172 q173 :); (Tropic.Mag.finish _ _ q174 :) :); (Classical.byContradiction q175 :)
       exact q176))
  rw [lf.sum_step] at e
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   let q6 := Scale.R.val (Scale.res H (Scale.v G))
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q8 := f n - f 0
   let q9 := @max (Obj.El (fixed ℝ)) _ (Scale.R.val q8) (@Scale.R.val H 0)
   let q10 := Tropic.Step.zero q4
   let q11 := Tropic.Op.sub q4 q9 q10
   let q12 := Tropic.Step.cost q4 q6
   let q13 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.v G - q6) fun h => q5) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.v G)) (Tropic.fork q4 5
                                      (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v G)) (Tropic.fork q4 6 (fun h => q11) fun h => q10))) (Tropic.fork q4 11 (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => q9) fun h =>
     q12) (Tropic.fork q4 10 (fun h => max (Scale.R.val q8 - 0) 0) fun h => Tropic.Step.cost q4 (Scale.v G))) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => Tropic.Op.sub q4 q9 (Scale.R.val (f n) - Scale.R.val (f 0))) fun h => Scale.R.val
     (f n) - Scale.R.val (f 0)) (Tropic.fork q4 14 (fun h => Scale.R.val q8 - 0) fun h => Tropic.Op.sub q4 (max (Scale.R.val q8 - 0) 0) (Scale.R.val q8 - 0)))) }
   have q14 := Tropic.spot_intro q4 q13 0 (Scale.v G - q6) 17 rfl rfl
   have q15 := Tropic.spot_intro q4 q13 3 (Scale.v G) 17 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q4 q13 2 q6 17 rfl rfl) _ _ q15 (Tropic.Op.subRow q4 (Scale.v G) q6)
   have q17 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q13 4 2 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
   have q18 := Tropic.spot_intro q4 q13 5 (Tropic.Op.sub q4 2 (Scale.v G)) 17 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ q18 _ _ q15 _ _ (Tropic.spot_intro q4 q13 4 2 17 rfl rfl) (Tropic.Op.subRow q4 2 (Scale.v G))
   have q20 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 12 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 13 _ 17 rfl rfl) q9 _ (@Tropic.spot_intro q4 q13 8 q9 17 rfl rfl) (@Tropic.Op.subRow q4 q9 _)) _
     (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q11 _ (Tropic.spot_intro q4 q13 6 q11 17 rfl rfl) q10 _ (@Tropic.spot_intro q4 q13 7 q10 17 rfl rfl) q9 _ (@Tropic.spot_intro q4 q13 8 q9 17 rfl rfl) (@Tropic.Op.subRow q4 q9 q10)))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 14 _ 17 rfl rfl) q10 _ (@Tropic.spot_intro q4 q13 7 q10 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 13 _ 17 rfl rfl)
     (@Tropic.Op.subRow q4 _ q10)) _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 15 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 14 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 10 _ 17 rfl rfl)
     (@Tropic.Op.subRow q4 _ _)))
   have q24 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
   let q27 := Tropic.Step.two q4
   have q28 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q11 _ (Tropic.spot_intro q4 q13 6 q11 17 rfl rfl) q10 _ (@Tropic.spot_intro q4 q13 7 q10 17 rfl rfl) q9 _
     (Tropic.spot_intro q4 q13 8 q9 17 rfl rfl) (@Tropic.Op.subRow q4 q9 q10)))
   have q29 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q4 q13 7 q10 17 rfl rfl) rfl
   have q32 := @RTrop.grow H (Scale.res H (Scale.v G)) 1 (max q8 0)
   have q36 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v H) q5 (Scale.v G - q6)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) gh)
   have q50 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl)
   have q51 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q50)
   have q54 := fun (q52 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q52)
   have q62 := Tropic.spot_intro q4 q13 11 (Tropic.Step.cost q4 (Scale.v G)) 17 rfl rfl
   have q63 := Tropic.Mag.marked _ _ _ _ _ q62 (Tropic.Mag.rootMark q4 (Scale.v G))
   have q65 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v G))) (Tropic.Op.leSub q4 2 (Scale.v G)) (Scale.two_le G)
   have q69 := fun (q64 : ¬Tropic.Promo q4 true q5 (Scale.v G)) => have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q64) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q18 q65) :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q13 _ q5 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)) _ q66 :);
     (Tropic.Lin.finish q4 q13 true q5 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 4)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) q67 1 (@Tropic.checked q4 q13 _ 17 rfl rfl) (Tropic.Step.pos_one q4) :)
   have q70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69)
   have q71 := Tropic.Step.cmp_link _ q27 _ _ q70 (Tropic.Step.cmp_z _ _ _ _ q36)
   have q72 := Tropic.Mag.weak _ _ _ q27 _ _ q15 _ _ q62 (Tropic.Step.cost_lb q4 (Scale.v G)) q71 (Tropic.Mag.twoMark q4 (Scale.v G))
   have q86 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q50)
   have q87 := Tropic.Mag.scaleLB _ _ (Scale.v H) _ _ (Tropic.spot_intro q4 q13 9 q12 17 rfl rfl)
   have q92 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q4 q13 15 _ 17 rfl rfl) (@Tropic.Op.maxX q4 _ q10)
   have q95 := Tropic.Op.maxY q4 (Scale.R.val (f n) - Scale.R.val (f 0)) q10
   have q109 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) (f n) (f 0)) => have q34 := (fun (q33 : ¬Grow (Scale.res H (Scale.v G)) 1 (max q8 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q35 := (@Iff.mp _
     (Tropic.Cmp q4 q6 q5 q9) q32 (Classical.byContradiction q34) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ q35 (Tropic.Step.cmp_z _ _ _ _ q36) :); have q39 := (fun (q26 : ¬Tropic.Cmp q4 q27 q9 q11) =>
     have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 6 q11 17 rfl rfl) q26 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 7)) q29 (Tropic.Pack.spot (Nat.pow 17 6)) q30 :);
     (Tropic.Lin.finish q4 q13 false q9 false (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro q4 q13 8 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6))
     (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 0
     (@Tropic.checked q4 q13 _ 17 rfl rfl) q37 :) :); have q42 := (fun (q25 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q9 (Scale.R.val (f n) - Scale.R.val (f 0)))) => have q40 := (Tropic.Op.maxComp q4 (Scale.R.val (f n) - Scale.R.val
     (f 0)) q10 q25 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q37 q40 :) :); have q43 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q42) :); have q44 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
     (@Tropic.spot_intro q4 q13 12 _ 17 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))) q44 :); have q97 := (fun (q94 : Tropic.Good q4 true true q11) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q37 (Tropic.Step.sign_zero _ q11 q95 q94) :); have q99 := (fun (q21 : Tropic.Promo q4 true q5 q6) => have q73 := (Tropic.Step.cmp_link _ q27 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q21) (Tropic.Step.cmp_z _ _ _ _ q36) :); have q90 := (fun (q46 : Tropic.Promo q4 true q11 (max (Scale.R.val q8 - 0) 0)) => have q60 := (fun (q49 : Tropic.Cmp q4 q27 q12 q5) =>
     have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 9 q12 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) q49 q54 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q56 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q4 q13 9 q12 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q51 _ q55) (@Tropic.checked q4 q13 _ 17 rfl rfl) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) _ _
     (Tropic.spot_intro q4 q13 8 q9 17 rfl rfl) q35 (Tropic.Step.cmp_z _ _ _ _ q36) q56 :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.weak q4 q13 _ q27 q9 _
     (Tropic.spot_intro q4 q13 8 q9 17 rfl rfl) q11 _ (Tropic.spot_intro q4 q13 6 q11 17 rfl rfl) (Classical.byContradiction q39) q37 (Tropic.Mag.twoMark q4 (Scale.v G))) _ (@Tropic.Mag.weak q4 q13 _ q27 q11 _
     (Tropic.spot_intro q4 q13 6 q11 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 10 _ 17 rfl rfl) (@Tropic.Step.promo_cmp q4 q11 _ _ q46) (@Tropic.Step.cmp_link q4 q27 q9 q11 (Classical.byContradiction q39) q37) (Tropic.Mag.twoMark q4
     (Scale.v G)))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q13 10 _ 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) (@Tropic.Step.cmp_link q4 q27 q11 _
     (@Tropic.Step.promo_cmp q4 q11 _ _ q46) (@Tropic.Step.cmp_link q4 q27 q9 q11 (Classical.byContradiction q39) q37)) _ q58 (@Tropic.checked q4 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :);
     have q61 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q13 9 q12 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q6 17 rfl rfl) (Tropic.Step.cost_ub _ _ q60) q54 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q80 := (fun
     (q48 : Tropic.Cmp q4 q27 q6 (Scale.v G)) => have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 2 q6 17 rfl rfl) _ _ q15 q48 q73 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q75 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q61 _ q63) _ (Tropic.Mag.plus _ _ _ _ q72 _ q74) :); have q76 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q13 9 q12 17 rfl rfl) _ q75 (@Tropic.checked q4 q13 _ 17 rfl rfl) :);
     have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 8 q9 17 rfl rfl) q35 (Tropic.Step.cmp_z _ _ _ _ q36) q76 :); have q78 := (Tropic.Mag.plus _ _ _ _ q77 _
     (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.weak q4 q13 _ q27 q9 _ (Tropic.spot_intro q4 q13 8 q9 17 rfl rfl) q11 _ (Tropic.spot_intro q4 q13 6 q11 17 rfl rfl) (Classical.byContradiction q39) q37 (Tropic.Mag.twoMark q4 (Scale.v G))) _
     (@Tropic.Mag.weak q4 q13 _ q27 q11 _ (Tropic.spot_intro q4 q13 6 q11 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 10 _ 17 rfl rfl) (@Tropic.Step.promo_cmp q4 q11 _ _ q46) (@Tropic.Step.cmp_link q4 q27 q9 q11
     (Classical.byContradiction q39) q37) (Tropic.Mag.twoMark q4 (Scale.v G)))) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q13 10 _ 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) e) (@Tropic.Step.cmp_link q4 q27 q11 _ (@Tropic.Step.promo_cmp q4 q11 _ _ q46) (@Tropic.Step.cmp_link q4 q27 q9 q11 (Classical.byContradiction q39) q37)) _ q78 (@Tropic.checked q4 q13 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q79 :) :); have q84 := (fun (q47 : ¬Tropic.Promo q4 false q6 (Scale.v G - q6)) => have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q80) (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q47) :); have q82 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q13 _ q6 _
     (@Tropic.Lin.rzNeg q4 q13 _ q16)) _ q81 :); (Tropic.Lin.finish q4 q13 true q6 true (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q4 q13 2 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.spot
     (Nat.pow 17 0)))) q82 0 (@Tropic.checked q4 q13 _ 17 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q21) :) :); have q85 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84) :); have q88 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q86 _ q87) _ (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.weak q4 q13 _ q27 q12 _ (Tropic.spot_intro q4 q13 9 q12 17 rfl rfl) q6 _ (Tropic.spot_intro q4 q13 2 q6 17 rfl rfl) (Tropic.Step.cost_ub _ _ q60) q54
     (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q13 _ q27 q6 _ (Tropic.spot_intro q4 q13 2 q6 17 rfl rfl) _ _ q14 q85 q73 (@Tropic.Mag.twoMark q4 _))) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _
     (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) q36 (Tropic.Step.cmp_link _ q27 _ _ q85 q73) _ q88 (@Tropic.checked q4 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q4 q13 10 _ 17 rfl rfl) q90 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) q91 (Tropic.Pack.spot (Nat.pow 17 15)) q92 :); (Tropic.Lin.finish q4 q13 true q11 true
     (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro q4 q13 6 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12))
     (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 15)) (Tropic.Pack.spot (Nat.pow 17 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.spot (Nat.pow 17 15)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q93) 0 (@Tropic.checked q4 q13 _ 17 rfl rfl) q97 :) :);
     have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 2 q6 17 rfl rfl) q99 :); have q101 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 2))) q100 :); have q104 := (fun (q2 : ¬Tropic.Promo q4 true q5 (Scale.v G - q6)) => have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q18 q65) :); (Tropic.Lin.finish q4 q13 true q5 true (Tropic.Pack.spot (Nat.pow 17 1)) (@Tropic.spot_intro q4 _ 1 q5 17 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
     (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 5))))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q102) 1 (@Tropic.checked q4 q13 _ 17 rfl rfl) (Tropic.Step.pos_one q4) :) :); have q105 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q104) :);
     have q106 := (Tropic.Step.cmp_link _ q27 _ _ q105 (Tropic.Step.cmp_z _ _ _ _ q36) :); have q107 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) _ _ q14 q105 (Tropic.Step.cmp_z _ _ _ _ q36)
     (Tropic.Mag.twoMark q4 (Scale.v H)) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx H _) gh)) q106 _ q107 (@Tropic.checked q4 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q108 :)
   exact Classical.byContradiction q109)

theorem descendZ (gh : G ≤ H) {n : ℤˢ} (mn : FitsZ G n)
    (f : ℤˢ → H.R) (h : ∀ i, 0 ≤ i → i < n → f (i+1) ≤ₐ[H.res G.v] f i)
    (lf : Legal f) :
    f n ≤ₐ[H.res G.v] f 0 := by
  have p := mn.nn
  obtain ⟨j,rfl⟩ : ∃ j : ℕˢ, n = j := by
    (suffices q0 : ∀ {x10 : ℤ}, (@LE.le ℤ _ (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) x10) → ∃ j, x10 = Nat.cast j from (by
        set_option backward.isDefEq.respectTransparency false in
        have q23 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℤ 0) :); have q21 := (fun
          (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q20 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q7.run i)) => have q16 := (fun (q9 : Obj.El (fixed ℕ)) (q10 : Reidx q7.stage) (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q10.stage q9 q11) =>
          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ q11 (@Transfer.Prog.models_empty q10.stage) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q9) _ q13 :);
          (Transfer.tr_eq _ _ _ (hnatCast q9) _ _ (Rep.reidx (Rep.reidx q3 q7) q10) q14 :) :); have q17 := (@Transfer.tr_ex q7.stage (fixed ℕ) (fun i => ℕ) (fun j => n = hnatCast j) (fun i j => q2 (q7.run i) = Nat.cast j)
          (@Transfer.tr_std q7.stage Type ℕ) q16 :); have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q8 q18)) :); (Transfer.doneBase q7.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ p _ q6 q20 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q21 :)
        exact Transfer.doneClose _ _ q23); clear n mn h p; intro n p); exact ⟨n.toNat,by omega⟩
  have e := descendNat (lf := by exact fun I => plot_fun fun J r x a => Plot.app (lf J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
    (legal_auto Transfer.Prog.empty J) ‹Plot x›))) gh (show G.Mod j by simpa using mn.mod)
    (fun i => f i) (by
      intro i hi; push_cast; exact h _ (by (suffices q0 : ∀ (x12 : ℕ), @LE.le ℤ _ (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) (@Nat.cast ℤ Int.instSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast x12) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q5 := @hnatCast._proof_1 ℤ Int.instSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast i
                                               have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℤ 0) :);
                                                 have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                 have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast i) _ (fun i => Nat.cast (q2 i)) q4 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q6) :);
                                                 have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0 (q2 q9)) :);
                                                 (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                                               exact Transfer.doneClose _ _ q13); clear i hi; intro i); omega) (by exact_mod_cast hi))
  simpa using e

end OAI.NumberTheory.RankCircuits.XTR
