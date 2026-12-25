-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Merge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {v} {N m n : ℤˢ} (cap : FitsZ G N) (mx : FitsZ G m)
variable {x y : ℤˢ → V.Sector}
variable (hx : v.Ready m x) (hy : v.Ready n y)
variable (pn : 0 ≤ n) (size : m+n ≤ N)
include hx hy pn size

private theorem bill_weave {j} (l : 0 ≤ j) (jm : j < m) :
    v.bill cap (v.weave mx x y (j+1)) (j+1+n) ≤ₐ[H.res G.v]
      v.bill cap (v.weave mx x y j) (j+n) + v.toll (x (j+1)) := by
  have lx : Legal x := hx.leg; have ly : Legal y := hy.leg
  let a := v.weave mx x y j
  let b := v.weave mx x y (j+1)
  have la : Legal a := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_weave v I) (legal_auto m I)) (plot_proof fun i => mx)) (lx I)) (ly I)) (legal_auto j I)
  have lb : Legal b := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_weave v I) (legal_auto m I)) (plot_proof fun i => mx)) (lx I)) (ly I)) (legal_auto (j + 1) I)
  let c k := x (j+1) ⊓ y (k-(j+1))
  have lc : Legal c := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Sector.legal_inf J) (legal_auto V J)) (legal_auto (x (j + 1)) J)) (Plot.app (ly J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ)
    (fun ρ => ℤ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) ‹Plot x_1›) (legal_auto (j + 1) J))))
  let k := j+1+n
  have succ : j+1 ≤ m := by (suffices q0 : ∀ {x34 : ℤ}, ∀ {x35 : ℤ}, (x34 < x35) → @LE.le ℤ _ (@HAdd.hAdd ℤ ℤ ℤ _ x34 (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1)) x35 from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ j _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 m q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ m _ q4 q6 q5 :);
                                  have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q19 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                                  have q11 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ j _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                  ℤ) (fixed ℤ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℤ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd j 1) _ q12 :);
                                  have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (j + 1) _ (fun i => q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                  (fixed ℤ) _ m _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun
                                  (q17 : ShelfModel.Sample) => q0 (q10 q17)) :); (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.dischargeProof _ _ _ jm _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                  (@Transfer.tr_std q1 Type ℤ) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q22 :)
                                exact Transfer.doneClose _ _ q24); clear m mx hx size bill_weave j l jm a b la lb c lc k; intro j m jm); omega
  have sk : k ≤ N := by unfold k; linarith
  have mk := cap.subsize (show 0 ≤ k by unfold k; linarith) sk
  have e := descendZ (lf := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Plot.app (Plot.app (legal_bill v J) (legal_auto N J)) (plot_proof
                                 fun i => cap)) (lb J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_bill v J) (legal_auto N J)) (plot_proof fun i => cap)) (la J)) ‹Plot x›))) (Plot.app (legal_toll v J) (Plot.app (lc J)
    (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ)
    (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto 1 J)))))) v.fine mk
    (fun t => v.bill cap b t - v.bill cap a t + v.toll (c (t+1))) (by
      intro t p g
      rw [v.bill_step cap lb p (g.trans_le sk),v.bill_step cap la p (g.trans_le sk)]
      obtain ⟨u,r⟩ := weave_step mx hx hy l succ (t+1)
      change a (t+1) ⊔ c (t+1) = b (t+1) at u
      change a (t+1) ⊓ c (t+1) = c (t+1+1) at r
      rw [←u,←r]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := a (t + 1)
       let q3 := c (t + 1)
       let q4 := toll v (q2 ⊔ q3)
       let q5 := toll v (q2 ⊓ q3)
       let q6 := bill v cap b t + q4 - (bill v cap a t + toll v q2) + q5
       let q7 := bill v cap b t - bill v cap a t + toll v q3
       have q9 := @Scale.instIsStrictOrderedRingR H
       let q10 : Tropic.Kit := { K := Scale.R H, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }
       let q11 := q6 - q7
       let q12 := max q11 0
       let q13 := Tropic.Op.sub q10 q12 (Tropic.Step.zero q10)
       let q14 : (Tropic.Basis q10) := { base := 45, env := Tropic.fork q10 10 (Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => max (q5 + q4 - (toll v q2 + toll v q3)) 0) fun h => Tropic.Step.one q10) (Tropic.fork q10 2
                                           (fun h => q12) (Tropic.fork q10 3 (fun h => q13) fun h => bill v cap b t))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q4) (Tropic.fork q10 6 (fun h => bill v cap b t + q4) fun h =>
                                           bill v cap a t)) (Tropic.fork q10 8 (fun h => toll v q2) (Tropic.fork q10 9 (fun h => bill v cap a t + toll v q2) fun h => bill v cap b t + q4 - (bill v cap a t + toll v q2))))) (Tropic.fork q10 16
         (Tropic.fork q10 13 (Tropic.fork q10 11 (fun h => q5) (Tropic.fork q10 12 (fun h => q6) fun h => bill v cap b t - bill v cap a t)) (Tropic.fork q10 14 (fun h => toll v q3) (Tropic.fork q10 15 (fun h => q7) fun h => q11)))
         (Tropic.fork q10 19 (Tropic.fork q10 17 (fun h => Tropic.Op.sub q10 q12 q11) (Tropic.fork q10 18 (fun h => Tropic.Step.zero q10) fun h => q5 + q4)) (Tropic.fork q10 20 (fun h => toll v q2 + toll v q3) (Tropic.fork q10 21 (fun h =>
         q5 + q4 - (toll v q2 + toll v q3)) fun h => Tropic.Op.sub q10 (max (q5 + q4 - (toll v q2 + toll v q3)) 0) (q5 + q4 - (toll v q2 + toll v q3)))))) }
       have q15 := Tropic.spot_intro q10 q14 7 (bill v cap a t) 45 rfl rfl
       have q16 := Tropic.spot_intro q10 q14 8 (toll v q2) 45 rfl rfl
       have q17 := Tropic.spot_intro q10 q14 9 (bill v cap a t + toll v q2) 45 rfl rfl
       have q18 := @Eq.refl (Scale.R H) (bill v cap a t + toll v q2)
       have q19 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q18)
       have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 10 _ 45 rfl rfl) _ _ q17 _ _ (@Tropic.spot_intro q10 q14 6 _ 45 rfl rfl) (@Tropic.Op.subRow q10 _ _))
       have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 4 _ 45 rfl rfl) q4 _ (@Tropic.spot_intro q10 _ 5 q4 45 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 6 _ 45 rfl rfl) rfl) _
         (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
       have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 13 _ 45 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q10 q14 4 _ 45 rfl rfl) (@Tropic.Op.subRow q10 _ _)) _ (@Tropic.Lin.rzNeg q10 q14 _
         (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 13 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 14 _ 45 rfl rfl) q7 _ (@Tropic.spot_intro q10 q14 15 q7 45 rfl rfl) rfl))
       have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 10 _ 45 rfl rfl) q5 _ (@Tropic.spot_intro q10 q14 11 q5 45 rfl rfl) q6 _ (@Tropic.spot_intro q10 q14 12 q6 45 rfl rfl) rfl) _ q22
       have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 17 _ 45 rfl rfl) q11 _ (@Tropic.spot_intro q10 q14 16 q11 45 rfl rfl) q12 _ (@Tropic.spot_intro q10 q14 2 q12 45 rfl rfl)
         (@Tropic.Op.subRow q10 q12 q11)) _ (@Tropic.Lin.rzNeg q10 q14 _ (@Tropic.Lin.radd q10 q14 q13 _ (@Tropic.spot_intro q10 q14 3 q13 45 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 18 _ 45 rfl rfl) q12 _
         (@Tropic.spot_intro q10 q14 2 q12 45 rfl rfl) (@Tropic.Op.subRow q10 q12 _)))
       have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q14 _ (@Tropic.Lin.radd q10 q14 q11 _ (@Tropic.spot_intro q10 q14 16 q11 45 rfl rfl) q7 _ (@Tropic.spot_intro q10 q14 15 q7 45 rfl rfl) q6 _
         (@Tropic.spot_intro q10 q14 12 q6 45 rfl rfl) (@Tropic.Op.subRow q10 q6 q7))) _ q24
       have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q14 _ (@Tropic.Lin.radd q10 q14 q5 _ (@Tropic.spot_intro q10 q14 11 q5 45 rfl rfl) q4 _ (@Tropic.spot_intro q10 q14 5 q4 45 rfl rfl) _ _
         (@Tropic.spot_intro q10 q14 19 _ 45 rfl rfl) rfl)) _ (@Tropic.Lin.radd q10 q14 _ _ q16 _ _ (@Tropic.spot_intro q10 q14 14 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 20 _ 45 rfl rfl) rfl)
       have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 21 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 20 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 19 _ 45 rfl rfl)
         (@Tropic.Op.subRow q10 _ _)) _ (@Tropic.Lin.rzNeg q10 q14 _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 22 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 21 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 0 _ 45 rfl rfl)
         (@Tropic.Op.subRow q10 _ _)))
       have q28 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
       have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23) _ q28
       have q30 := Tropic.spot_intro q10 q14 18 (Tropic.Step.zero q10) 45 rfl rfl
       have q31 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R H) (Tropic.Step.zero q10))
       have q32 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q29) (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q30 q31)
       let q35 := Tropic.Step.two q10
       have q36 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q10 q14 _ (@Tropic.Lin.radd q10 q14 q13 _ (@Tropic.spot_intro q10 q14 3 q13 45 rfl rfl) _ _ q30 q12 _ (Tropic.spot_intro q10 q14 2 q12 45 rfl rfl)
         (@Tropic.Op.subRow q10 q12 _)))
       have q37 := Tropic.Lin.ofGood _ _ false q12 false _ _ q30 rfl
       have q51 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q10 q14 22 _ 45 rfl rfl) (@Tropic.Op.maxX q10 _ _)
       have q62 := Tropic.spot_intro q10 q14 1 (Tropic.Step.one q10) 45 rfl rfl
       have q63 := Tropic.Mag.rootMark q10 (Scale.res H (Scale.v G))
       have q66 := Tropic.spot_intro q10 q14 0 (max (q5 + q4 - (toll v q2 + toll v q3)) 0) 45 rfl rfl
       have q67 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.res H (Scale.v G)) (Tropic.Step.one q10) (max (q5 + q4 - (toll v q2 + toll v q3)) 0)) (@Iff.refl _) (@toll_comp G H D κ C κ₂ E V O v q2 q3)
       have q68 := Tropic.checked q10 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))))) 45 rfl rfl
       have q70 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) q6 q7) => have q41 := (fun (q40 : ¬Tropic.Cmp q10 (Scale.res H (Scale.v G)) (Tropic.Step.one q10) q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q40) :);
         have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) (@Tropic.Step.cmp_z q10 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@toll_comp G H D κ C κ₂ E V O v q2 q3))) :); have q44 := (fun
         (q34 : ¬Tropic.Cmp q10 q35 q12 q13) => have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q14 3 q13 45 rfl rfl) q34 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 18)) q37
         (Tropic.Pack.spot (Nat.pow 45 3)) q38 :); (Tropic.Lin.finish q10 q14 false q12 false (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.spot_intro q10 q14 2 q12 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 3))))
         (Tropic.Lin.plus _ _ _ _ _ q36 _ q39) 0 (@Tropic.checked q10 q14 _ 45 rfl rfl) q42 :) :); have q47 := (fun (q33 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q12 q11)) => have q45 := (Tropic.Op.maxComp q10 q11
         (Tropic.Step.zero q10) q33 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q42 q45 :) :); have q48 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q47) :);
         have q49 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q10 q14 17 _ 45 rfl rfl) q48 :); have q57 := (fun (q54 : Tropic.Good q10 true true q13) => have q55 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q10 q11
         (Tropic.Step.zero q10)) q54 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q42 q55 :) :); have q59 := (fun (q8 : ¬Tropic.Promo q10 true q13 (max (q5 + q4 - (toll v q2 + toll v q3)) 0)) =>
         have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q10 q14 0 _ 45 rfl rfl) q8 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) q50 (Tropic.Pack.spot
         (Nat.pow 45 22)) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q49 _ q52 :); (Tropic.Lin.finish q10 q14 true q13 true (Tropic.Pack.spot (Nat.pow 45 3))
         (@Tropic.spot_intro q10 _ 3 q13 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot
         (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 45 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))))))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13))
         (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16))
         (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.Pack.spot (Nat.pow 45 16)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 45 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 45 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))))))))) (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q53) 0 (@Tropic.checked q10 q14 _ 45 rfl rfl) q57 :) :);
         have q60 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59) :); have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q42 :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ q62 _ _
         (Tropic.spot_intro q10 q14 2 q12 45 rfl rfl) (Classical.byContradiction q41) (@Tropic.Step.cmp_z q10 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@toll_comp G H D κ C κ₂ E V O v q2 q3))) q63 :); have q65 := (Tropic.Mag.plus _ _ _ _ q64 _
         (@Tropic.Mag.plus q10 q14 _ _ (@Tropic.Mag.weak q10 q14 _ q35 q12 _ (Tropic.spot_intro q10 q14 2 q12 45 rfl rfl) q13 _ (Tropic.spot_intro q10 q14 3 q13 45 rfl rfl) (Classical.byContradiction q44) q42 (@Tropic.Mag.twoMark q10 _)) _
         (@Tropic.Mag.weak q10 q14 _ q35 q13 _ (Tropic.spot_intro q10 q14 3 q13 45 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 0 _ 45 rfl rfl) q60 q61 (@Tropic.Mag.twoMark q10 _))) :);
         have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ q66 _ _ q62 q67 (Tropic.Step.cmp_link _ q35 _ _ q60 q61) _ q65 q68 :); (Tropic.Mag.finish _ _ q69 :)
       exact Classical.byContradiction q70))
  have c0 : c (0+1) = x (j+1) := by
    unfold c; rw [hy.below (by linarith),inf_eq_left.mpr (hx.upper _)]
  rw [c0,v.bill_zero cap lb,v.bill_zero cap la] at e
  have tail : v.bill cap a k = v.bill cap a (j+n) + v.toll v.south := by
    have s : j+n < N := by linarith
    have ra : v.Ready (j+n) a := ready_weave mx hx hy l jm.le
    rw [show k = j+n+1 by unfold k; ring,v.bill_step cap la (add_nonneg l pn) s,
      ra.above (by linarith)]
  rw [tail] at e
  change v.bill cap b k ≤ₐ[_] v.bill cap a _ + _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := bill v cap a (j + n) + toll v (x (j + 1))
   have q4 := @Scale.instIsStrictOrderedRingR H
   let q5 : Tropic.Kit := { K := Scale.R H, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := bill v cap b k - q2
   let q7 := max q6 0
   let q8 := Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)
   let q9 : (Tropic.Basis q5) := { base := 47, env := Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => max (toll v v.south - 0) 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q7)
                                     (Tropic.fork q5 3 (fun h => q8) fun h => bill v cap a (j + n)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => toll v (x (j + 1))) (Tropic.fork q5 6 (fun h => q2) fun h => q6)) (Tropic.fork q5 8
                                     (fun h => bill v cap b k) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q7 q6) fun h => Tropic.Step.zero q5)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => toll v v.south)
     (Tropic.fork q5 12 (fun h => bill v cap a (j + n) + toll v v.south) fun h => bill v cap b k - (bill v cap a (j + n) + toll v v.south))) (Tropic.fork q5 14 (fun h => toll v (c (k + 1))) (Tropic.fork q5 15 (fun h =>
     bill v cap b k - (bill v cap a (j + n) + toll v v.south) + toll v (c (k + 1))) fun h => 0 - 0))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => 0 - 0 + toll v (x (j + 1))) (Tropic.fork q5 18 (fun h => bill v cap b k - (bill v cap a
     (j + n) + toll v v.south) + toll v (c (k + 1)) - (0 - 0 + toll v (x (j + 1)))) fun h => Tropic.Op.sub q5 (max (bill v cap b k - (bill v cap a (j + n) + toll v v.south) + toll v (c (k + 1)) - (0 - 0 + toll v (x (j + 1)))) 0)
     (bill v cap b k - (bill v cap a (j + n) + toll v v.south) + toll v (c (k + 1)) - (0 - 0 + toll v (x (j + 1)))))) (Tropic.fork q5 20 (fun h => max (bill v cap b k - (bill v cap a (j + n) + toll v v.south) + toll v (c
     (k + 1)) - (0 - 0 + toll v (x (j + 1)))) 0) (Tropic.fork q5 21 (fun h => toll v v.south - 0) fun h => Tropic.Op.sub q5 (max (toll v v.south - 0) 0) (toll v v.south - 0))))) }
   have q10 := Tropic.spot_intro q5 q9 8 (bill v cap b k) 47 rfl rfl
   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 7 q6 47 rfl rfl) _ _ (Tropic.spot_intro q5 q9 6 q2 47 rfl rfl) _ _ q10 (Tropic.Op.subRow q5 (bill v cap b k) q2)
   have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q9 9 _ 47 rfl rfl) _ _ (Tropic.spot_intro q5 q9 7 q6 47 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q7 47 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
   have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
   have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 47 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 6 q2 47 rfl rfl) rfl)) _ q13
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (@Tropic.spot_intro q5 q9 3 q8 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 10 _ 47 rfl rfl) q7 _ (Tropic.spot_intro q5 q9 2 q7 47 rfl rfl)
     (@Tropic.Op.subRow q5 q7 _))) _ (@Tropic.Lin.rzPlus q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 4 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 11 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 12 _ 47 rfl rfl) rfl) _
     (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 13 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 12 _ 47 rfl rfl) _ _ q10 (@Tropic.Op.subRow q5 _ _)))
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 16 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 10 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 10 _ 47 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 16 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 5 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 17 _ 47 rfl rfl) rfl)
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 13 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 14 _ 47 rfl rfl) _ _
     (@Tropic.spot_intro q5 q9 15 _ 47 rfl rfl) rfl)) _ q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 18 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 17 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 15 _ 47 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
     (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 19 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 18 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 20 _ 47 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 21 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 10 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 11 _ 47 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
     (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 22 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 21 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 0 _ 47 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q20 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15) _ q20
   let q24 := Tropic.Step.two q5
   have q25 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (@Tropic.spot_intro q5 q9 3 q8 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 10 _ 47 rfl rfl) q7 _ (Tropic.spot_intro q5 q9 2 q7 47 rfl rfl)
     (@Tropic.Op.subRow q5 q7 _)))
   have q26 := Tropic.spot_intro q5 q9 10 (Tropic.Step.zero q5) 47 rfl rfl
   have q28 := Tropic.Lin.ofGood _ _ false q7 false _ _ q26 rfl
   have q32 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.res H (Scale.v G)) (Tropic.Step.one q5) (max (toll v v.south - 0) 0)) (@Iff.refl _) (toll_tight _ (@tight_south G H D κ C κ₂ E V O v))
   have q41 := Tropic.spot_intro q5 q9 14 (toll v (c (k + 1))) 47 rfl rfl
   have q42 := Tropic.Lin.ofGood _ _ true q8 false _ _ q41 (@toll_nonneg G H D κ C κ₂ E V O v (c (k + 1)))
   have q46 := Tropic.spot_intro q5 q9 1 (Tropic.Step.one q5) 47 rfl rfl
   have q52 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q9 19 _ 47 rfl rfl) (@Tropic.Op.maxX q5 _ _)
   have q55 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q9 22 _ 47 rfl rfl) (@Tropic.Op.maxX q5 _ _)
   have q67 := Tropic.spot_intro q5 q9 0 (max (toll v v.south - 0) 0) 47 rfl rfl
   have q68 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))))))) 47 rfl rfl
   have q70 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) (bill v cap b k) q2) => have q31 := (fun (q30 : ¬Tropic.Cmp q5 (Scale.res H (Scale.v G)) (Tropic.Step.one q5) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :);
     have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) :); have q35 := (fun (q23 : ¬Tropic.Cmp q5 q24 q7 q8) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q9 3 q8 47 rfl rfl) q23 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 10)) q28 (Tropic.Pack.spot (Nat.pow 47 3)) q27 :); (Tropic.Lin.finish q5 q9 false q7 false (Tropic.Pack.spot
     (Nat.pow 47 2)) (Tropic.spot_intro q5 q9 2 q7 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.Pack.spot (Nat.pow 47 3)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q29) 0 (@Tropic.checked q5 q9 _ 47 rfl rfl) q33 :) :); have q38 := (fun
     (q22 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => have q36 := (Tropic.Op.maxComp q5 q6 (Tropic.Step.zero q5) q22 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 q36 :) :);
     have q39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q38) :); have q40 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q5 q9 9 _ 47 rfl rfl) q39 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 9))) q40 (Tropic.Pack.spot (Nat.pow 47 14)) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q21) _ q43 :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q46 _ _
     (Tropic.spot_intro q5 q9 2 q7 47 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.rootMark q5 (Scale.res H (Scale.v G))) :); have q50 := (fun (q45 : Tropic.Promo q5 true q8 (max
     (bill v cap b k - (bill v cap a (j + n) + toll v v.south) + toll v (c (k + 1)) - (0 - 0 + toll v (x (j + 1)))) 0)) => have q48 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.plus q5 q9 _ _ (@Tropic.Mag.weak q5 q9 _ q24 q7 _
     (Tropic.spot_intro q5 q9 2 q7 47 rfl rfl) q8 _ (Tropic.spot_intro q5 q9 3 q8 47 rfl rfl) (Classical.byContradiction q35) q33 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q9 _ q24 q8 _ (Tropic.spot_intro q5 q9 3 q8 47 rfl rfl) _ _
     (@Tropic.spot_intro q5 q9 20 _ 47 rfl rfl) (@Tropic.Step.promo_cmp q5 q8 _ _ q45) (@Tropic.Step.cmp_link q5 q24 q7 q8 (Classical.byContradiction q35) q33) (@Tropic.Mag.twoMark q5 _))) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 q9 20 _ 47 rfl rfl) _ _ q46 (@Iff.mp _ _ (@Iff.refl _) e) (@Tropic.Step.cmp_link q5 q24 q8 _ (@Tropic.Step.promo_cmp q5 q8 _ _ q45) (@Tropic.Step.cmp_link q5 q24 q7 q8 (Classical.byContradiction q35) q33)) _ q48
     (@Tropic.checked q5 q9 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q9 20 _ 47 rfl rfl) q50 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 20))) q51 (Tropic.Pack.spot (Nat.pow 47 19)) q52 :); have q61 := (fun (q58 : Tropic.Good q5 true true q8) => have q59 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q5 q6 (Tropic.Step.zero q5)) q58 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 q59 :) :); have q63 := (fun (q3 : ¬Tropic.Promo q5 true q8 (max (toll v v.south - 0) 0)) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q5 q9 0 _ 47 rfl rfl) q3 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) q54 (Tropic.Pack.spot (Nat.pow 47 22)) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ q44 _
     (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) :); (Tropic.Lin.finish q5 q9 true q8 true (Tropic.Pack.spot (Nat.pow 47 3)) (@Tropic.spot_intro q5 _ 3 q8 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot (Nat.pow 47 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 9))
     (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 47 16)) (Tropic.Pack.spot (Nat.pow 47 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 16)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 17))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 19)) (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.spot (Nat.pow 47 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 47 22)) (Tropic.Pack.spot (Nat.pow 47 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 9))) (Tropic.Pack.spot (Nat.pow 47 14))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20))) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) (Tropic.Pack.spot
     (Nat.pow 47 22))))) q57 0 (@Tropic.checked q5 q9 _ 47 rfl rfl) q61 :) :); have q64 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63) :); have q65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 :);
     have q66 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.plus q5 q9 _ _ (@Tropic.Mag.weak q5 q9 _ q24 q7 _ (Tropic.spot_intro q5 q9 2 q7 47 rfl rfl) q8 _ (Tropic.spot_intro q5 q9 3 q8 47 rfl rfl) (Classical.byContradiction q35) q33
     (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q9 _ q24 q8 _ (Tropic.spot_intro q5 q9 3 q8 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 0 _ 47 rfl rfl) q64 q65 (@Tropic.Mag.twoMark q5 _))) :);
     have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ q46 q32 (Tropic.Step.cmp_link _ q24 _ _ q64 q65) _ q66 q68 :); (Tropic.Mag.finish _ _ q69 :)
   exact Classical.byContradiction q70)

theorem bill_merge :
    v.bill cap (v.merge mx x y) (m+n) ≤ₐ[H.res G.v] v.bill cap x m + v.bill cap y n := by
  have lx : Legal x := hx.leg; have ly : Legal y := hy.leg
  have e := descendZ (lf := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Plot.app (Plot.app (legal_bill v J) (legal_auto N J)) (plot_proof fun i => cap)) (Plot.app (Plot.app
                                 (Plot.app (Plot.app (Plot.app (legal_weave v J) (legal_auto m J)) (plot_proof fun i => mx)) (lx J)) (ly J)) ‹Plot x_1›)) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ =>
                                 ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) ‹Plot x_1›) (legal_auto n J))))) (Plot.app
    (Plot.app (Plot.app (Plot.app (legal_bill v J) (legal_auto N J)) (plot_proof fun i => cap)) (lx J)) ‹Plot x_1›)) v.fine mx
    (fun j => v.bill cap (v.weave mx x y j) (j+n) - v.bill cap x j) (by
      intro j lo hi
      rw [v.bill_step cap lx lo (by linarith)]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := j + 1
       let q3 := bill v cap (weave v mx x y q2) (q2 + n)
       let q4 := q3 - (bill v cap x j + toll v (x q2))
       let q5 := bill v cap (weave v mx x y j) (j + n)
       let q6 := q5 - bill v cap x j
       have q8 := @Scale.instIsStrictOrderedRingR H
       let q9 : Tropic.Kit := { K := Scale.R H, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q8 }
       let q10 := q4 - q6
       let q11 := max q10 0
       let q12 := Tropic.Op.sub q9 q11 (Tropic.Step.zero q9)
       let q13 : (Tropic.Basis q9) := { base := 33, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => max (q3 - (q5 + toll v (x q2))) 0) fun h => Tropic.Step.one q9) (Tropic.fork q9 2 (fun h => q11)
                                          fun h => q12)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => bill v cap x j) fun h => toll v (x q2)) (Tropic.fork q9 6 (fun h => bill v cap x j + toll v (x q2)) fun h => q4))) (Tropic.fork q9 11
         (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q3) fun h => q6) (Tropic.fork q9 10 (fun h => q5) fun h => q10)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => Tropic.Op.sub q9 q11 q10) fun h => Tropic.Step.zero q9)
         (Tropic.fork q9 14 (fun h => q5 + toll v (x q2)) (Tropic.fork q9 15 (fun h => q3 - (q5 + toll v (x q2))) fun h => Tropic.Op.sub q9 (max (q3 - (q5 + toll v (x q2))) 0) (q3 - (q5 + toll v (x q2))))))) }
       have q14 := Tropic.spot_intro q9 q13 4 (bill v cap x j) 33 rfl rfl
       have q15 := Tropic.spot_intro q9 q13 5 (toll v (x q2)) 33 rfl rfl
       have q16 := Tropic.spot_intro q9 q13 6 (bill v cap x j + toll v (x q2)) 33 rfl rfl
       have q17 := @Eq.refl (Scale.R H) (bill v cap x j + toll v (x q2))
       have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17)
       have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q9 q13 q4 _ (@Tropic.spot_intro q9 q13 7 q4 33 rfl rfl) _ _ q16 q3 _ (@Tropic.spot_intro q9 q13 8 q3 33 rfl rfl) (@Tropic.Op.subRow q9 q3 _))
       have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q13 9 q6 33 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q9 q13 10 q5 33 rfl rfl) (Tropic.Op.subRow q9 q5 (bill v cap x j))
       have q21 := Tropic.Lin.rzPlus _ _ _ q20 _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 q10 _ (@Tropic.spot_intro q9 q13 11 q10 33 rfl rfl) q6 _ (Tropic.spot_intro q9 q13 9 q6 33 rfl rfl) q4 _
         (@Tropic.spot_intro q9 q13 7 q4 33 rfl rfl) (@Tropic.Op.subRow q9 q4 q6)))
       have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19) _ q21
       have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 12 _ 33 rfl rfl) q10 _ (@Tropic.spot_intro q9 q13 11 q10 33 rfl rfl) q11 _ (@Tropic.spot_intro q9 q13 2 q11 33 rfl rfl)
         (@Tropic.Op.subRow q9 q11 q10)) _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 q12 _ (@Tropic.spot_intro q9 q13 3 q12 33 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 13 _ 33 rfl rfl) q11 _
         (@Tropic.spot_intro q9 q13 2 q11 33 rfl rfl) (@Tropic.Op.subRow q9 q11 _)))
       have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 15 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 14 _ 33 rfl rfl) q3 _ (@Tropic.spot_intro q9 q13 8 q3 33 rfl rfl)
         (@Tropic.Op.subRow q9 q3 _)) _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 16 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 15 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 0 _ 33 rfl rfl)
         (@Tropic.Op.subRow q9 _ _)))
       have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q13 q5 _ (Tropic.spot_intro q9 q13 10 q5 33 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q9 q13 14 _ 33 rfl rfl) rfl) _ q24
       have q26 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
       have q27 := Tropic.spot_intro q9 q13 13 (Tropic.Step.zero q9) 33 rfl rfl
       have q28 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R H) (Tropic.Step.zero q9))
       have q29 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q26) (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q27 q28)
       let q32 := Tropic.Step.two q9
       have q33 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 q12 _ (@Tropic.spot_intro q9 q13 3 q12 33 rfl rfl) _ _ q27 q11 _ (Tropic.spot_intro q9 q13 2 q11 33 rfl rfl)
         (@Tropic.Op.subRow q9 q11 _)))
       have q34 := Tropic.Lin.ofGood _ _ false q11 false _ _ q27 rfl
       have q48 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q9 q13 16 _ 33 rfl rfl) (@Tropic.Op.maxX q9 _ _)
       have q59 := Tropic.spot_intro q9 q13 1 (Tropic.Step.one q9) 33 rfl rfl
       have q62 := Tropic.spot_intro q9 q13 0 (max (q3 - (q5 + toll v (x q2))) 0) 33 rfl rfl
       have q63 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.res H (Scale.v G)) (Tropic.Step.one q9) (max (q3 - (q5 + toll v (x q2))) 0)) (@Iff.refl _) (bill_weave cap mx hx hy pn size lo hi)
       have q64 := Tropic.checked q9 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))))) 33 rfl rfl
       have q66 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) q4 q6) => have q38 := (fun (q37 : ¬Tropic.Cmp q9 (Scale.res H (Scale.v G)) (Tropic.Step.one q9) q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q37) :);
         have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (@Tropic.Step.cmp_z q9 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@bill_weave G H D κ C κ₂ E V O v N m n cap mx x y hx hy pn size j lo hi))) :); have q41 := (fun
         (q31 : ¬Tropic.Cmp q9 q32 q11 q12) => have q35 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q13 3 q12 33 rfl rfl) q31 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 13)) q34
         (Tropic.Pack.spot (Nat.pow 33 3)) q35 :); (Tropic.Lin.finish q9 q13 false q11 false (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q9 q13 2 q11 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 3))))
         (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 0 (@Tropic.checked q9 q13 _ 33 rfl rfl) q39 :) :); have q44 := (fun (q30 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q11 q10)) => have q42 := (Tropic.Op.maxComp q9 q10
         (Tropic.Step.zero q9) q30 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 q42 :) :); have q45 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q44) :); have q46 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
         (@Tropic.spot_intro q9 q13 12 _ 33 rfl rfl) q45 :); have q54 := (fun (q51 : Tropic.Good q9 true true q12) => have q52 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q9 q10 (Tropic.Step.zero q9)) q51 :);
         (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 q52 :) :); have q56 := (fun (q7 : ¬Tropic.Promo q9 true q12 (max (q3 - (q5 + toll v (x q2))) 0)) => have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (@Tropic.spot_intro q9 q13 0 _ 33 rfl rfl) q7 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q47 (Tropic.Pack.spot (Nat.pow 33 16)) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) q46 _ q49 :); (Tropic.Lin.finish q9 q13 true q12 true (Tropic.Pack.spot (Nat.pow 33 3)) (@Tropic.spot_intro q9 _ 3 q12 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11))
         (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot
         (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 33 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))))))) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 33 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.spot (Nat.pow 33 16))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q50) 0 (@Tropic.checked q9 q13 _ 33 rfl rfl) q54 :) :);
         have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ q59 _ _
         (Tropic.spot_intro q9 q13 2 q11 33 rfl rfl) (Classical.byContradiction q38) (@Tropic.Step.cmp_z q9 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@bill_weave G H D κ C κ₂ E V O v N m n cap mx x y hx hy pn size j lo hi))) (Tropic.Mag.rootMark q9
         (Scale.res H (Scale.v G))) :); have q61 := (Tropic.Mag.plus _ _ _ _ q60 _ (@Tropic.Mag.plus q9 q13 _ _ (@Tropic.Mag.weak q9 q13 _ q32 q11 _ (Tropic.spot_intro q9 q13 2 q11 33 rfl rfl) q12 _
         (Tropic.spot_intro q9 q13 3 q12 33 rfl rfl) (Classical.byContradiction q41) q39 (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q13 _ q32 q12 _ (Tropic.spot_intro q9 q13 3 q12 33 rfl rfl) _ _
         (@Tropic.spot_intro q9 q13 0 _ 33 rfl rfl) q57 q58 (@Tropic.Mag.twoMark q9 _))) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ q59 q63 (Tropic.Step.cmp_link _ q32 _ _ q57 q58) _ q61 q64 :); (Tropic.Mag.finish _ _ q65 :)
       exact Classical.byContradiction q66))
  rw [weave_zero mx hx hy, zero_add, v.bill_zero cap lx] at e
  unfold merge; (set_option backward.isDefEq.respectTransparency false in
                 let q2 := bill v cap (weave v mx x y m) (m + n)
                 let q3 := bill v cap x m + bill v cap y n
                 have q5 := @Scale.instIsStrictOrderedRingR H
                 let q6 : Tropic.Kit := { K := Scale.R H, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                 let q7 := q2 - q3
                 let q8 := max q7 0
                 let q9 := Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)
                 let q10 : (Tropic.Basis q6) := { base := 31, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => max (q2 - bill v cap x m - (bill v cap y n - 0)) 0) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h =>
                                                    q8)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q9) fun h => bill v cap x m) (Tropic.fork q6 5 (fun h => bill v cap y n) fun h => q3))) (Tropic.fork q6 10 (Tropic.fork q6 8
                   (Tropic.fork q6 7 (fun h => q7) fun h => q2) (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 q8 q7) fun h => Tropic.Step.zero q6)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => q2 - bill v cap x m) fun h =>
                   bill v cap y n - 0) (Tropic.fork q6 13 (fun h => q2 - bill v cap x m - (bill v cap y n - 0)) fun h => Tropic.Op.sub q6 (max (q2 - bill v cap x m - (bill v cap y n - 0)) 0) (q2 - bill v cap x m - (bill v cap y n - 0))))) }
                 have q11 := Tropic.spot_intro q6 q10 4 (bill v cap x m) 31 rfl rfl
                 have q12 := Tropic.spot_intro q6 q10 5 (bill v cap y n) 31 rfl rfl
                 have q13 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ (Tropic.spot_intro q6 q10 6 q3 31 rfl rfl) (@Eq.refl (Scale.R H) q3)
                 have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 7 q7 31 rfl rfl) _ _ (Tropic.spot_intro q6 q10 6 q3 31 rfl rfl) _ _ (Tropic.spot_intro q6 q10 8 q2 31 rfl rfl) (Tropic.Op.subRow q6 q2 q3)
                 have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
                 have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 9 _ 31 rfl rfl) q7 _ (Tropic.spot_intro q6 q10 7 q7 31 rfl rfl) q8 _ (@Tropic.spot_intro q6 q10 2 q8 31 rfl rfl)
                   (@Tropic.Op.subRow q6 q8 q7)) _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q9 _ (@Tropic.spot_intro q6 q10 3 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 10 _ 31 rfl rfl) q8 _
                   (@Tropic.spot_intro q6 q10 2 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 _)))
                 have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 11 _ 31 rfl rfl) _ _ q11 q2 _ (Tropic.spot_intro q6 q10 8 q2 31 rfl rfl) (@Tropic.Op.subRow q6 q2 _)) _ (@Tropic.Lin.rzNeg q6 q10 _
                   (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 12 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 10 _ 31 rfl rfl) _ _ q12 (@Tropic.Op.subRow q6 _ _)))
                 have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 13 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 12 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 11 _ 31 rfl rfl)
                   (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 14 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 13 _ 31 rfl rfl) _ _
                   (@Tropic.spot_intro q6 q10 0 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                 have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
                 have q20 := Tropic.spot_intro q6 q10 10 (Tropic.Step.zero q6) 31 rfl rfl
                 have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R H) (Tropic.Step.zero q6))
                 have q22 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q20 q21) 2
                 have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q19) _ q22
                 let q26 := Tropic.Step.two q6
                 have q27 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q9 _ (@Tropic.spot_intro q6 q10 3 q9 31 rfl rfl) _ _ q20 q8 _ (Tropic.spot_intro q6 q10 2 q8 31 rfl rfl)
                   (@Tropic.Op.subRow q6 q8 _)))
                 have q29 := Tropic.Lin.ofGood _ _ false q8 false _ _ q20 rfl
                 have q42 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q6 q10 14 _ 31 rfl rfl) (@Tropic.Op.maxX q6 _ _)
                 have q53 := Tropic.spot_intro q6 q10 1 (Tropic.Step.one q6) 31 rfl rfl
                 have q56 := Tropic.spot_intro q6 q10 0 (max (q2 - bill v cap x m - (bill v cap y n - 0)) 0) 31 rfl rfl
                 have q57 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.res H (Scale.v G)) (Tropic.Step.one q6) (max (q2 - bill v cap x m - (bill v cap y n - 0)) 0)) (@Iff.refl _) e
                 have q58 := Tropic.checked q6 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))))) 31 rfl rfl
                 have q60 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) q2 q3) => have q32 := (fun (q31 : ¬Tropic.Cmp q6 (Scale.res H (Scale.v G)) (Tropic.Step.one q6) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :);
                   have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) e)) :); have q35 := (fun (q25 : ¬Tropic.Cmp q6 q26 q8 q9) =>
                   have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q10 3 q9 31 rfl rfl) q25 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q29 (Tropic.Pack.spot
                   (Nat.pow 31 3)) q28 :); (Tropic.Lin.finish q6 q10 false q8 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q6 q10 2 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3))))
                   (Tropic.Lin.plus _ _ _ _ _ q27 _ q30) 0 (@Tropic.checked q6 q10 _ 31 rfl rfl) q33 :) :); have q38 := (fun (q24 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) => have q36 := (Tropic.Op.maxComp q6 q7
                   (Tropic.Step.zero q6) q24 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 q36 :) :); have q39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q38) :);
                   have q40 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q6 q10 9 _ 31 rfl rfl) q39 :); have q48 := (fun (q45 : Tropic.Good q6 true true q9) => have q46 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q6 q7
                   (Tropic.Step.zero q6)) q45 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 q46 :) :); have q50 := (fun (q4 : ¬Tropic.Promo q6 true q9 (max (q2 - bill v cap x m - (bill v cap y n - 0)) 0)) =>
                   have q41 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q10 0 _ 31 rfl rfl) q4 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q41 (Tropic.Pack.spot
                   (Nat.pow 31 14)) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q40 _ q43 :); (Tropic.Lin.finish q6 q10 true q9 true (Tropic.Pack.spot (Nat.pow 31 3))
                   (@Tropic.spot_intro q6 _ 3 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4))
                   (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 6)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot
                   (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 10)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))
                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.spot (Nat.pow 31 14))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q44) 0 (@Tropic.checked q6 q10 _ 31 rfl rfl) q48 :) :);
                   have q51 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50) :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ q53 _ _
                   (Tropic.spot_intro q6 q10 2 q8 31 rfl rfl) (Classical.byContradiction q32) (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) e)) (Tropic.Mag.rootMark q6 (Scale.res H (Scale.v G))) :);
                   have q55 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.plus q6 q10 _ _ (@Tropic.Mag.weak q6 q10 _ q26 q8 _ (Tropic.spot_intro q6 q10 2 q8 31 rfl rfl) q9 _ (Tropic.spot_intro q6 q10 3 q9 31 rfl rfl)
                   (Classical.byContradiction q35) q33 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q10 _ q26 q9 _ (Tropic.spot_intro q6 q10 3 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 0 _ 31 rfl rfl) q51 q52
                   (@Tropic.Mag.twoMark q6 _))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ q56 _ _ q53 q57 (Tropic.Step.cmp_link _ q26 _ _ q51 q52) _ q55 q58 :); (Tropic.Mag.finish _ _ q59 :)
                 exact Classical.byContradiction q60)

end OAI.NumberTheory.RankCircuits.XTR.Vertical
