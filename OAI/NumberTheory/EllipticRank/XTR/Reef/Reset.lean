-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Dock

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

open Classical in
def reset (X : Board A V) (a : HFinset A) := if a = ∅ then (fun _ => 0) else X a

theorem legal_reset : Legal (@reset G κ C) := by unfold reset; exact fun I => plot_fun (α := fun i => HX.Obj C) (β := fun i x => {A : Obj.{0}} → Board A x → NSA.Obj.El (HFinset A) → NSA.Obj.El (Sea A) → Obj.Flag x) fun J r x a => plot_fun
                                                   (α := fun i => Obj) (β := fun i x_1 => Board x_1 (x i) → NSA.Obj.El (HFinset x_1) → NSA.Obj.El (Sea x_1) → Obj.Flag (x i)) fun J_1 r x_1 a => plot_fun (α := fun i => Board (x_1 i) (x
                                                   (ieval r i))) (β := fun i x_2 => NSA.Obj.El (HFinset (x_1 i)) → NSA.Obj.El (Sea (x_1 i)) → Obj.Flag (x (ieval r i))) fun J_2 r_1 x_2 a => plot_fun (α := fun i => NSA.Obj.El (HFinset (x_1
                                                   (ieval r_1 i)))) (β := fun i x_3 => NSA.Obj.El (Sea (x_1 (ieval r_1 i))) → Obj.Flag (x (ieval r (ieval r_1 i)))) fun J_3 r_2 x_3 a => @plot_ite _ (fun i => NSA.Obj.El (Sea (x_1 (ieval r_1
                                                   (ieval r_2 i)))) → Obj.Flag (x (ieval r (ieval r_1 (ieval r_2 i))))) _ _ (fun i => x_3 i = ∅) (fun i => Classical.propDecidable (x_3 i = ∅)) _ _ (Plot.app (α := fun i => NSA.Obj.El (HFinset
                                                   (x_1 (ieval r_1 (ieval r_2 i))))) (β := fun i x => Prop) (f := fun i y => x_3 i = y) (Plot.app (α := fun i => NSA.Obj.El (HFinset (x_1 (ieval r_1 (ieval r_2 i))))) (β := fun i x =>
                                                   NSA.Obj.El (HFinset (x_1 (ieval r_1 (ieval r_2 i)))) → Prop) (f := fun i x y => x = y) (Plot.app (α := fun i => Obj) (β := fun i x => NSA.Obj.El x → NSA.Obj.El x → Prop)
                                                   (f := fun x A x_4 y => x_4 = y) (legal_internal_eq J_3) (x := fun i => HFinset (x_1 (ieval r_1 (ieval r_2 i)))) (Transfer.Prog.plot_readType ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                                                   (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => Obj) (T := internalSpace Dyn)
                                                   (f := fun x => x_1) (Plot.asLegal (α := fun i => Obj) ‹Plot (α := fun i => Obj) (S := internalSpace Dyn) x_1› J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x =>
                                                   NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (x := x_3) ‹Plot
                                                   (α := fun i => NSA.Obj.El (HFinset (x_1 (ieval r_1 (ieval r_2 i))))) (S := internalSpace Dyn) x_3›) (x := fun i => ∅) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                                                   (fun ρ => ∅) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => Obj) (T := internalSpace Dyn)
                                                   (f := fun x => x_1) (Plot.asLegal (α := fun i => Obj) ‹Plot (α := fun i => Obj) (S := internalSpace Dyn) x_1› J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x =>
                                                   NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_fun
  (α := fun i => NSA.Obj.El (Sea (x_1 (ieval r_1 (ieval r_2 i))))) (β := fun i x_4 => Obj.Flag (x (ieval r (ieval r_1 (ieval r_2 i))))) fun J_4 r_3 x_4 a => Plot.app (α := fun i => HX.Obj C)
                                                            (β := fun i => Obj.Flag) (Flag.legal_zero J_4) (x := fun i => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => HX.Obj C)
                                                              (T := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (f := fun x_5 => x) (Plot.asLegal (α := fun i => HX.Obj C) ‹Plot (α := fun i => HX.Obj C)
                                                              (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x› J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J)
                                                              (legal_ieval_const r J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_3)
                                                              (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4)
                                                              (plot_id J_4))))))) (Plot.app (α := fun i => NSA.Obj.El (HFinset (x_1 (ieval r_1 (ieval r_2 i))))) (β := fun i x_4 => NSA.Obj.El (Sea (x_1 (ieval r_1 (ieval r_2 i)))) → Obj.Flag (x (ieval r (ieval r_1 (ieval r_2 i))))) (S := internalSpace Dyn) (T := Space.hom (internalSpace Dyn) (Flag.space C)) (f := fun i => x_2 (ieval r_2 i)) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x_4 => Board (x_1 (ieval r_1 x_4)) (x (ieval r (ieval r_1 x_4)))) (T := Space.hom (internalSpace Dyn) (Space.hom (internalSpace Dyn) (Flag.space C))) (f := fun x => x_2) (Plot.asLegal (α := fun i => Board (x_1 (ieval r_1 i)) (x (ieval r (ieval r_1 i)))) ‹Plot (α := fun i => Board (x_1 (ieval r_1 i)) (x (ieval r (ieval r_1 i)))) (S := Space.hom (internalSpace Dyn) (Space.hom (internalSpace Dyn) (Flag.space C))) x_2› J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3))) (x := fun i => x_3 i) ‹Plot (α := fun i => NSA.Obj.El (HFinset (x_1 (ieval r_1 (ieval r_2 i))))) (S := internalSpace Dyn) x_3›)
omit [locTier.Small A] in
@[simp] theorem reset_empty : reset X ∅ = fun _ => 0 := by simp [reset]

namespace Dock
variable {s : HFinset A} (h : Dock f X m s)
include h

theorem large : ¬ ledgerD.Tiny V.dim.val := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.R.val (dim V)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Q 5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
   let q9 := Scale.v pebble
   let q10 := Tropic.Step.one q5
   have q11 := Tropic.Step.cmp_link q5 q9 q6 q10 (@And.right _ _ (@QS_cmp _)) q8
   have q12 := @Nat.le_of_ble_eq_true (Nat.succ 5) 510000000 rfl
   have q13 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q10) (@Iff.refl _) (Q_gap q12)
   let q14 := Tropic.Step.cost q5 q9
   let q15 := Tropic.Op.inv q5 (Scale.R.val m)
   have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q17 := Tropic.Op.sub q5 2 q9
   let q18 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q10) (Tropic.fork q5 2 (fun h => q9) (Tropic.fork q5 3 (fun h => Q 510000000) fun h => q2)))
                                      (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val m) fun h => q15) (Tropic.fork q5 7 (fun h => q2 / Scale.R.val m) (Tropic.fork q5 8 (fun h => 2) fun h => q17))) }
   have q19 := Tropic.spot_intro q5 q18 3 (Q 510000000) 13 rfl rfl
   let q20 := Scale.v ledgerD
   let q21 := Tropic.Mag.join q5 q6 q20
   have q22 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q21)
   have q23 := Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q5 q18 1 q10 13 rfl rfl) (And.right (QS_cmp 510000000)) (Tropic.Step.cmp_z _ _ _ _ q13) q22
   have q24 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 3))))) 13 rfl rfl
   have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q10 13 rfl rfl) _ _ q19 q13 q11 _ q23 q24
   have q32 := fun (q30 : ¬Tropic.Cmp q5 q9 q10 (q2 / Scale.R.val m)) => @Iff.mp _ (¬¬Grow q9 1 (Scale.R.val (dim V / m))) (Iff.refl (¬Small pebble m (dim V))) (@heavy _ _ _ _ _ qi1 _ _ _ _ h) (@Iff.mpr _ _ (@Iff.refl _) q30)
   have q35 := fun (q29 : Tropic.Good q5 false false q2) => have q33 := (Tropic.Step.prod_left q5 q2 q15 (q2 / Scale.R.val m) (Tropic.Op.divRow q5 q2 (Scale.R.val m)) q29 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q11 q33 :)
   have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 1 q10 13 rfl rfl)
   have q37 := Tropic.spot_intro q5 q18 5 (Scale.R.val m) 13 rfl rfl
   have q39 := @Surf.big _ _ _ _ _ qi1 _ _ _ _ (@surf _ _ _ _ _ qi1 _ _ _ _ h)
   have q41 := fun (q38 : ¬Tropic.Cmp q5 q20 q10 (Scale.R.val m)) => @Iff.mp _ (¬¬Grow q20 1 (Scale.R.val m)) (Iff.refl (¬Scale.Tiny ledgerD (Scale.R.val m))) q39 (@Iff.mpr _ _ (@Iff.refl _) q38)
   have q42 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q11
   have q43 := Tropic.Mag.ofInv _ _ _ _ q37 _ _ (Tropic.spot_intro q5 q18 6 q15 13 rfl rfl) (@Eq.refl (Hy ℝ) q15) q42
   have q44 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q43)
   have q45 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q36) _ q44
   have q46 := Tropic.spot_intro q5 q18 7 (q2 / Scale.R.val m) 13 rfl rfl
   have q47 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q36)
   let q49 := Tropic.Step.two q5
   have q50 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q36)
   have q53 := fun (q51 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q51)
   have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q10 13 rfl rfl) _ _ q37 (Classical.byContradiction q41) q11 (Tropic.Mag.rootMark q5 q20)
   have q64 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.rscale q5 q18 _ _ (@Tropic.spot_intro q5 q18 8 _ 13 rfl rfl) q10 _ (Tropic.spot_intro q5 q18 1 q10 13 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
     (@Tropic.Lin.radd q5 q18 q17 _ (@Tropic.spot_intro q5 q18 9 q17 13 rfl rfl) q9 _ (Tropic.spot_intro q5 q18 2 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 8 _ 13 rfl rfl) (@Tropic.Op.subRow q5 _ q9)))
   have q66 := @Iff.mp _ (Tropic.Good q5 true true q17) (Tropic.Op.leSub q5 2 q9) (Scale.two_le (QS 5))
   have q67 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q18 9 q17 13 rfl rfl) q66
   have q70 := fun (q63 : ¬Tropic.Promo q5 true q10 q9) => have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q9 13 rfl rfl) q63 :); have q68 := (Tropic.Lin.plus q5 q18 true q10 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 2))) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))) q67 :); (Tropic.Lin.finish q5 q18 true q10 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q5 q18 1 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2)))
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 13 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))))
                                                                                          (Tropic.Lin.plus _ _ _ _ _ q64 _ q68) 1 (@Tropic.checked q5 q18 _ 13 rfl rfl) (Tropic.Step.pos_one q5) :)
   have q71 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70)
   have q72 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q21)
   have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q10 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q49 _ _ q71 q11) q72
   have q77 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q10 13 rfl rfl) _ _ q37 (Classical.byContradiction q41) q11 q22
   have q81 := fun (q1 : ¬¬Scale.Tiny ledgerD q2) => have q27 := (fun (q26 : ¬¬Grow q20 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q28 := (@Iff.mp _ (¬Tropic.Cmp q5 q20 q10 q2) (@Iff.refl _) (Classical.byContradiction q27) :);
     have q61 := (fun (q48 : Tropic.Cmp q5 q49 q14 q10) => have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q14 13 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q10 13 rfl rfl) q48 q53 (Tropic.Mag.twoMark q5 q20) :);
     have q55 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q14 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q50 _ q54) (@Tropic.checked q5 q18 _ 13 rfl rfl) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q18 1 q10 13 rfl rfl) _ _ q46 (Classical.byContradiction q32) q11 q55 :); have q58 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 q20 _ (@Tropic.Mag.ofMul q5 q18 q2 _
     (Tropic.spot_intro q5 q18 4 q2 13 rfl rfl) q15 _ (Tropic.spot_intro q5 q18 6 q15 13 rfl rfl) _ _ q46 (Tropic.Op.divRow q5 q2 (Scale.R.val m)) (@Tropic.Step.cmp_link q5 q9 q10 _ (Classical.byContradiction q32) q11))) _
     (Tropic.Mag.plus _ _ _ _ q56 _ q57) :); have q59 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q18 q20 _ (@Tropic.Mag.ofUnit q5 q18 q20 _ q36) _ (@Tropic.Mag.ofUnit q5 q18 q20 _ (Tropic.Mag.negUnit _ _ _ q43))) _ q58 :);
     have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 4 q2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q10 13 rfl rfl) q28 q35 _ q59 (@Tropic.checked q5 q18 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :);
     have q62 := (Tropic.Mag.weak q5 q18 q21 q49 q14 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q5 q18 0 q14 13 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q5 q18 2 q9 13 rfl rfl)
     (Tropic.Step.cost_ub _ _ q61) q53 (Tropic.Mag.twoMark q5 q21) :); have q74 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q62 _ q73) :); have q75 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q5 q18 0 q14 13 rfl rfl) _ q74 (@Tropic.checked q5 q18 _ 13 rfl rfl) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q10 13 rfl rfl) _ _ q46 (Classical.byContradiction q32) q11 q75 :);
     have q78 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 q21 _ (@Tropic.Mag.ofMul q5 q18 q2 _ (Tropic.spot_intro q5 q18 4 q2 13 rfl rfl) q15 _ (Tropic.spot_intro q5 q18 6 q15 13 rfl rfl) _ _
     (@Tropic.spot_intro q5 q18 7 _ 13 rfl rfl) (Tropic.Op.divRow q5 q2 (Scale.R.val m)) (@Tropic.Step.cmp_link q5 q9 q10 _ (Classical.byContradiction q32) q11))) _ (Tropic.Mag.plus _ _ _ _ q76 _ q77) :);
     have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 4 q2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q10 13 rfl rfl) q28 q35 _ (Tropic.Mag.plus _ _ _ _ q45 _ q78) (@Tropic.checked q5 q18 _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q79) :)
   exact Classical.byContradiction q81)

theorem pos : 0 < V.dim := by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                               let q4 := Tropic.Step.zero q3
                               let q5 := Scale.R.val (dim V)
                               let q8 := Tropic.Step.one q3
                               have q10 := fun (q7 : ¬Tropic.Cmp q3 (Scale.v ledgerD) q8 q5) => @Iff.mp _ (¬¬Grow (Scale.v ledgerD) 1 q5) (Iff.refl (¬Scale.Tiny ledgerD q5)) (@large _ _ _ _ _ qi1 _ _ _ _ h) (@Iff.mpr _ _ (@Iff.refl _) q7)
                               let q12 := Q 510000000
                               have q14 := fun (q11 : Tropic.Good q3 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q3 true true q12) (Tropic.Op.ltNot q3 q4 q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q12 true q11)
                               have q15 := Tropic.Step.cmp_link q3 (Scale.v ledgerD) q12 q8 (@And.right _ _ (@QS_cmp _)) q14
                               have q16 := @Iff.mp _ (Tropic.Good q3 true false q5) (@RTrop.le G 0 (dim V)) (@dim_nonneg G κ C V)
                               have q18 := fun (q6 : Tropic.Good q3 true true q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q10) q15 (Tropic.Step.sign_zero _ _ q16 q6)
                               have q19 := @Iff.mpr (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q3 true true q5) (Tropic.Op.ltNot q3 q4 q5) q18
                               have q20 := fun (q1 : ¬0 < dim V) => q1 (Iff.mpr (@RTrop.lt G 0 (dim V)) q19)
                               exact Classical.byContradiction q20)

set_option maxHeartbeats 4000000 in
theorem growth_old (a) :
    (d2 (X a) (X ∅) / V.dim).val ^ 2 ≼ₐ[pebble.v] ((HFinset.card a:ℝˢ)+1)^3 := by
  have l : Legal X := h.surf.legal
  have n : 0 ≤ d2 (X a) (X ∅) := d2_nn (lx := by exact fun I => Plot.app (l I) (legal_auto a I)) (ly := by exact fun I => Plot.app (l I) (legal_auto ∅ I))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.v pebble
   have q3 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
   have q4 := @Scale.instSmallProdObj _ _ _ q3 instSmallRootSheet
   have q5 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
   have q6 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q5)
   have q7 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q4 q6)
   have q8 := @tape_nonempty A Reed
   let q9 : (NSA.Obj.El (HFinset A)) := ∅
   let q10 := X q9
   let q11 := d2 (X a) q10
   let q12 := Scale.R.val (q11 / dim V) ^ 2
   let q13 : (Hy ℝ) := hnatCast (HFinset.card a) + 1
   let q14 := q13 ^ 3
   have q16 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q17 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q16 }
   have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
   let q20 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (@Scale.R.val G 1000000)
   have q21 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q17 1000000)
   let q22 := Scale.R.val (dim V)
   let q23 := Tropic.Op.inv q17 q22
   let q24 := Scale.R.val q11
   let q25 := q24 / q22
   let q26 : (Scale.R G) := 1 / 1000000
   have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q28 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (q26 ^ 2))
   let q29 := 2 * q26 ^ 2
   let q30 := Scale.R.val q29 * q22
   let q31 := Tropic.Step.one q17
   let q32 := Tropic.Op.sub q17 2 q2
   have q33 := @instHFiniteOfTestable _ q7
   have q34 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
   have q35 := @instHFiniteProdObj _ _ q34 (instHFiniteHFin extent)
   have q36 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
   have q37 := @instHFiniteOfTestable _ (@instTestableOfAir _ q36)
   have q38 := @instHFiniteArr _ _ q37 (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q39 := @instHFiniteArr _ _ q35 q38
   let q40 := ex (X a) q10 q26
   let q41 := Scale.R.val q40
   let q42 := 2 * ex (X a) q10 q26
   let q43 := q29 * dim V
   let q44 := Tropic.Op.inv q17 (Scale.R.val m)
   let q45 := Scale.R.val (q40 / m) ^ 2
   let q46 := q22 / Scale.R.val m
   let q47 := @Tropic.Basis.mk q17 8000011 (@Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q14) (Tropic.fork q17 1 (fun h => q12) fun h => Tropic.Step.cost q17 q2)) (Tropic.fork q17 3 (fun h => q2)
     (Tropic.fork q17 4 (fun h => q22) fun h => q23))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => q24) (Tropic.fork q17 7 (fun h => q25) fun h => q13)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => q20) fun h => Scale.R.val q26 ^ 2)
     (Tropic.fork q17 11 (fun h => q28) fun h => q30)))) (@Tropic.fork q17 18 (@Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => hnatCast (HFinset.card a)) (Tropic.fork q17 14 (fun h => q31) fun h => Tropic.Op.inv q17 1000000))
     (@Tropic.fork q17 16 (fun h => 2) (@Tropic.fork q17 17 (fun h => q32) (fun (x58 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (ex (X a) q10 q26))))))
     (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q41) (Tropic.fork q17 20 (fun h => Scale.R.val q42 + Scale.R.val q43) fun h => Tropic.Op.sub q17 q24 (Scale.R.val q42 + Scale.R.val q43))) (Tropic.fork q17 23 (Tropic.fork q17 22
     (fun h => q44) fun h => q41 / Scale.R.val m) (Tropic.fork q17 24 (fun h => q45) fun h => q46)))))
   have q48 := Tropic.spot_intro q17 q47 15 (Tropic.Op.inv q17 1000000) 8000011 rfl rfl
   have q49 := Tropic.Lin.rscale _ _ _ _ q48 _ _ (Tropic.spot_intro q17 q47 14 q31 8000011 rfl rfl) _ _ q21
   have q50 := Tropic.Op.scaleMul _ _ _ q20 _ _ (Tropic.Op.divRow q17 q31 1000000) (Tropic.Op.oneRow q17)
   have q51 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q17 q47 9 q20 8000011 rfl rfl) _ _ q48 _ _ q50
   have q52 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q51) 1000000
   have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q49) _ q52
   have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q17 _ _ (@Tropic.Lin.radd q17 _ _ _ (@Tropic.spot_intro q17 _ 13 _ 8000011 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 14 _ 8000011 rfl rfl) q13 _
     (@Tropic.spot_intro q17 _ 8 q13 8000011 rfl rfl) rfl)) _ q53
   have q55 := Tropic.spot_intro q17 q47 13 (hnatCast (HFinset.card a)) 8000011 rfl rfl
   have q56 := Tropic.Lin.ofGood _ _ true q20 false _ _ q55 (trop_hnatCast (HFinset.card a))
   have q60 := Tropic.Op.scalePos q17 q20 999999 0 (Tropic.Op.chain _ q20 _ 1 1 _ _ q50 q21)
   have q62 := fun (q18 : ¬Tropic.Promo q17 true q20 q13) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q47 8 q13 8000011 rfl rfl) q18 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 8000011 13)) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 8))) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q54) _ q58 :);
     (Tropic.Lin.finish q17 q47 true q20 true (Tropic.Pack.spot (Nat.pow 8000011 9)) (@Tropic.spot_intro q17 _ 9 q20 8000011 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 8000011 13)) (Tropic.Pack.spot (Nat.pow 8000011 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 8000011 15)) 1000000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000011 14)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000011 9)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000011 15)) 1)))) 1000000))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000011 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 8))))) q59 999999
        (@Tropic.checked q17 q47 _ 8000011 rfl rfl) q60 :)
   have q63 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62)
   have q66 := fun (q64 : Tropic.Good q17 false false q20) => Tropic.Op.scalePos q17 q20 999999 0 (Tropic.Op.chain _ q20 _ 1 1 _ _ q50 q21) (Tropic.Step.of_zero q17 q20 true q64)
   let q67 := Tropic.Step.two q17
   have q69 := fun (q15 : Tropic.Good q17 false false q14) => Tropic.Step.cmp_link _ q67 _ _ q63 q66 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q17 q13 q14 2 rfl) q15)
   have q70 := Tropic.spot_intro q17 q47 2 (Tropic.Step.cost q17 q2) 8000011 rfl rfl
   have q71 := Tropic.Mag.marked _ _ _ _ _ q70 (Tropic.Mag.rootMark q17 q2)
   have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q17 q47 _ (@Tropic.Lin.rscale q17 q47 _ _ (@Tropic.spot_intro q17 q47 16 _ 8000011 rfl rfl) q31 _ (Tropic.spot_intro q17 q47 14 q31 8000011 rfl rfl) 1 2
     (@Tropic.Op.castRow q17 2)) _ (@Tropic.Lin.rzTimes q17 q47 _ (Tropic.Lin.rzNeg _ _ _ q49) 2)) _ (@Tropic.Lin.rzPlus q17 q47 _ (@Tropic.Lin.rzTimes q17 q47 _ (Tropic.Lin.rzNeg _ _ _ q51) 2000000) _ (@Tropic.Lin.radd q17 q47 q32 _
     (@Tropic.spot_intro q17 q47 17 q32 8000011 rfl rfl) q2 _ (Tropic.spot_intro q17 q47 3 q2 8000011 rfl rfl) _ _ (@Tropic.spot_intro q17 q47 16 _ 8000011 rfl rfl) (@Tropic.Op.subRow q17 _ q2)))
   have q75 := @Iff.mp _ (Tropic.Good q17 true true q32) (Tropic.Op.leSub q17 2 q2) (Scale.two_le (QS 5))
   have q76 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q17 q47 17 q32 8000011 rfl rfl) q75
   have q80 := fun (q72 : ¬Tropic.Promo q17 true q20 q2) => have q74 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q47 3 q2 8000011 rfl rfl) q72 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 8000011 3))) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 17))) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q73) _ q77 :);
     (Tropic.Lin.finish q17 q47 true q20 true (Tropic.Pack.spot (Nat.pow 8000011 9)) (Tropic.spot_intro q17 q47 9 q20 8000011 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 8000011 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000011 14)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 8000011 15)) 1000000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000011 14)) 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 8000011 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000011 15)) 1)))) 2000000) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000011 17)) (Tropic.Pack.spot (Nat.pow 8000011 3)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 16)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 17))))) q78 1999999
        (@Tropic.checked q17 q47 _ 8000011 rfl rfl) q60 :)
   have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80)
   have q82 := Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q17 q47 3 q2 8000011 rfl rfl) _ _ q70 (Tropic.Step.cost_lb q17 q2) (Tropic.Step.cmp_link _ q67 _ _ q81 q66) (Tropic.Mag.twoMark q17 q2)
   let q84 := Tropic.Step.zero q17
   have q85 := Iff.mp (@RTrop.lt G 0 (dim V)) (@pos _ _ _ _ _ qi1 _ _ _ _ h)
   have q89 := fun (q83 : Tropic.Good q17 false false q22) => have q86 := (Iff.mpr (Tropic.Step.inv_good q17 q22 q23 rfl false false) q83 :); have q87 := (Iff.mp (Tropic.Step.inv_good q17 q22 q23 rfl true true)
     (Tropic.Step.of_zero _ _ true q86) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q22) (¬Tropic.Good q17 true true q22) (Tropic.Op.ltNot q17 q84 q22) q85 q87 :)
   have q90 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q17 q47 4 q22 8000011 rfl rfl) _ _ (Tropic.spot_intro q17 q47 5 q23 8000011 rfl rfl) rfl q89
   have q91 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q90)
   have q92 := Tropic.Mag.plus _ _ _ _ q82 _ (Tropic.Mag.times _ _ _ _ q91 2)
   have q98 := Tropic.Mag.ofUnit _ _ q2 _ (@Tropic.Mag.negUnit q17 q47 _ (@Tropic.Mag.ofPow q17 q47 q13 _ (Tropic.spot_intro q17 q47 8 q13 8000011 rfl rfl) q14 _ (@Tropic.spot_intro q17 q47 0 q14 8000011 rfl rfl) 3 rfl
     (@Tropic.Step.cmp_link q17 q67 q20 q13 q63 q66)))
   have q101 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q17 q47 q2 _ (@Tropic.Mag.ofPow q17 q47 q20 _ (Tropic.spot_intro q17 q47 9 q20 8000011 rfl rfl) _ _ (@Tropic.spot_intro q17 q47 10 _ 8000011 rfl rfl) 2 rfl q66)) 2
   have q103 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q17 q47 _ _ (@Tropic.spot_intro q17 q47 18 _ 8000011 rfl rfl) q41 _ (@Tropic.spot_intro q17 q47 19 q41 8000011 rfl rfl) 1 2 (@Tropic.Op.scaleMul q17 _ q41 _ 1 2 rfl
     (@Tropic.Op.castRow q17 2)))
   have q104 := Tropic.Lin.rzPlus _ _ _ q103 _ (@Tropic.Lin.rzPlus q17 q47 _ (@Tropic.Lin.radd q17 q47 _ _ (@Tropic.spot_intro q17 q47 18 _ 8000011 rfl rfl) q30 _ (Tropic.spot_intro q17 q47 12 q30 8000011 rfl rfl) _ _
     (@Tropic.spot_intro q17 q47 20 _ 8000011 rfl rfl) rfl) _ (@Tropic.Lin.radd q17 q47 _ _ (@Tropic.spot_intro q17 q47 21 _ 8000011 rfl rfl) _ _ (@Tropic.spot_intro q17 q47 20 _ 8000011 rfl rfl) q24 _
     (Tropic.spot_intro q17 q47 6 q24 8000011 rfl rfl) (@Tropic.Op.subRow q17 q24 _)))
   have q106 := @Surf.escape _ _ _ _ _ qi1 _ _ _ _ (@surf _ _ _ _ _ qi1 _ _ _ _ h) a
   have q113 := @Surf.pos _ _ _ _ _ qi1 _ _ _ _ (@surf _ _ _ _ _ qi1 _ _ _ _ h)
   have q115 := fun (q112 : Tropic.Good q17 false false q44) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q17 true true (Scale.R.val m)) (Tropic.Op.ltNot q17 q84 (Scale.R.val m)) (Iff.mp
     (@RTrop.lt G 0 m) q113) (@Iff.mp _ _ (@Tropic.Step.inv_good q17 _ q44 rfl _ _) (@Tropic.Step.of_zero q17 q44 _ q112))
   have q118 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q17 q47 14 q31 8000011 rfl rfl)
   have q119 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q118) 2
   have q120 := Tropic.Mag.plus _ _ _ _ q119 _ (Tropic.Mag.times _ _ _ _ q91 2)
   have q126 := Tropic.Step.prod_nz q17 q22 q44 q46 (Tropic.Op.divRow q17 q22 (Scale.R.val m)) q89 q115
   have q127 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q17 q47 4 q22 8000011 rfl rfl) _ _ (Tropic.spot_intro q17 q47 22 q44 8000011 rfl rfl) _ _ (Tropic.spot_intro q17 q47 25 q46 8000011 rfl rfl) (Tropic.Op.divRow q17 q22
     (Scale.R.val m)) q126
   have q128 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q127) 2
   have q131 := fun (q129 : ¬Tropic.Cmp q17 q2 q31 q46) => @Iff.mp _ (¬¬Grow q2 1 (Scale.R.val (dim V / m))) (Iff.refl (¬Small pebble m (dim V))) (@heavy _ _ _ _ _ qi1 _ _ _ _ h) (@Iff.mpr _ _ (@Iff.refl _) q129)
   let q133 := Q 5
   have q135 := fun (q132 : Tropic.Good q17 false false q133) => @Iff.mp (0 < q133) (¬Tropic.Good q17 true true q133) (Tropic.Op.ltNot q17 q84 q133) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q17 q133 true q132)
   have q136 := Tropic.Step.cmp_link q17 q2 q133 q31 (@And.right _ _ (@QS_cmp _)) q135
   have q137 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q47 14 q31 8000011 rfl rfl) _ _ (Tropic.spot_intro q17 q47 25 q46 8000011 rfl rfl) (Classical.byContradiction q131) q136 (Tropic.Mag.rootMark q17 q2)
   have q148 := fun (q146 : Probe) => have q147 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) a q146 :); (Plot.app (l q146) q147 :)
   have q151 := fun (q149 : Probe) => have q150 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) q9 q149 :); (Plot.app (l q149) q150 :)
   have q152 := Iff.mp (@RTrop.le G q11 _) (@ex_fee _ _ _ _ _ q7 q8 _ _ q26 q148 q151)
   have q153 := @Iff.mp (q24 ≤ Scale.R.val (q42 + q43)) (Tropic.Good q17 true true (Tropic.Op.sub q17 q24 (Scale.R.val q42 + Scale.R.val q43))) (@Tropic.Op.leSub q17 q24 _) q152
   have q154 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q17 q47 21 _ 8000011 rfl rfl) q153
   have q157 := @Iff.mp _ (Tropic.Good q17 true false q24) (@RTrop.le G 0 q11) n
   have q166 := Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q17 q47 9 q20 8000011 rfl rfl) _ _ (Tropic.spot_intro q17 q47 3 q2 8000011 rfl rfl) q81 q66 (Tropic.Mag.twoMark q17 q2)
   have q169 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q17 q47 q28 _ (Tropic.spot_intro q17 q47 11 q28 8000011 rfl rfl) _ _ (@Tropic.spot_intro q17 q47 10 _ 8000011 rfl rfl) 1 2 (@Tropic.Op.scaleMul q17 _ _ q28 1 2 rfl
     (@Tropic.Op.castRow q17 2)))
   have q176 := fun (q174 : ¬Tropic.Good q17 true false q23) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q22) (¬Tropic.Good q17 true true q22) (Tropic.Op.ltNot q17 q84 q22) q85 (@Iff.mp _ _
     (Tropic.Step.inv_good q17 q22 q23 rfl true true) (@Tropic.Step.sign_cover q17 q23 q174))
   have q177 := Iff.mp (Tropic.Step.inv_good q17 q22 q23 rfl true false) (Classical.byContradiction q176)
   have q190 := Tropic.checked q17 q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000011 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000011 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 3)))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000011 4)) (Tropic.Pack.spot (Nat.pow 8000011 5)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000011 6)) (Tropic.Pack.spot
     (Nat.pow 8000011 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 7)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000011 7)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 8000011 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000011 8)) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 0)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000011 9)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 10)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 8000011 11)) (Tropic.Pack.spot (Nat.pow 8000011 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 12)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000011 3)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 8000011 9)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000011 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 6)))) 2) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000011 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 9)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000011 10)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 8000011 11)))) 2)))))) 8000011 rfl rfl
   have q192 := fun (q1 : ¬Grow q2 q12 q14) => have q95 := (fun (q93 : Tropic.Good q17 false false q25) => Tropic.Step.cmp_z q17 q2 q12 q14 q1 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q17 q25 q12 1 rfl) q93) :);
     have q96 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q17 q47 6 q24 8000011 rfl rfl) _ _ (Tropic.spot_intro q17 q47 5 q23 8000011 rfl rfl) _ _ (Tropic.spot_intro q17 q47 7 q25 8000011 rfl rfl) (Tropic.Op.divRow q17 q24 q22) q95 :);
     have q97 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q96) 2 :); have q99 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q17 q47 q2 _ (@Tropic.Mag.ofPow q17 q47 q25 _ (Tropic.spot_intro q17 q47 7 q25 8000011 rfl rfl) q12 _
     (@Tropic.spot_intro q17 q47 1 q12 8000011 rfl rfl) 2 rfl q95)) _ q98 :); have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q71 _ q92) _ (Tropic.Mag.plus _ _ _ _ q97 _ q99) :); have q110 := (fun
     (q108 : Tropic.Good q17 false false q24) => Tropic.Step.cmp_z q17 q2 q12 q14 q1 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q17 q25 q12 1 rfl) (@Tropic.Step.prod_left q17 q24 q23 q25 (Tropic.Op.divRow q17 q24 q22) q108)) :);
     have q141 := (fun (q105 : Tropic.Promo q17 true q24 q41) => have q111 := (Tropic.Step.cmp_link _ q67 _ _ (Tropic.Step.promo_cmp _ _ _ _ q105) q110 :); have q117 := (fun (q107 : Tropic.Good q17 false false q45) =>
     Tropic.Step.prod_nz _ q41 _ _ (Tropic.Op.divRow q17 q41 (Scale.R.val m)) q111 q115 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q17 _ q45 1 rfl) q107) :); have q121 := (Tropic.Mag.ofUnit _ _ q2 _ (@Tropic.Mag.negUnit q17 q47 _
     (@Tropic.Mag.ofMul q17 q47 q41 _ (Tropic.spot_intro q17 q47 19 q41 8000011 rfl rfl) q44 _ (@Tropic.spot_intro q17 q47 22 q44 8000011 rfl rfl) _ _ (@Tropic.spot_intro q17 q47 23 _ 8000011 rfl rfl) (Tropic.Op.divRow q17 q41
     (Scale.R.val m)) (@Tropic.Step.prod_nz q17 q41 q44 _ (Tropic.Op.divRow q17 q41 (Scale.R.val m)) q111 q115))) :); have q122 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q17 q47 q2 _ (@Tropic.Mag.ofPow q17 q47 q25 _
     (Tropic.spot_intro q17 q47 7 q25 8000011 rfl rfl) q12 _ (Tropic.spot_intro q17 q47 1 q12 8000011 rfl rfl) 2 rfl q95)) _ (Tropic.Mag.times _ _ _ _ q121 2) :); have q123 := (Tropic.Mag.plus _ _ _ _ q120 _
     (Tropic.Mag.plus _ _ _ _ q97 _ q122) :); have q124 := (Tropic.Mag.ofUnit _ _ q2 _ (@Tropic.Mag.negUnit q17 q47 _ (@Tropic.Mag.ofPow q17 q47 _ _ (@Tropic.spot_intro q17 q47 23 _ 8000011 rfl rfl) q45 _
     (@Tropic.spot_intro q17 q47 24 q45 8000011 rfl rfl) 2 rfl (@Tropic.Step.prod_nz q17 q41 q44 _ (Tropic.Op.divRow q17 q41 (Scale.R.val m)) q111 q115))) :); have q125 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q17 q47 24 q45 8000011 rfl rfl) _ _ (Tropic.spot_intro q17 q47 0 q14 8000011 rfl rfl) q106 q117 (Tropic.Mag.rootMark q17 q2) :); have q138 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q137 2) _
     (@Tropic.Mag.times q17 q47 q2 _ (@Tropic.Mag.weak q17 q47 q2 q67 q24 _ (Tropic.spot_intro q17 q47 6 q24 8000011 rfl rfl) q41 _ (Tropic.spot_intro q17 q47 19 q41 8000011 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q105) q110
     (Tropic.Mag.twoMark q17 q2)) 2) :); have q139 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q124 _ q125) _ (Tropic.Mag.plus _ _ _ _ q128 _ q138) :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q17 q47 0 q14 8000011 rfl rfl) _ _ (Tropic.spot_intro q17 q47 1 q12 8000011 rfl rfl) q1 (Tropic.Step.cmp_link q17 q2 q45 q14 q106 q117) _ (Tropic.Mag.plus _ _ _ _ q123 _ q139)
     (@Tropic.checked q17 q47 _ 8000011 rfl rfl) :); (Tropic.Mag.finish _ _ q140 :) :); have q142 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q47 19 q41 8000011 rfl rfl) q141 :); have q143 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 19))) q142 2 :); have q144 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q104) _ q143 :); have q160 := (fun (q156 : Tropic.Good q17 true true q24) =>
     have q158 := (Tropic.Step.prod_left q17 q24 q23 q25 (Tropic.Op.divRow q17 q24 q22) (Tropic.Step.sign_zero _ _ q157 q156) :); have q159 := (@Iff.mpr (Tropic.Good q17 false false q12) (Tropic.Good q17 false false q25)
     (Tropic.Step.pow_zero_link q17 q25 q12 1 rfl) q158 :); (Tropic.Step.cmp_z q17 q2 q12 q14 q1 q159 :) :); have q162 := (fun (q102 : ¬Tropic.Promo q17 true q24 q30) => have q145 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q17 q47 12 q30 8000011 rfl rfl) q102 :); have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 12))) q145 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 21))) q154 :);
     (Tropic.Lin.finish q17 q47 true q24 true (Tropic.Pack.spot (Nat.pow 8000011 6)) (Tropic.spot_intro q17 q47 6 q24 8000011 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000011 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000011 19)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 8000011 18)) (Tropic.Pack.spot (Nat.pow 8000011 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000011 21)) (Tropic.Pack.spot
     (Nat.pow 8000011 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 6)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 19))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 8000011 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 21))))) (Tropic.Lin.plus _ _ _ _ _ q144 _ q155) 0 (@Tropic.checked q17 q47 _ 8000011 rfl rfl) q160 :) :); have q163 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q162) :); have q164 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q17 q47 11 q28 8000011 rfl rfl) _ _ (Tropic.spot_intro q17 q47 4 q22 8000011 rfl rfl) _ _
     (Tropic.spot_intro q17 q47 12 q30 8000011 rfl rfl) rfl (Tropic.Step.cmp_link _ q67 _ _ q163 q110) :); have q165 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q164) 2 :); have q167 := (Tropic.Mag.plus _ _ _ _ q101 _
     (Tropic.Mag.plus _ _ _ _ q165 _ q166) :); have q180 := (fun (q173 : Tropic.Good q17 true true q28) => have q178 := (Tropic.Step.prod_sign q17 q28 q22 q30 rfl true false q173 q177 :); (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q162) q178 :) :); have q182 := (fun (q168 : ¬Tropic.Cmp q17 q67 q28 (Scale.R.val q26 ^ 2)) => have q170 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q17 q47 10 _ 8000011 rfl rfl) q168 :);
     have q171 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 10))) q170 2 :); have q172 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q169) _ q171 :);
     (Tropic.Lin.finish q17 q47 true q28 true (Tropic.Pack.spot (Nat.pow 8000011 11)) (Tropic.spot_intro q17 q47 11 q28 8000011 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 8000011 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000011 10)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000011 10))) 2)) q172 0
     (@Tropic.checked q17 q47 _ 8000011 rfl rfl) q180 :) :); have q185 := (fun (q183 : Tropic.Good q17 false false q28) => Tropic.Step.cmp_link _ q67 _ _ q163 q110 (Tropic.Step.prod_left q17 q28 q22 q30 rfl q183) :);
     have q186 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q47 11 q28 8000011 rfl rfl) _ _ (@Tropic.spot_intro q17 q47 10 _ 8000011 rfl rfl) (Classical.byContradiction q182) q185 (Tropic.Mag.twoMark q17 q2) :);
     have q187 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q17 q47 q2 _ (@Tropic.Mag.weak q17 q47 q2 q67 q20 _ (Tropic.spot_intro q17 q47 9 q20 8000011 rfl rfl) q13 _ (Tropic.spot_intro q17 q47 8 q13 8000011 rfl rfl) q63 q66
     (Tropic.Mag.twoMark q17 q2)) 3) _ (Tropic.Mag.times _ _ _ _ q186 2) :); have q188 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q17 q47 q2 _ (@Tropic.Mag.weak q17 q47 q2 q67 q24 _
     (Tropic.spot_intro q17 q47 6 q24 8000011 rfl rfl) q30 _ (Tropic.spot_intro q17 q47 12 q30 8000011 rfl rfl) q163 q110 (Tropic.Mag.twoMark q17 q2)) 2) _ q187 :); have q189 := (Tropic.Mag.plus _ _ _ _ q100 _
     (Tropic.Mag.plus _ _ _ _ q167 _ q188) :); have q191 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q47 0 q14 8000011 rfl rfl) _ _ (Tropic.spot_intro q17 q47 1 q12 8000011 rfl rfl) q1 q69 _ q189 q190 :);
     (Tropic.Mag.finish _ _ q191 :)
   exact Classical.byContradiction q192)

set_option maxHeartbeats 4000000 in
theorem error : Small wave V.dim (d2 (X ∅) (fun _ => 0)) := by
  have l : Legal X := h.surf.legal
  have m : G.Mod grain := by (set_option backward.isDefEq.respectTransparency false in
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.one q4
                              have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                              let q8 := Q 509999970
                              let q9 := 1 / q8
                              let q10 := Tropic.Op.inv q4 q8
                              let q11 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q10) }
                              have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 0 q5 11 rfl rfl)
                              have q13 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q12) 2
                              have q18 := fun (q14 : Tropic.Good q4 false false q8) => have q15 := (Iff.mpr (Tropic.Step.inv_good q4 q8 q10 rfl false false) q14 :); have q16 := (@Iff.mp (Tropic.Good q4 true true q10)
                                (Tropic.Good q4 true true q8) (Tropic.Step.inv_good q4 q8 q10 rfl true true) (Tropic.Step.of_zero _ _ true q15) :);
                                (@Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q8) (@And.left _ _ (@Q_large _)) q16 :)
                              have q19 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q11 2 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q10 11 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10) q18
                              have q20 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q19)
                              have q21 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q11 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q8 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q7
                              have q23 := Tropic.Op.scaleMul _ _ _ q9 _ _ (Tropic.Op.divRow q4 q5 q8) (Tropic.Op.oneRow q4)
                              have q24 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q11 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q10 11 rfl rfl) _ _ q23
                              have q25 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzNeg _ _ _ q24)
                              have q32 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                              have q34 := fun (q1 : ¬Scale.Mod G grain) => have q29 := (fun (q22 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q9 q10) => have q26 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                (Tropic.spot_intro q4 q11 3 q10 11 rfl rfl) q22 :); have q27 := (@Tropic.Lin.plus.{0} q4 q11 false q9 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1)
                                (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 3)) 1)))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q26 :); (Tropic.Lin.finish q4 q11 false q9 true (Tropic.Pack.spot
                                (Nat.pow 11 1)) (Tropic.spot_intro q4 q11 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                (Tropic.Pack.spot (Nat.pow 11 3)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) q27 0 (@Tropic.checked q4 q11 _ 11 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v G) q9 q5 q1) :) :);
                                have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q10 11 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z q4 (Scale.v G) q9 q5 q1)
                                (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q31 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q13 _ q20) _ (Tropic.Mag.plus _ _ _ _ q21 _ q30) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                (Tropic.spot_intro q4 q11 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q9 11 rfl rfl) q1 q7 _ q31 q32 :); (Tropic.Mag.finish _ _ q33 :)
                              exact Classical.byContradiction q34)
  have n : 0 ≤ d2 (X ∅) (fun _ => 0) := d2_nn (lx := by exact fun I => Plot.app (l I) (legal_auto ∅ I)) (ly := by exact fun I => plot_fun fun J r x a => legal_auto 0 J)
  have b : d2 (X ∅) (fun _ => 0) ≤ (G.res' grain m)^2*V.dim := by
    unfold d2; (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), e (X ∅ i) ((fun x => 0) i) ≤ Scale.res' G grain m ^ 2 * dim V from (by
                   set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 _
                   have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q4 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (@legal_auto _ _ _
                     (NSA.instAllLegalEl (HFinset A)) ∅ q1 :); have q6 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) 0 q1 :); (Plot.app (Plot.app q4 (Plot.app (Plot.app (l q1) q5) q3)) q6 :)
                   have q9 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e
                     (X ∅ i) 0) q8
                   have q10 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                   have q11 := @Scale.instSmallProdObj _ _ _ q10 instSmallRootSheet
                   have q12 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                   have q13 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q12)
                   have q14 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q11 q13)
                   have q15 := @instHFiniteOfTestable _ q14
                   have q16 := @tape_nonempty A Reed
                   let q17 := HDist.measure (HDist.unif (Sea A))
                   have q18 := @HMeasure.slim_of_testable _ q17 q14
                   have q19 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                   have q20 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q17) (fun i => e (X ∅ i) 0) q9
                   have q21 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q18 q19 _ (@instSupportSupp (Sea A) q17)
                   have q22 := @Scale.instIsStrictOrderedRingR G
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q20 (@Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q18) _ rfl) True.intro q0)); intro x; unfold e
    (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → -grain ≤ x ∧ x ≤ grain → (x - 0) ^ 2 ≤ grain ^ 2 * 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        have q1 := @Stage.Eval.x G κ C V (X ∅ x) (X ∅ x) (stageOf (X ∅ x) (X ∅ x))
        have q2 := @Stage.Eval.zero G κ C V (X ∅ x) (X ∅ x) (stageOf (X ∅ x) (X ∅ x))
        have q3 := @Stage.dim G κ C V (X ∅ x) (X ∅ x) (stageOf (X ∅ x) (X ∅ x))
        have q4 := Stage.Val.mul_l q3 (Stage.Scalar.pow (Stage.scalar_rep _ m) 2)
        have q5 := Stage.usingHyp _ (Stage.le (Stage.Eval.d q1 q2) q4) (@Stage.Two.hyp G κ C V _ _ _ _ _ (@Stage.Eval.within_iff G κ C V _ _ _ _ _ q1 _ _)) (@ground _ _ _ _ _ qi1 _ _ _ _ h x)
        exact Stage.finish _ q5 q0)); intros; (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 _ _ _ qi2
                                               let q2 := fixed ℝ
                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q4 : (Cash.Proof.Setup (NSA.Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q3 }
                                               let q5 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                               have q6 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q4 qi1) q6
                                               let q8 := Cash.Proof.pre grain 1 Cash.Proof.eps
                                               have q9 := @Cash.Proof.ajs (NSA.Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                               have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q4 grain) q7 q9
                                               have q11 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q10 (And.right qi2)
                                               have q12 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q4 grain) q12
                                               have q14 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q15 := @Cash.Proof.aj (NSA.Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                               have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q4 qi1) (Cash.Proof.normNeg _ _ _ q13 q14) q15
                                               have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 (And.left qi2)
                                               have q18 := @Cash.Proof.epsL (NSA.Obj.El q2) q4 Cash.Proof.eps
                                               have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB qi1 _ _ _ 1 1 q18) rfl
                                               have q20 := Cash.Proof.preR grain _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q4 q5)
                                               have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q20 rfl
                                               have q22 := Cash.Proof.mulR _ _ _ _ _ _ q19 q21 (@Cash.Proof.aj _ _ _ _)
                                               have q23 := Cash.Proof.preL grain _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q4 q5)
                                               have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                               have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB grain _ _ _ 1 1 q18) rfl
                                               have q26 := Cash.Proof.mulR _ _ _ _ _ _ q24 q25 (@Cash.Proof.ajs _ _ _ _)
                                               have q27 := Cash.Proof.mulL _ _ _ _ _ _ q22 q26 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _))
                                               have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q4) (@Cash.Proof.azl (NSA.Obj.El q2) q4 Cash.Proof.z)
                                               have q29 := @Cash.Proof.azr (NSA.Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                               have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q4 qi1) q28 q29
                                               have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qi1 _ _ _ 1 1 q18) rfl
                                               have q32 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q30) q31
                                               have q33 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q4 grain)
                                               have q34 := @Cash.Proof.epsR (NSA.Obj.El q2) q4 (Cash.Proof.pre grain 2 Cash.Proof.eps)
                                               have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                               have q36 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q33 q25) (@Cash.Proof.normOne (NSA.Obj.El q2) q4) q35
                                               have q37 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q4 (Cash.Proof.pre grain 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q38 := @Cash.Proof.aj (NSA.Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre grain 2 Cash.Proof.eps))
                                               have q39 := Cash.Proof.normSub _ _ _ _ _ q32 (Cash.Proof.normNeg _ _ _ q36 q37) q38
                                               have q41 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q4 (Cash.Proof.pre qi1 2 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q42 := Cash.Proof.both _ _ _ _ _ _ _ q41 q37 (@Cash.Proof.azl (NSA.Obj.El q2) q4 Cash.Proof.z)
                                               have q44 := fun (q1 : ¬(qi1 - 0) ^ 2 ≤ grain ^ 2 * 1) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (Cash.Proof.negLE _ _ _ q1) :);
                                                 have q43 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q11 q17 q27) q40 q42 :); (Cash.Proof.hfalse q43 :)
                                               exact Classical.byContradiction q44)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
   have q3 := @Scale.instSmallProdObj _ _ _ q2 instSmallRootSheet
   have q4 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
   have q5 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q4)
   have q6 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q3 q5)
   have q7 := @tape_nonempty A Reed
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Q 509999970
   let q12 := 1 / q11
   let q13 := Tropic.Step.one q10
   have q14 := @Nat.le_of_ble_eq_true (Nat.succ 509999970) 510000000 rfl
   have q15 := @Iff.mp _ (¬Tropic.Cmp q10 q11 (Q 510000000) q13) (@Iff.refl _) (Q_gap q14)
   have q16 := Tropic.Step.cmp_link q10 (Scale.v ledgerD) (Q 510000000) q13 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15)
   let q17 := Tropic.Step.cost q10 (Scale.v ledgerD)
   let q18 := Tropic.Step.cost q10 (Scale.v wave)
   let q19 := Scale.R.val (Scale.res G grain)
   let q20 := Scale.R.val (dim V)
   let q21 := Tropic.Op.inv q10 q20
   let q22 := Scale.R.val (d2 (X ∅) fun x => 0)
   let q23 := q22 / q20
   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q25 := Q 509999960
   let q26 := Tropic.Op.inv q10 q11
   let q27 : (Tropic.Basis q10) := { base := 31, env := Tropic.fork q10 11 (Tropic.fork q10 5 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q17) (Tropic.fork q10 1 (fun h => q13) fun h => Scale.v ledgerD)) (Tropic.fork q10 3 (fun h =>
                                       q18) (Tropic.fork q10 4 (fun h => Scale.v wave) fun h => Tropic.Step.cost q10 (Q 510000000)))) (Tropic.fork q10 8 (Tropic.fork q10 6 (fun h => Q 510000000) (Tropic.fork q10 7 (fun h => grain - q19)
                                       fun h => q20)) (Tropic.fork q10 9 (fun h => q21) (Tropic.fork q10 10 (fun h => q22) fun h => q23)))) (Tropic.fork q10 17 (Tropic.fork q10 14 (Tropic.fork q10 12 (fun h => q19) (Tropic.fork q10 13
     (fun h => Scale.R.val (Scale.res' G grain m) ^ 2) fun h => Scale.R.val (Scale.res' G grain m ^ 2) * q20)) (Tropic.fork q10 15 (fun h => q11) (Tropic.fork q10 16 (fun h => Tropic.Step.cost q10 q11) fun h => 2))) (Tropic.fork q10 20
     (Tropic.fork q10 18 (fun h => Tropic.Op.sub q10 2 (Scale.v ledgerD)) (Tropic.fork q10 19 (fun h => q25) fun h => Tropic.Op.sub q10 2 (Scale.v wave))) (Tropic.fork q10 21 (fun h => q12) (Tropic.fork q10 22 (fun h => q26) fun h =>
     Tropic.Op.sub q10 q22 (Scale.R.val (Scale.res' G grain m ^ 2) * q20))))) }
   have q28 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl)
   have q29 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q28) 2
   have q30 := @Nat.le_of_ble_eq_true (Nat.succ 509999960) 509999970 rfl
   have q31 := @Iff.mp _ (¬Tropic.Cmp q10 q25 q11 q13) (@Iff.refl _) (Q_gap q30)
   have q32 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q27 15 q11 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 22 q26 31 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q31)
   have q33 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q32)
   have q34 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 15 q11 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q16
   let q36 := Tropic.Step.two q10
   have q37 := Tropic.Op.scaleMul _ _ _ q12 _ _ (Tropic.Op.divRow q10 q13 q11) (Tropic.Op.oneRow q10)
   have q38 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q27 21 q12 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 22 q26 31 rfl rfl) _ _ q37
   have q39 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzNeg _ _ _ q38)
   let q44 := Tropic.Step.zero q10
   have q46 := fun (q43 : Tropic.Good q10 true true q26) => @Iff.mp (0 < q11) (¬Tropic.Good q10 true true q11) (Tropic.Op.ltNot q10 q44 q11) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q11 q26 rfl _ _) q43)
   have q48 := fun (q42 : ¬Tropic.Promo q10 true q26 q12) => Tropic.Lin.finish q10 q27 true q26 true (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.spot_intro q10 q27 22 q26 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 31 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 22)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21)))) (@Tropic.Lin.plus q10 q27 _ q26 _
     (@Tropic.Lin.ofZero q10 q27 _ q26 _ q38) _ (@Tropic.Lin.ofNotPromo q10 q27 q26 _ q12 _ (Tropic.spot_intro q10 q27 21 q12 31 rfl rfl) q42)) 0 (@Tropic.checked q10 q27 _ 31 rfl rfl) q46
   have q49 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q48)
   have q51 := fun (q35 : ¬Tropic.Cmp q10 q36 q12 q26) => have q40 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q27 22 q26 31 rfl rfl) q35 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ q39 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 22))) q40 :); (Tropic.Lin.finish q10 q27 true q12 true (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.spot_intro q10 q27 21 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 22)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 31 22)))) q41 0 (@Tropic.checked q10 q27 _ 31 rfl rfl) q49 :)
   have q52 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
   have q55 := fun (q53 : Tropic.Good q10 false false q26) => Tropic.Step.cmp_z _ _ _ _ q31 (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q11 q26 rfl _ _) q53)
   have q56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q27 21 q12 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 22 q26 31 rfl rfl) (Classical.byContradiction q51) (Tropic.Step.cmp_link _ q36 _ _ q52 q55) (Tropic.Mag.twoMark q10
     (Scale.v G))
   have q57 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q33) _ (Tropic.Mag.plus _ _ _ _ q34 _ q56)
   have q59 := fun (q8 : ¬Tropic.Cmp q10 (Scale.v G) q12 q13) => have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 1 q13 31 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 21 q12 31 rfl rfl) q8 q16 _ q57
     (@Tropic.checked q10 q27 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :)
   have q60 := Tropic.Op.impApp _ _ (@Scale.res_approx G grain) (Classical.byContradiction q59)
   have q61 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q13 (grain - q19)) (@Iff.refl _) q60
   have q63 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q38) _ (@Tropic.Lin.rzNeg q10 q27 _ (@Tropic.Lin.radd q10 q27 _ _ (@Tropic.spot_intro q10 q27 7 _ 31 rfl rfl) q19 _ (Tropic.spot_intro q10 q27 12 q19 31 rfl rfl) q12 _
     (Tropic.spot_intro q10 q27 21 q12 31 rfl rfl) (@Tropic.Op.subRow q10 q12 q19)))
   have q65 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q28) 3
   have q67 := Iff.mp (@RTrop.lt G 0 (dim V)) (@pos _ _ _ _ _ qi1 _ _ _ _ h)
   have q71 := fun (q66 : Tropic.Good q10 false false q20) => have q68 := (Iff.mpr (Tropic.Step.inv_good q10 q20 q21 rfl false false) q66 :); have q69 := (Iff.mp (Tropic.Step.inv_good q10 q20 q21 rfl true true)
     (Tropic.Step.of_zero _ _ true q68) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q20) (¬Tropic.Good q10 true true q20) (Tropic.Op.ltNot q10 q44 q20) q67 q69 :)
   have q72 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q27 8 q20 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 9 q21 31 rfl rfl) rfl q71
   have q73 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q72)
   have q78 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q28)
   have q79 := Tropic.spot_intro q10 q27 4 (Scale.v wave) 31 rfl rfl
   have q81 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q28)
   have q84 := fun (q82 : Tropic.Good q10 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q82)
   have q88 := Tropic.spot_intro q10 q27 13 (Scale.R.val (Scale.res' G grain m) ^ 2) 31 rfl rfl
   have q91 := Tropic.spot_intro q10 q27 23 (Tropic.Op.sub q10 q22 (Scale.R.val (Scale.res' G grain m ^ 2) * q20)) 31 rfl rfl
   have q92 := @Iff.mp (q22 ≤ Scale.R.val (Scale.res' G grain m ^ 2 * dim V)) (Tropic.Good q10 true true (Tropic.Op.sub q10 q22 (Scale.R.val (Scale.res' G grain m ^ 2) * q20))) (@Tropic.Op.leSub q10 q22 _) (@Iff.mp _ _ (@RTrop.le G _ _) b)
   have q97 := @Iff.mp _ (Tropic.Good q10 true false q22) (@RTrop.le G _ _) n
   have q114 := Tropic.Mag.strong _ _ q36 _ _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 15 q11 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q16
   have q117 := @Iff.mp _ (¬Tropic.Cmp q10 q36 q11 q13) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q118 := Tropic.checked q10 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 31 1)) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10))
     (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13))
     (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 22)))) 2))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 10)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))) 2)))))) 31 rfl rfl
   have q123 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q10 q27 _ (@Tropic.Lin.rscale q10 q27 _ _ (@Tropic.spot_intro q10 q27 17 _ 31 rfl rfl) q13 _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) 1 2 (@Tropic.Op.castRow q10 2)) _
     (@Tropic.Lin.radd q10 q27 _ _ (@Tropic.spot_intro q10 q27 20 _ 31 rfl rfl) _ _ q79 _ _ (@Tropic.spot_intro q10 q27 17 _ 31 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
   have q124 := Tropic.spot_intro q10 q27 20 (Tropic.Op.sub q10 2 (Scale.v wave)) 31 rfl rfl
   have q125 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 2 (Scale.v wave))) (Tropic.Op.leSub q10 2 (Scale.v wave)) (Scale.two_le (QS 509999960))
   have q128 := fun (q122 : ¬Tropic.Promo q10 true q13 (Scale.v wave)) => have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q79 q122) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 20))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q124 q125) :); (Tropic.Lin.finish q10 q27 true q13 true (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 31 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.spot (Nat.pow 31 4)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 31 20))))) (Tropic.Lin.plus _ _ _ _ _ q123 _ q126) 1 (@Tropic.checked q10 q27 _ 31 rfl rfl)
                                                                                              (Tropic.Step.pos_one q10) :)
   have q129 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q128)
   have q130 := Tropic.Mag.weak _ _ _ _ _ _ q79 _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q36 _ _ q129 q16) (Tropic.Mag.rootMark q10 q25)
   have q138 := Tropic.Mag.strong _ _ q25 _ _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 15 q11 31 rfl rfl) q31 q16
   have q144 := Tropic.spot_intro q10 q27 7 (grain - q19) 31 rfl rfl
   have q154 := fun (q152 : Tropic.Good q10 false false q25) => @Iff.mp (0 < q25) (¬Tropic.Good q10 true true q25) (Tropic.Op.ltNot q10 q44 q25) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q10 q25 true q152)
   have q156 := @Iff.mp _ (¬Tropic.Cmp q10 q36 q25 q13) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q157 := Tropic.checked q10 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 19))))) 31 rfl rfl
   have q159 := fun (q151 : Tropic.Cmp q10 q36 q18 q13) => have q155 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q27 19 q25 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) (@And.right _ _ (@QS_cmp _)) q154
     (@Tropic.Mag.forceMark q10 q27 q36 _ _ (Tropic.spot_intro q10 q27 3 q18 31 rfl rfl) _ (@Tropic.Mag.plus q10 q27 q36 _ q81 _ (@Tropic.Mag.weak q10 q27 q36 q36 q18 _ (Tropic.spot_intro q10 q27 3 q18 31 rfl rfl) q13 _
     (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) q151 q84 (Tropic.Mag.rootMark q10 q36))) (@Tropic.checked q10 q27 _ 31 rfl rfl)) :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) _ _
     (Tropic.spot_intro q10 q27 19 q25 31 rfl rfl) q156 q16 _ q155 q157 :); (Tropic.Mag.finish _ _ q158 :)
   have q160 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v G) q25) q11)
   have q161 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q10 q27 3 q18 31 rfl rfl) _ _ q79 (Tropic.Step.cost_ub _ _ q159) q84 q160
   have q162 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v G) q25) q11)
   have q163 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q162)
   have q164 := Tropic.Mag.weak _ _ _ _ _ _ q79 _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) (And.left (QS_cmp 509999960)) (Tropic.Step.cmp_link _ q36 _ _ q129 q16) q163
   have q165 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q27 _ _ (Tropic.Mag.negUnit _ _ _ q28)) _ (Tropic.Mag.plus _ _ _ _ q161 _ q164)
   have q166 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q27 3 q18 31 rfl rfl) _ q165 (@Tropic.checked q10 q27 _ 31 rfl rfl)
   have q175 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q27 _ _ q28) _ (@Tropic.Mag.plus q10 q27 _ _ (@Tropic.Mag.marked q10 q27 _ q11 _ (@Tropic.spot_intro q10 q27 16 _ 31 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q11 q162)) _
     (@Tropic.Mag.weak q10 q27 _ q36 q11 _ (Tropic.spot_intro q10 q27 15 q11 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q27 16 _ 31 rfl rfl) (@Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q31) q160))
   have q176 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 15 q11 31 rfl rfl) q31 q16 _ q175 (@Tropic.checked q10 q27 _ 31 rfl rfl)
   have q177 := Tropic.spot_intro q10 q27 6 (Q 510000000) 31 rfl rfl
   have q179 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q28)
   have q184 := Tropic.Mag.ofUnit _ _ q11 _ q28
   have q186 := fun (q178 : Tropic.Cmp q10 q36 (Tropic.Step.cost q10 (Q 510000000)) q13) => have q180 := (Tropic.Mag.plus _ _ _ _ q179 _ (@Tropic.Mag.weak q10 q27 q11 q36 _ _ (@Tropic.spot_intro q10 q27 5 _ 31 rfl rfl) q13 _
     (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) q178 (@Tropic.Step.cmp_link q10 q36 _ _ (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q15)) (@Tropic.Mag.twoMark q10 q11)) :); have q181 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q10 q27 5 _ 31 rfl rfl) _ q180 (@Tropic.checked q10 q27 _ 31 rfl rfl) :); have q182 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q27 5 _ 31 rfl rfl) q181 :); have q183 := (Tropic.Mag.plus _ _ _ _ q182 _
     (@Tropic.Mag.weak q10 q27 q11 q36 _ _ q177 _ _ (@Tropic.spot_intro q10 q27 5 _ 31 rfl rfl) (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.twoMark q10 q11)) :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) _ _ q177 q15 q16 _ (Tropic.Mag.plus _ _ _ _ q184 _ q183) (@Tropic.checked q10 q27 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q185 :)
   have q187 := Tropic.Mag.weak _ _ _ q36 _ _ (@Tropic.spot_intro q10 q27 5 _ 31 rfl rfl) _ _ q177 (Tropic.Step.cost_ub _ _ q186) (@Tropic.Step.cmp_link q10 q36 _ _ (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q15)) q160
   have q188 := Tropic.spot_intro q10 q27 2 (Scale.v ledgerD) 31 rfl rfl
   have q189 := @Surf.coarse _ _ _ _ _ qi1 _ _ _ _ (@surf _ _ _ _ _ qi1 _ _ _ _ h)
   have q191 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q10 q27 _ (@Tropic.Lin.rscale q10 q27 _ _ (@Tropic.spot_intro q10 q27 17 _ 31 rfl rfl) q13 _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) 1 2 (@Tropic.Op.castRow q10 2)) _
     (@Tropic.Lin.radd q10 q27 _ _ (@Tropic.spot_intro q10 q27 18 _ 31 rfl rfl) _ _ q188 _ _ (@Tropic.spot_intro q10 q27 17 _ 31 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
   have q192 := Tropic.spot_intro q10 q27 18 (Tropic.Op.sub q10 2 (Scale.v ledgerD)) 31 rfl rfl
   have q193 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 2 (Scale.v ledgerD))) (Tropic.Op.leSub q10 2 (Scale.v ledgerD)) (Scale.two_le (QS 510000000))
   have q196 := fun (q190 : ¬Tropic.Promo q10 true q13 (Scale.v ledgerD)) => have q194 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q188 q190) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q192 q193) :); (Tropic.Lin.finish q10 q27 true q13 true (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 31 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 2)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 31 18))))) (Tropic.Lin.plus _ _ _ _ _ q191 _ q194) 1 (@Tropic.checked q10 q27 _ 31 rfl rfl)
                                                                                              (Tropic.Step.pos_one q10) :)
   have q197 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q196)
   have q198 := Tropic.Mag.weak _ _ _ _ _ _ q188 _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) q189 (Tropic.Step.cmp_link _ q36 _ _ q197 q16) (@Tropic.Mag.leftMark q10 _ _ q25 (Tropic.Mag.leftMark _ _ _ _ q162))
   have q202 := fun (q200 : Tropic.Good q10 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q200)
   have q211 := fun (q199 : Tropic.Cmp q10 q36 q17 q13) => have q203 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q27 0 q17 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) q199 q202 (Tropic.Mag.twoMark q10 q11) :);
     have q204 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q27 0 q17 31 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q179 _ q203) (@Tropic.checked q10 q27 _ 31 rfl rfl) :); have q205 := (Tropic.Mag.weak _ _ _ _ _ _ q177 _ _
     (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15) q204 :); have q206 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q27 q11 q36 _ _
     (@Tropic.spot_intro q10 q27 5 _ 31 rfl rfl) _ _ q177 (Tropic.Step.cost_ub _ _ q186) (@Tropic.Step.cmp_link q10 q36 _ _ (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q15)) (@Tropic.Mag.twoMark q10 q11)) _ q205 :);
     have q207 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 q27 5 _ 31 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q179 _ q206) (@Tropic.checked q10 q27 _ 31 rfl rfl) :); have q208 := (Tropic.Mag.marked _ _ _ _ _
     (@Tropic.spot_intro q10 q27 5 _ 31 rfl rfl) q207 :); have q209 := (Tropic.Mag.plus _ _ _ _ q208 _ (@Tropic.Mag.weak q10 q27 q11 q36 _ _ q177 _ _ (@Tropic.spot_intro q10 q27 5 _ 31 rfl rfl) (@Tropic.Step.cost_lb q10 _)
     (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.twoMark q10 q11)) :); have q210 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) _ _ q177 q15 q16 _ (Tropic.Mag.plus _ _ _ _ q184 _ q209)
     (@Tropic.checked q10 q27 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q210 :)
   have q212 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q10 q27 0 q17 31 rfl rfl) _ _ q188 (Tropic.Step.cost_ub _ _ q211) q202 q160
   have q213 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q27 _ _ (Tropic.Mag.negUnit _ _ _ q28)) _ (Tropic.Mag.plus _ _ _ _ q198 _ q212)
   have q214 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q27 0 q17 31 rfl rfl) _ q213 (@Tropic.checked q10 q27 _ 31 rfl rfl)
   have q215 := Tropic.Mag.weak _ _ _ _ _ _ q177 _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15) q214
   have q216 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q27 _ _ (Tropic.Mag.negUnit _ _ _ q28)) _ (Tropic.Mag.plus _ _ _ _ q187 _ q215)
   have q217 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 q27 5 _ 31 rfl rfl) _ q216 (@Tropic.checked q10 q27 _ 31 rfl rfl)
   have q218 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q27 5 _ 31 rfl rfl) q217
   have q219 := Tropic.Mag.plus _ _ _ _ q218 _ (@Tropic.Mag.weak q10 q27 _ q36 _ _ q177 _ _ (@Tropic.spot_intro q10 q27 5 _ 31 rfl rfl) (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q15) q160)
   have q220 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q27 _ _ q28) _ q219
   have q221 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) _ _ q177 q15 q16 _ q220 (@Tropic.checked q10 q27 _ 31 rfl rfl)
   have q223 := fun (q1 : ¬Small wave (dim V) (d2 (X ∅) fun x => 0)) => have q75 := (fun (q74 : ¬Tropic.Cmp q10 (Scale.v wave) q13 q23) => q1 (@Iff.mpr _ _ (@Iff.refl _) q74) :); have q76 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q75) q16 :); have q77 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q27 10 q22 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 9 q21 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 11 q23 31 rfl rfl)
     (Tropic.Op.divRow q10 q22 q20) q76 :); have q100 := (fun (q96 : Tropic.Good q10 true true q22) => have q98 := (Tropic.Step.prod_left q10 q22 q21 q23 (Tropic.Op.divRow q10 q22 q20) (Tropic.Step.sign_zero _ _ q97 q96) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75) q16 q98 :) :); have q102 := (fun (q90 : ¬Tropic.Cmp q10 q36 q22 (Scale.R.val (Scale.res' G grain m ^ 2) * q20)) => have q93 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (@Tropic.spot_intro q10 q27 14 _ 31 rfl rfl) q90 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q93 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23)))
     (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q91 q92) :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q27 _ q22 _ (@Tropic.Lin.radd q10 q27 _ _ (@Tropic.spot_intro q10 q27 23 _ 31 rfl rfl) _ _
     (@Tropic.spot_intro q10 q27 14 _ 31 rfl rfl) q22 _ (Tropic.spot_intro q10 q27 10 q22 31 rfl rfl) (@Tropic.Op.subRow q10 q22 _))) _ q94 :); (Tropic.Lin.finish q10 q27 true q22 true (Tropic.Pack.spot (Nat.pow 31 10))
     (Tropic.spot_intro q10 q27 10 q22 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 23)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))))) q95 0 (@Tropic.checked q10 q27 _ 31 rfl rfl) q100 :) :); have q106 := (fun
     (q103 : Tropic.Good q10 false false q22) => have q104 := (Tropic.Step.prod_left q10 q22 q21 q23 (Tropic.Op.divRow q10 q22 q20) q103 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75) q16 q104 :) :); have q108 := (fun
     (q89 : Tropic.Good q10 false false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q102) q106 (@Tropic.Step.prod_left q10 _ q20 _ rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q10 q19 _ 1 rfl) q89)) :);
     have q109 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q10 q27 12 q19 31 rfl rfl) _ _ q88 _ rfl q108 :); have q113 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q27 q36 _ (@Tropic.Mag.ofMul q10 q27 _ _ q88 q20 _
     (Tropic.spot_intro q10 q27 8 q20 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q27 14 _ 31 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q36 q22 _ (Classical.byContradiction q102) q106))) _ (@Tropic.Mag.times q10 q27 q36 _
     (@Tropic.Mag.ofUnit q10 q27 q36 _ (Tropic.Mag.negUnit _ _ _ q32)) 2) :); have q135 := (Tropic.Mag.ofUnit _ _ q25 _ q77 :); have q137 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q27 q25 _ (@Tropic.Mag.ofMul q10 q27 _ _ q88 q20 _
     (Tropic.spot_intro q10 q27 8 q20 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q27 14 _ 31 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q36 q22 _ (Classical.byContradiction q102) q106))) _ (@Tropic.Mag.times q10 q27 q25 _
     (@Tropic.Mag.ofUnit q10 q27 q25 _ (Tropic.Mag.negUnit _ _ _ q32)) 2) :); have q142 := (fun (q64 : Tropic.Cmp q10 q36 q19 q26) => have q115 := (Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.plus q10 q27 q36 _
     (@Tropic.Mag.weak q10 q27 q36 q36 q22 _ (Tropic.spot_intro q10 q27 10 q22 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q27 14 _ 31 rfl rfl) (Classical.byContradiction q102) q106 (Tropic.Mag.rootMark q10 q36)) _
     (@Tropic.Mag.times q10 q27 q36 _ (@Tropic.Mag.weak q10 q27 q36 q36 q19 _ (Tropic.spot_intro q10 q27 12 q19 31 rfl rfl) q26 _ (Tropic.spot_intro q10 q27 22 q26 31 rfl rfl) q64 q108 (Tropic.Mag.rootMark q10 q36)) 2)) :);
     have q120 := (fun (q80 : Tropic.Cmp q10 q36 q18 q13) => have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q27 3 q18 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) q80 q84 (Tropic.Mag.rootMark q10 q36) :);
     have q86 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q27 3 q18 31 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q81 _ q85) (@Tropic.checked q10 q27 _ 31 rfl rfl) :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 11 q23 31 rfl rfl) (Classical.byContradiction q75) q16 q86 :); have q110 := (Tropic.Mag.plus _ _ _ _ q87 _ (Tropic.Mag.ofUnit _ _ q36 _ q109) :);
     have q111 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q27 q36 _ q77) _ q110 :); have q112 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q27 q36 _ (@Tropic.Mag.times q10 q27 q36 _ (@Tropic.Mag.ofUnit q10 q27 q36 _ q28) 3) _
     (@Tropic.Mag.ofUnit q10 q27 q36 _ (Tropic.Mag.negUnit _ _ _ q72))) _ q111 :); have q116 := (Tropic.Mag.plus _ _ _ _ q112 _ (Tropic.Mag.plus _ _ _ _ q113 _ q115) :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 15 q11 31 rfl rfl) q117 q16 _ q116 q118 :); (Tropic.Mag.finish _ _ q119 :) :); have q121 := (Tropic.Mag.weak _ _ _ q36 _ _
     (Tropic.spot_intro q10 q27 3 q18 31 rfl rfl) _ _ q79 (Tropic.Step.cost_ub _ _ q120) q84 (Tropic.Mag.twoMark q10 q25) :); have q131 := (Tropic.Mag.plus _ _ _ _ q78 _ (Tropic.Mag.plus _ _ _ _ q121 _ q130) :);
     have q132 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q27 3 q18 31 rfl rfl) _ q131 (@Tropic.checked q10 q27 _ 31 rfl rfl) :); have q133 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) _ _
     (Tropic.spot_intro q10 q27 11 q23 31 rfl rfl) (Classical.byContradiction q75) q16 q132 :); have q134 := (Tropic.Mag.plus _ _ _ _ q133 _ (@Tropic.Mag.ofUnit q10 q27 q25 _ q109) :); have q136 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q65 _ q73) _ (Tropic.Mag.plus _ _ _ _ q135 _ q134) :); have q139 := (Tropic.Mag.plus _ _ _ _ q138 _ (@Tropic.Mag.plus q10 q27 q25 _ (@Tropic.Mag.weak q10 q27 q25 q36 q22 _
     (Tropic.spot_intro q10 q27 10 q22 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q27 14 _ 31 rfl rfl) (Classical.byContradiction q102) q106 (Tropic.Mag.twoMark q10 q25)) _ (@Tropic.Mag.times q10 q27 q25 _
     (@Tropic.Mag.weak q10 q27 q25 q36 q19 _ (Tropic.spot_intro q10 q27 12 q19 31 rfl rfl) q26 _ (Tropic.spot_intro q10 q27 22 q26 31 rfl rfl) q64 q108 (Tropic.Mag.twoMark q10 q25)) 2)) :); have q140 := (Tropic.Mag.plus _ _ _ _ q136 _
     (Tropic.Mag.plus _ _ _ _ q137 _ q139) :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 15 q11 31 rfl rfl) q31 q16 _ q140 q118 :);
     (Tropic.Mag.finish _ _ q141 :) :); have q143 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q27 22 q26 31 rfl rfl) q142 :); have q149 := (fun (q62 : ¬Tropic.Cmp q10 q36 q19 (grain - q19)) =>
     have q145 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q144 q62 :); have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))) q143 (Tropic.Pack.spot (Nat.pow 31 7)) q145 :);
     have q147 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q19 _ q63) _ q146 :); (Tropic.Lin.finish q10 q27 false q19 true (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro q10 q27 12 q19 31 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 22)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))) (Tropic.Pack.spot
     (Nat.pow 31 7)))) q147 0 (@Tropic.checked q10 q27 _ 31 rfl rfl) q108 :) :); have q150 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149) q108 :); have q167 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) _ _ (Tropic.spot_intro q10 q27 11 q23 31 rfl rfl) (Classical.byContradiction q75) q16 q166 :); have q168 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q27 _ _ q77) _ q167 :);
     have q169 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q27 _ _ (@Tropic.Mag.ofUnit q10 q27 _ _ (Tropic.Mag.negUnit _ _ _ q28)) _ (@Tropic.Mag.ofUnit q10 q27 _ _ (Tropic.Mag.negUnit _ _ _ q72))) _ q168 :);
     have q170 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v G) q25) q11) _ q109 :); have q171 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v G) q25) q11) _
     (@Tropic.Mag.ofMul q10 q27 _ _ q88 q20 _ (Tropic.spot_intro q10 q27 8 q20 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q27 14 _ 31 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q36 q22 _ (Classical.byContradiction q102) q106)) :);
     have q172 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q10 q27 _ _ _ _ q144 q13 _ (Tropic.spot_intro q10 q27 1 q13 31 rfl rfl) q61 q150) _ (@Tropic.Mag.plus q10 q27 _ _ (@Tropic.Mag.weak q10 q27 _ q36 q22 _
     (Tropic.spot_intro q10 q27 10 q22 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q27 14 _ 31 rfl rfl) (Classical.byContradiction q102) q106 q160) _ (@Tropic.Mag.times q10 q27 _ _ (@Tropic.Mag.weak q10 q27 _ q36 q19 _
     (Tropic.spot_intro q10 q27 12 q19 31 rfl rfl) _ _ q144 (Classical.byContradiction q149) q108 q160) 2)) :); have q173 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q170 _ q171) _ q172 :);
     have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 31 rfl rfl) q61 q150 _ (Tropic.Mag.plus _ _ _ _ q169 _ q173) (@Tropic.checked q10 q27 _ 31 rfl rfl) :);
     have q222 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q174 q176) q221 :); (Tropic.Mag.finish _ _ q222 :)
   exact Classical.byContradiction q223)

set_option maxHeartbeats 4000000 in
theorem change_base (a) :
    Small beach V.dim (d2 (X a) (X ∅) - d2 (X a) (fun _ => 0)) := by
  have l : Legal X := h.surf.legal
  have u := via_soft (lx := by exact fun I => Plot.app (l I) (legal_auto a I)) (ly := by exact fun I => Plot.app (l I) (legal_auto ∅ I)) (lz := by exact fun I => Plot.app (l I) (legal_auto a I))
    (lw := by exact fun I => plot_fun fun J r x a => legal_auto 0 J) (
                      show 0 < G.res wave.v by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                let q2 := Scale.v wave
                                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                let q6 := Tropic.Step.one q5
                                                let q8 := Q 509999960
                                                have q10 := fun (q7 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                                  (Tropic.Step.of_zero q5 q8 true q7)
                                                have q11 := Tropic.Step.cmp_link q5 q2 q8 q6 (@And.right _ _ (@QS_cmp _)) q10
                                                have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509999960) 510000000 rfl
                                                have q13 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 510000000) q6) (@Iff.refl _) (Q_gap q12)
                                                let q14 := Scale.R.val (Scale.res G q2)
                                                let q15 := q2 - q14
                                                let q16 := Tropic.Step.cost q5 q2
                                                let q17 := Tropic.Step.cost q5 (Scale.v ledgerD)
                                                have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q19 := Tropic.Op.sub q5 2 (Scale.v ledgerD)
                                                let q20 := Tropic.Op.sub q5 2 q2
                                                let q21 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q6) fun h => q16)) (Tropic.fork q5 3
                                                                                   (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => Scale.v ledgerD))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Q 510000000) (Tropic.fork q5 7
                                                  (fun h => 2) fun h => q19)) (Tropic.fork q5 9 (fun h => q20) (Tropic.fork q5 10 (fun h => q14) fun h => q8))) }
                                                have q22 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl)
                                                let q23 := Tropic.Mag.join q5 q8 (Scale.v G)
                                                have q24 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q22)
                                                have q25 := Tropic.spot_intro q5 q21 5 (Scale.v ledgerD) 15 rfl rfl
                                                have q26 := @Surf.coarse _ _ _ _ _ qi1 _ _ _ _ (@surf _ _ _ _ _ qi1 _ _ _ _ h)
                                                have q28 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.rscale q5 q21 _ _ (@Tropic.spot_intro q5 q21 7 _ 15 rfl rfl) q6 _
                                                  (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q21 q19 _ (@Tropic.spot_intro q5 q21 8 q19 15 rfl rfl) _ _ q25 _ _
                                                  (@Tropic.spot_intro q5 q21 7 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                have q29 := @Iff.mp _ (Tropic.Good q5 true true q19) (Tropic.Op.leSub q5 2 (Scale.v ledgerD)) (Scale.two_le (QS 510000000))
                                                have q30 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q21 8 q19 15 rfl rfl) q29
                                                have q33 := fun (q27 : ¬Tropic.Promo q5 true q6 (Scale.v ledgerD)) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
                                                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q25 q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q30 :);
                                                  (Tropic.Lin.finish q5 q21 true q6 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                     (Tropic.Pack.spot (Nat.pow 15 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8))
                                                     (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 1 (@Tropic.checked q5 q21 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                have q34 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q33)
                                                let q35 := Tropic.Step.two q5
                                                have q36 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q23)
                                                have q37 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) q26 (Tropic.Step.cmp_link _ q35 _ _ q34 q11) q36
                                                have q39 := Tropic.spot_intro q5 q21 6 (Q 510000000) 15 rfl rfl
                                                have q40 := Tropic.Mag.ofUnit _ _ q35 _ (Tropic.Mag.negUnit _ _ _ q22)
                                                have q43 := fun (q41 : Tropic.Good q5 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q41)
                                                have q47 := @Iff.mp _ (¬Tropic.Cmp q5 q35 (Q 510000000) q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                have q48 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) 15 rfl rfl
                                                have q50 := fun (q38 : Tropic.Cmp q5 q35 q17 q6) => have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q17 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) q38 q43
                                                  (Tropic.Mag.rootMark q5 q35) :); have q45 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q17 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q40 _ q44)
                                                  (@Tropic.checked q5 q21 _ 15 rfl rfl) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) (@And.right _ _ (@QS_cmp _))
                                                  (Tropic.Step.cmp_z _ _ _ _ q13) q45 :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) _ _ q39 q47 q11 _ q46 q48 :); (Tropic.Mag.finish _ _ q49 :)
                                                have q51 := Tropic.Mag.weak q5 q21 q23 q35 q17 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q21 4 q17 15 rfl rfl) (Scale.v ledgerD) (Tropic.Pack.spot (Nat.pow 15 5)) q25
                                                  (Tropic.Step.cost_ub _ _ q50) q43 (Tropic.Mag.twoMark q5 q23)
                                                have q52 := Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q37 _ q51)
                                                have q53 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 15 rfl rfl) _ q52 (@Tropic.checked q5 q21 _ 15 rfl rfl)
                                                have q54 := Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) (And.right (QS_cmp 510000000)) (Tropic.Step.cmp_z _ _ _ _ q13) q53
                                                have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) _ _ q39 q13 q11 _ q54 q48
                                                have q57 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.rscale q5 q21 _ _ (@Tropic.spot_intro q5 q21 7 _ 15 rfl rfl) q6 _
                                                  (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q21 q20 _ (@Tropic.spot_intro q5 q21 9 q20 15 rfl rfl) q2 _
                                                  (Tropic.spot_intro q5 q21 3 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 7 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                                                have q59 := @Iff.mp _ (Tropic.Good q5 true true q20) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS 509999960))
                                                have q60 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q21 9 q20 15 rfl rfl) q59
                                                have q63 := fun (q56 : ¬Tropic.Promo q5 true q6 q2) => have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q2 15 rfl rfl) q56 :); have q61 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q60 :);
                                                  (Tropic.Lin.finish q5 q21 true q6 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                     (Tropic.Pack.spot (Nat.pow 15 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9))
                                                     (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q61) 1 (@Tropic.checked q5 q21 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                have q64 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63)
                                                have q65 := Tropic.Mag.leftMark q5 q23 q8 (Scale.v G) (Tropic.Mag.rootMark q5 q23)
                                                have q66 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) (And.left (QS_cmp 509999960))
                                                  (Tropic.Step.cmp_link _ q35 _ _ q64 q11) q65
                                                have q69 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q21 3 q2 15 rfl rfl) q3 q11 _ q66 (@Tropic.checked q5 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q67) :)
                                                have q70 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q69)
                                                have q71 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q15) (@Iff.refl _) q70
                                                have q73 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q21 0 q15 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 10 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 3 q2 15 rfl rfl)
                                                  (Tropic.Op.subRow q5 q2 q14)
                                                have q74 := Tropic.Lin.rzPlus _ _ _ q73 _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.rscale q5 q21 _ _ (@Tropic.spot_intro q5 q21 7 _ 15 rfl rfl) q6 _
                                                  (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q21 q20 _ (Tropic.spot_intro q5 q21 9 q20 15 rfl rfl) q2 _
                                                  (Tropic.spot_intro q5 q21 3 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 7 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                                                have q85 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q22)
                                                have q86 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q21 2 q16 15 rfl rfl)
                                                have q90 := fun (q88 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q88)
                                                have q94 := @Iff.mp _ (¬Tropic.Cmp q5 q35 q8 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                have q95 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) 15 rfl rfl
                                                have q97 := fun (q87 : Tropic.Cmp q5 q35 q16 q6) => have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q16 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) q87 q90
                                                  (Tropic.Mag.rootMark q5 q35) :); have q92 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q16 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q40 _ q91)
                                                  (@Tropic.checked q5 q21 _ 15 rfl rfl) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 11 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) (@And.right _ _
                                                  (QS_cmp 509999960)) q10 q92 :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 11 q8 15 rfl rfl) q94 q11 _ q93 q95 :);
                                                  (Tropic.Mag.finish _ _ q96 :)
                                                have q98 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q5 q21 2 q16 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 3 q2 15 rfl rfl) (Tropic.Step.cost_ub _ _ q97) q90 (Tropic.Mag.twoMark q5
                                                  (Scale.v G))
                                                have q100 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q63)
                                                have q105 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 10)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))
                                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) 1))) 15 rfl rfl
                                                have q110 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                                have q112 := fun (q1 : ¬0 < Scale.res G q2) => have q77 := (fun (q75 : ¬Tropic.Good q5 true true q14) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ q14) q75)) :);
                                                  have q78 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q21 10 q14 15 rfl rfl) (Classical.byContradiction q77) :); have q79 := (Tropic.Lin.plus _ _ _ _ _
                                                  (Tropic.Lin.ofZero _ _ true q6 _ q74) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) q78 :); have q83 := (fun (q72 : ¬Tropic.Promo q5 true q6 q15) =>
                                                  have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q15 15 rfl rfl) q72 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 15 0))) q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q60 :); (Tropic.Lin.finish q5 q21 true q6 true (Tropic.Pack.spot (Nat.pow 15 1))
                                                  (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
                                                  (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 7)) 1) (Tropic.Pack.swap
                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q81) 1 (@Tropic.checked q5 q21 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :) :); have q84 := (Tropic.Step.promo_cmp _ _ _ _
                                                  (Classical.byContradiction q83) :); have q101 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q21 10 q14 15 rfl rfl) (Classical.byContradiction q77) :); have q107 := (fun
                                                  (q99 : ¬Tropic.Cmp q5 q35 q2 q15) => have q102 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 0 q15 15 rfl rfl) q99 :); have q103 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ _
                                                  (@Tropic.Lin.ofZero q5 q21 _ q2 _ q73) _ q103 :); (Tropic.Lin.finish q5 q21 true q2 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q21 3 q2 15 rfl rfl) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q104 0 q105 q100 :) :); have q108 := (Tropic.Mag.weak _ _ _ _ _ _
                                                  (Tropic.spot_intro q5 q21 3 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q15 15 rfl rfl) (Classical.byContradiction q107) (Tropic.Step.cmp_link _ q35 _ _ q64 q11) (Tropic.Mag.twoMark q5
                                                  (Scale.v G)) :); have q109 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q85 _ q86) _ (Tropic.Mag.plus _ _ _ _ q98 _ q108) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                  (Tropic.spot_intro q5 q21 0 q15 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) q71 (Tropic.Step.cmp_link _ q35 _ _ q84 q11) _ q109 q110 :); (Tropic.Mag.finish _ _ q111 :)
                                                exact Classical.byContradiction q112))
    (X a) (X ∅) (X a) (fun _ => 0)
  rw [d2_self] at u
  have b : Mild beach V.dim (d2 (X a) (X ∅)) := by
    have c := card_mod a; unfold locTier at c; (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                have q2 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                                have q3 := @Scale.instSmallProdObj _ _ _ q2 instSmallRootSheet
                                                have q4 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                                have q5 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q4)
                                                have q6 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q3 q5)
                                                have q7 := @tape_nonempty A Reed
                                                let q8 := d2 (X a) (X ∅)
                                                have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                                let q12 := Q 5
                                                have q14 := fun (q9 : Tropic.Good q11 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q11 true true q12) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q12) (@And.left _ _ (@Q_large _))
                                                  (Tropic.Step.of_zero q11 q12 true q9)
                                                let q15 := Tropic.Step.one q11
                                                have q16 := Tropic.Step.cmp_link q11 (Scale.v pebble) q12 q15 (@And.right _ _ (@QS_cmp _)) q14
                                                let q17 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Scale.v beach) (Q 509999900)) q12
                                                let q18 := Tropic.Step.cost q11 (Scale.v (QS 509999900))
                                                let q19 := Tropic.Step.cost q11 (Scale.v pebble)
                                                let q20 := Scale.R.val (q8 / dim V) ^ 2
                                                let q21 : (Hy ℝ) := hnatCast (HFinset.card a) + 1
                                                have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q23 : (Tropic.Basis q11) := { base := 27, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q18) fun h => q15) (Tropic.fork q11 2 (fun h =>
                                                                                    Scale.v (QS 509999900)) fun h => q19)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.v pebble) fun h => Scale.R.val q8 / Scale.R.val (dim V))
                                                                                    (Tropic.fork q11 6 (fun h => hnatCast (HFinset.card a)) fun h => q20))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => q21) fun h =>
                                                  q21 ^ 3) (Tropic.fork q11 10 (fun h => Q 509999930) fun h => Q 509999900)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Tropic.Step.cost q11 (Q 509999900)) fun h => 2)
                                                  (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 2 (Scale.v (QS 509999900))) (Tropic.fork q11 15 (fun h => q12) fun h => Tropic.Op.sub q11 2 (Scale.v pebble))))) }
                                                have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl)
                                                have q25 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q24)
                                                have q26 := Tropic.spot_intro q11 q23 6 (hnatCast (HFinset.card a)) 27 rfl rfl
                                                let q28 := Tropic.Step.two q11
                                                let q30 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Scale.v beach) q12) (Q 509999900)
                                                have q41 := Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q24)
                                                have q42 := Tropic.spot_intro q11 q23 4 (Scale.v pebble) 27 rfl rfl
                                                have q44 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q24)
                                                have q47 := fun (q45 : Tropic.Good q11 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q45)
                                                have q51 := @Iff.mp _ (¬Tropic.Cmp q11 q28 q12 q15) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                have q52 := Tropic.checked q11 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))))) 27 rfl rfl
                                                have q54 := fun (q43 : Tropic.Cmp q11 q28 q19 q15) => have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 3 q19 27 rfl rfl) _ _
                                                  (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) q43 q47 (Tropic.Mag.rootMark q11 q28) :); have q49 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q23 3 q19 27 rfl rfl) _
                                                  (Tropic.Mag.plus _ _ _ _ q44 _ q48) (@Tropic.checked q11 q23 _ 27 rfl rfl) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 15 q12 27 rfl rfl) _ _
                                                  (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) (@And.right _ _ (@QS_cmp _)) q14 q49 :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) _ _
                                                  (Tropic.spot_intro q11 q23 15 q12 27 rfl rfl) q51 q16 _ q50 q52 :); (Tropic.Mag.finish _ _ q53 :)
                                                have q55 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q11 q23 3 q19 27 rfl rfl) _ _ q42 (Tropic.Step.cost_ub _ _ q54) q47 (Tropic.Mag.twoMark q11 q30)
                                                have q57 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q11 q23 _ (@Tropic.Lin.rscale q11 q23 _ _ (@Tropic.spot_intro q11 q23 13 _ 27 rfl rfl) q15 _
                                                  (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) 1 2 (@Tropic.Op.castRow q11 2)) _ (@Tropic.Lin.radd q11 q23 _ _ (@Tropic.spot_intro q11 q23 16 _ 27 rfl rfl) _ _ q42 _ _
                                                  (@Tropic.spot_intro q11 q23 13 _ 27 rfl rfl) (@Tropic.Op.subRow q11 _ _)))
                                                have q58 := Tropic.spot_intro q11 q23 16 (Tropic.Op.sub q11 2 (Scale.v pebble)) 27 rfl rfl
                                                have q59 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 2 (Scale.v pebble))) (Tropic.Op.leSub q11 2 (Scale.v pebble)) (Scale.two_le (QS 5))
                                                have q62 := fun (q56 : ¬Tropic.Promo q11 true q15 (Scale.v pebble)) => have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))
                                                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q42 q56) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q58 q59) :);
                                                  (Tropic.Lin.finish q11 q23 true q15 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q60) 1 (@Tropic.checked q11 q23 _ 27 rfl rfl) (Tropic.Step.pos_one q11) :)
                                                have q63 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62)
                                                have q64 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q11 q30 _ _ (@Tropic.Mag.rootMark q11 q30))
                                                have q65 := Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q28 _ _ q63 q16) q64
                                                have q66 := Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q55 _ q65)
                                                have q67 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q23 3 q19 27 rfl rfl) _ q66 (@Tropic.checked q11 q23 _ 27 rfl rfl)
                                                have q72 := Tropic.spot_intro q11 q23 11 (Q 509999900) 27 rfl rfl
                                                have q73 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q23 12 _ 27 rfl rfl) (@Tropic.Mag.rightMark q11 q30 _ _ (@Tropic.Mag.rootMark q11 q30))
                                                have q74 := @Nat.le_of_ble_eq_true (Nat.succ 5) 509999900 rfl
                                                have q75 := @Iff.mp _ (¬Tropic.Cmp q11 q12 (Q 509999900) q15) (@Iff.refl _) (Q_gap q74)
                                                have q76 := Tropic.Mag.weak _ _ _ q28 _ _ q72 _ _ (@Tropic.spot_intro q11 q23 12 _ 27 rfl rfl) (Tropic.Step.cost_lb q11 (Q 509999900)) (Tropic.Step.cmp_z _ _ _ _ q75)
                                                  (Tropic.Mag.twoMark q11 q30)
                                                have q77 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q24) _ (Tropic.Mag.plus _ _ _ _ q73 _ q76)
                                                have q78 := Tropic.checked q11 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 27 11))))))) 27 rfl rfl
                                                have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) _ _ q72 q75 q16 _ q77 q78
                                                have q80 := Tropic.spot_intro q11 q23 10 (Q 509999930) 27 rfl rfl
                                                have q81 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 509999930 rfl
                                                have q82 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 509999900) (Q 509999930) q15) (@Iff.refl _) (Q_gap q81)
                                                have q83 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q11 q30 _ _ (@Tropic.Mag.rootMark q11 q30))
                                                have q84 := Tropic.Mag.weak _ _ _ _ _ _ q80 _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q82) q83
                                                have q85 := Tropic.checked q11 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) 27 rfl rfl
                                                have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) _ _ q80 q82 q16 _ q84 q85
                                                have q95 := Tropic.spot_intro q11 q23 2 (Scale.v (QS 509999900)) 27 rfl rfl
                                                have q97 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q24)
                                                have q100 := fun (q98 : Tropic.Good q11 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q98)
                                                have q105 := fun (q96 : Tropic.Cmp q11 q28 q18 q15) => have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 0 q18 27 rfl rfl) _ _
                                                  (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) q96 q100 (Tropic.Mag.twoMark q11 q12) :); have q102 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q23 0 q18 27 rfl rfl) _
                                                  (Tropic.Mag.plus _ _ _ _ q97 _ q101) (@Tropic.checked q11 q23 _ 27 rfl rfl) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ q72 _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) (@And.right _ _
                                                  (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q75) q102 :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) _ _ q72 q75 q16 _ q103
                                                  (@Tropic.checked q11 q23 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :)
                                                have q106 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q11 q23 0 q18 27 rfl rfl) _ _ q95 (Tropic.Step.cost_ub _ _ q105) q100 (Tropic.Mag.twoMark q11 q17)
                                                have q108 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q11 q23 _ (@Tropic.Lin.rscale q11 q23 _ _ (@Tropic.spot_intro q11 q23 13 _ 27 rfl rfl) q15 _
                                                  (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) 1 2 (@Tropic.Op.castRow q11 2)) _ (@Tropic.Lin.radd q11 q23 _ _ (@Tropic.spot_intro q11 q23 14 _ 27 rfl rfl) _ _ q95 _ _
                                                  (@Tropic.spot_intro q11 q23 13 _ 27 rfl rfl) (@Tropic.Op.subRow q11 _ _)))
                                                have q109 := Tropic.spot_intro q11 q23 14 (Tropic.Op.sub q11 2 (Scale.v (QS 509999900))) 27 rfl rfl
                                                have q110 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 2 (Scale.v (QS 509999900)))) (Tropic.Op.leSub q11 2 (Scale.v (QS 509999900))) (Scale.two_le (QS 509999900))
                                                have q113 := fun (q107 : ¬Tropic.Promo q11 true q15 (Scale.v (QS 509999900))) => have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))
                                                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q95 q107) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q109 q110) :);
                                                  (Tropic.Lin.finish q11 q23 true q15 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q111) 1 (@Tropic.checked q11 q23 _ 27 rfl rfl) (Tropic.Step.pos_one q11) :)
                                                have q114 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q113)
                                                have q115 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q11 q17 _ q12 (@Tropic.Mag.rootMark q11 q17))
                                                have q116 := Tropic.Mag.weak _ _ _ _ _ _ q95 _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q28 _ _ q114 q16) q115
                                                have q117 := Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q106 _ q116)
                                                have q118 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q23 0 q18 27 rfl rfl) _ q117 (@Tropic.checked q11 q23 _ 27 rfl rfl)
                                                have q123 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q11 q23 3 q19 27 rfl rfl) _ _ q42 (Tropic.Step.cost_ub _ _ q54) q47 (Tropic.Mag.twoMark q11 q17)
                                                have q124 := Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q28 _ _ q63 q16)
                                                  (@Tropic.Mag.rightMark q11 q17 _ q12 (@Tropic.Mag.rootMark q11 q17))
                                                have q125 := Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q123 _ q124)
                                                have q126 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q23 3 q19 27 rfl rfl) _ q125 (@Tropic.checked q11 q23 _ 27 rfl rfl)
                                                have q130 := Tropic.spot_intro q11 q23 5 (Scale.R.val q8 / Scale.R.val (dim V)) 27 rfl rfl
                                                have q131 := Tropic.checked q11 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 27 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) 3))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                  (Tropic.Pack.spot (Nat.pow 27 8)) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) 3))))) 27 rfl rfl
                                                have q133 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q11 q17 _ q12 (@Tropic.Mag.rootMark q11 q17))
                                                have q134 := Tropic.Mag.weak _ _ _ _ _ _ q80 _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q82) q133
                                                have q135 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) _ _ q80 q82 q16 _ q134 q85
                                                have q136 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q24) _ (@Tropic.Mag.plus q11 q23 q17 _ (@Tropic.Mag.marked q11 q23 q17 _ _
                                                  (@Tropic.spot_intro q11 q23 12 _ 27 rfl rfl) q115) _ (@Tropic.Mag.weak q11 q23 q17 q28 _ _ q72 _ _ (@Tropic.spot_intro q11 q23 12 _ 27 rfl rfl) (Tropic.Step.cost_lb q11 (Q 509999900))
                                                  (Tropic.Step.cmp_z _ _ _ _ q75) (Tropic.Mag.twoMark q11 q17)))
                                                have q137 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) _ _ q72 q75 q16 _ q136 q78
                                                have q139 := fun (q1 : ¬Mild beach (dim V) q8) => have q31 := (Tropic.Mag.ofUnit _ _ q30 _ (@Tropic.Mag.negUnit q11 q23 _ (@Tropic.Mag.ofPow q11 q23 _ _
                                                  (@Tropic.spot_intro q11 q23 5 _ 27 rfl rfl) q20 _ (@Tropic.spot_intro q11 q23 7 q20 27 rfl rfl) 2 rfl (@Tropic.Step.cmp_z q11 _ _ q15 q1))) :); have q32 := (Tropic.Mag.plus _ _ _ _
                                                  (@Tropic.Mag.strong q11 q23 _ _ q15 _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q23 5 _ 27 rfl rfl) q1 q16) _ q31 :); have q33 := (Tropic.Mag.plus _ _ _ _
                                                  (@Tropic.Mag.ofUnit q11 q23 _ _ (Tropic.Mag.negUnit _ _ _ q24)) _ q32 :); have q37 := (fun (q35 : Tropic.Good q11 false false q20) => Tropic.Step.cmp_z q11 (Scale.v beach)
                                                  (Scale.R.val q8 / Scale.R.val (dim V)) q15 q1 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 _ q20 1 rfl) q35) :); have q39 := (fun (q34 : Tropic.Good q11 false false q21) =>
                                                  Tropic.Step.cmp_link q11 (Scale.v pebble) q20 (q21 ^ 3) (@growth_old _ _ _ _ _ qi1 _ _ _ _ h a) q37 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q11 q21 _ 2 rfl) q34) :);
                                                  have q40 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q11 q23 8 q21 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q23 9 _ 27 rfl rfl) _ rfl q39 :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _
                                                  (Tropic.spot_intro q11 q23 7 q20 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q23 9 _ 27 rfl rfl) (@growth_old _ _ _ _ _ qi1 _ _ _ _ h a) q37 q67 :); have q88 := (fun
                                                  (q29 : Tropic.Cmp q11 q28 q21 q15) => have q69 := (Tropic.Mag.plus _ _ _ _ q68 _ (@Tropic.Mag.times q11 q23 q30 _ (@Tropic.Mag.weak q11 q23 q30 q28 q21 _
                                                  (Tropic.spot_intro q11 q23 8 q21 27 rfl rfl) q15 _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) q29 q39 (Tropic.Mag.twoMark q11 q30)) 3) :); have q70 := (Tropic.Mag.plus _ _ _ _
                                                  (Tropic.Mag.ofUnit _ _ q30 _ q40) _ q69 :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q23 5 _ 27 rfl rfl) q1 q16 _
                                                  (Tropic.Mag.plus _ _ _ _ q33 _ q70) (@Tropic.checked q11 q23 _ 27 rfl rfl) :); have q87 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q79) q86 :);
                                                  (Tropic.Mag.finish _ _ q87 :) :); have q89 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) q88 :); have q93 := (fun (q27 : ¬Tropic.Cmp q11 q28 q21
                                                  (hnatCast (HFinset.card a))) => have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 1)) q89 (Tropic.Pack.spot (Nat.pow 27 6))
                                                  (Tropic.Lin.ofSmall _ _ false _ false _ _ q26 q27) :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q23 _ q21 _ (@Tropic.Lin.rzNeg q11 q23 _
                                                  (@Tropic.Lin.radd q11 q23 _ _ q26 q15 _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) q21 _ (Tropic.spot_intro q11 q23 8 q21 27 rfl rfl) rfl))) _ q90 :);
                                                  (Tropic.Lin.finish q11 q23 false q21 false (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro q11 q23 8 q21 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 27 1)) (Tropic.Pack.spot (Nat.pow 27 6)))) q91 0 (@Tropic.checked q11 q23 _ 27 rfl rfl) q39 :) :); have q94 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q93) q39 :);
                                                  have q119 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) c q94 q118 :); have q120 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q11 q23 q17 _ q15 _
                                                  (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q23 5 _ 27 rfl rfl) q1 q16) _ (Tropic.Mag.times _ _ _ _ q119 3) :); have q121 := (Tropic.Mag.ofUnit _ _ q17 _
                                                  (@Tropic.Mag.negUnit q11 q23 _ (@Tropic.Mag.ofPow q11 q23 _ _ (@Tropic.spot_intro q11 q23 5 _ 27 rfl rfl) q20 _ (Tropic.spot_intro q11 q23 7 q20 27 rfl rfl) 2 rfl
                                                  (@Tropic.Step.cmp_z q11 _ _ q15 q1))) :); have q122 := (Tropic.Mag.plus _ _ _ _ q121 _ (@Tropic.Mag.ofUnit q11 q23 q17 _ q40) :); have q127 := (Tropic.Mag.weak _ _ _ _ _ _
                                                  (Tropic.spot_intro q11 q23 7 q20 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q23 9 _ 27 rfl rfl) (@growth_old _ _ _ _ _ qi1 _ _ _ _ h a) q37 q126 :); have q128 := (Tropic.Mag.plus _ _ _ _ q127 _
                                                  (@Tropic.Mag.times q11 q23 q17 _ (@Tropic.Mag.weak q11 q23 q17 q28 q21 _ (Tropic.spot_intro q11 q23 8 q21 27 rfl rfl) _ _ q26 (Classical.byContradiction q93) q39
                                                  (Tropic.Mag.twoMark q11 q17)) 3) :); have q129 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q25 _ q120) _ (Tropic.Mag.plus _ _ _ _ q122 _ q128) :);
                                                  have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q15 27 rfl rfl) _ _ q130 q1 q16 _ q129 q131 :); have q138 := (Tropic.Mag.joinOut _ _ _ _
                                                  (Tropic.Mag.joinOut _ _ _ _ q132 q135) q137 :); (Tropic.Mag.finish _ _ q138 :)
                                                exact Classical.byContradiction q139)
  have n : 0 ≤ d2 (X a) (fun _ => 0) := d2_nn (lx := by exact fun I => Plot.app (l I) (legal_auto a I)) (ly := by exact fun I => plot_fun fun J r x a => legal_auto 0 J)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
   have q3 := @Scale.instSmallProdObj _ _ _ q2 instSmallRootSheet
   have q4 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
   have q5 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q4)
   have q6 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q3 q5)
   have q7 := @tape_nonempty A Reed
   let q8 := d2 (X a) (X ∅)
   let q9 := d2 (X a) fun x => 0
   let q10 := q8 - q9
   let q11 := Scale.v wave
   have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
   let q15 := Tropic.Step.one q14
   have q16 := @Nat.le_of_ble_eq_true (Nat.succ 509999960) 510000000 rfl
   let q17 := Q 509999960
   have q18 := @Iff.mp _ (¬Tropic.Cmp q14 q17 (Q 510000000) q15) (@Iff.refl _) (Q_gap q16)
   have q19 := Tropic.Step.cmp_link q14 (Scale.v ledgerD) (Q 510000000) q15 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q18)
   let q20 := Tropic.Mag.join q14 q17 (Scale.v G)
   let q21 := Scale.R.val (Scale.res G q11)
   let q22 := q11 - q21
   let q23 := Tropic.Step.cost q14 q11
   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q25 := Tropic.Op.sub q14 2 q11
   let q26 := Tropic.Step.cost q14 (Scale.v ledgerD)
   let q27 := Scale.R.val q8
   let q28 := Scale.R.val q9
   let q29 := q27 - q28
   let q30 := Tropic.Step.zero q14
   let q31 := Scale.R.val q10
   let q32 := |q31|
   let q33 := Tropic.Op.sub q14 q32 q29
   let q34 := Tropic.Op.sub q14 q32 (Tropic.Op.neg q14 q29)
   let q35 := Tropic.Op.inv q14 q21
   let q36 := q27 + q28
   let q37 := Scale.R.val (q8 + q9) / q21
   let q38 := d2 (X ∅) fun x => 0
   let q39 := Scale.R.val q38
   let q40 := @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q39
   let q41 := Tropic.Step.cost q14 (Scale.v beach)
   let q42 := Scale.R.val (dim V)
   let q43 := q39 / q42
   let q44 := Tropic.Op.inv q14 q42
   let q45 := q21 * Scale.R.val (0 + q38)
   let q46 := Q 509999930
   let q47 := q27 / q42
   let q48 := 2 * q8
   let q49 := 2 * q38
   let q50 := Scale.R.val q48 + Scale.R.val q49
   let q51 := Tropic.Op.sub q14 q28 q50
   let q52 := @Tropic.Basis.mk q14 (nat_lit 45) (@Tropic.fork q14 (nat_lit 20) (Tropic.fork q14 9 (Tropic.fork q14 4 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q22) fun h => q15) (Tropic.fork q14 2 (fun h => q23) (Tropic.fork q14 3
     (fun h => q11) fun h => q25))) (Tropic.fork q14 6 (Tropic.fork q14 5 (fun h => q26) fun h => Scale.v ledgerD) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 (Q 510000000)) (Tropic.fork q14 8 (fun h => Q 510000000) fun h => 2))))
     (Tropic.fork q14 14 (Tropic.fork q14 11 (Tropic.fork q14 10 (fun h => Tropic.Op.sub q14 2 (Scale.v ledgerD)) fun h => q17) (Tropic.fork q14 12 (fun h => q21) (Tropic.fork q14 13 (fun h => Tropic.Op.neg q14 q29) fun h => q29)))
     (Tropic.fork q14 17 (Tropic.fork q14 15 (fun h => q30) (Tropic.fork q14 16 (fun h => q33) fun h => q32)) (Tropic.fork q14 18 (fun h => q34) (Tropic.fork q14 19 (fun h => q35) fun h => q36))))) (@Tropic.fork q14 (nat_lit 30)
     (Tropic.fork q14 25 (Tropic.fork q14 22 (Tropic.fork q14 21 (fun h => q37) fun h => q27) (Tropic.fork q14 23 (fun h => q28) (Tropic.fork q14 24 (fun h => q39) fun h => q40))) (Tropic.fork q14 27 (Tropic.fork q14 26 (fun h => q41)
     fun h => Scale.v beach) (Tropic.fork q14 28 (fun h => q43) (Tropic.fork q14 29 (fun h => q44) fun h => q31 / q42)))) (@Tropic.fork q14 (nat_lit 35) (Tropic.fork q14 32 (Tropic.fork q14 31 (fun h => q45) fun h => q46)
     (Tropic.fork q14 33 (fun h => Tropic.Op.sub q14 2 (Scale.v beach)) (Tropic.fork q14 34 (fun h => Scale.R.val ((q8 + q9) / Scale.res G q11) + Scale.R.val (Scale.res G q11 * (0 + q38))) fun h => Tropic.Op.sub q14 q32 (Scale.R.val
     ((q8 + q9) / Scale.res G q11) + Scale.R.val (Scale.res G q11 * (0 + q38)))))) (@Tropic.fork q14 (nat_lit 38) (@Tropic.fork q14 (nat_lit 36) (fun h => q47) (@Tropic.fork q14 (nat_lit 37) (fun (x67 : ℕ) => @HMul.hMul (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q27) (fun (x67 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q39))) (Tropic.fork q14 39
     (fun h => q50) (Tropic.fork q14 40 (fun h => q51) fun h => Tropic.Step.cost q14 q17))))))
   have q53 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl)
   have q54 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q53)
   have q55 := Tropic.spot_intro q14 q52 8 (Q 510000000) 45 rfl rfl
   let q57 := Tropic.Step.two q14
   have q58 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q53)
   have q63 := Tropic.Mag.ofUnit _ _ q17 _ q53
   have q65 := fun (q56 : Tropic.Cmp q14 q57 (Tropic.Step.cost q14 (Q 510000000)) q15) => have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.weak q14 q52 q17 q57 _ _ (@Tropic.spot_intro q14 q52 7 _ 45 rfl rfl) q15 _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q56 (@Tropic.Step.cmp_link q14 q57 _ _ (@Tropic.Step.cost_lb q14 _) (Tropic.Step.cmp_z _ _ _ _ q18)) (@Tropic.Mag.twoMark q14 q17)) :); have q60 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q14 q52 7 _ 45 rfl rfl) _ q59 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q61 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q14 q52 7 _ 45 rfl rfl) q60 :); have q62 := (Tropic.Mag.plus _ _ _ _ q61 _
     (@Tropic.Mag.weak q14 q52 q17 q57 _ _ q55 _ _ (@Tropic.spot_intro q14 q52 7 _ 45 rfl rfl) (@Tropic.Step.cost_lb q14 _) (Tropic.Step.cmp_z _ _ _ _ q18) (@Tropic.Mag.twoMark q14 q17)) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ q55 q18 q19 _ (Tropic.Mag.plus _ _ _ _ q63 _ q62) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :)
   have q66 := Tropic.Mag.weak _ _ _ q57 _ _ (@Tropic.spot_intro q14 q52 7 _ 45 rfl rfl) _ _ q55 (Tropic.Step.cost_ub _ _ q65) (@Tropic.Step.cmp_link q14 q57 _ _ (@Tropic.Step.cost_lb q14 _) (Tropic.Step.cmp_z _ _ _ _ q18))
     (Tropic.Mag.twoMark q14 q20)
   have q67 := Tropic.spot_intro q14 q52 6 (Scale.v ledgerD) 45 rfl rfl
   have q68 := @Surf.coarse _ _ _ _ _ qi1 _ _ _ _ (@surf _ _ _ _ _ qi1 _ _ _ _ h)
   have q70 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q14 q52 _ (@Tropic.Lin.rscale q14 q52 _ _ (@Tropic.spot_intro q14 q52 9 _ 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) 1 2 (@Tropic.Op.castRow q14 2)) _
     (@Tropic.Lin.radd q14 q52 _ _ (@Tropic.spot_intro q14 q52 10 _ 45 rfl rfl) _ _ q67 _ _ (@Tropic.spot_intro q14 q52 9 _ 45 rfl rfl) (@Tropic.Op.subRow q14 _ _)))
   have q71 := Tropic.spot_intro q14 q52 10 (Tropic.Op.sub q14 2 (Scale.v ledgerD)) 45 rfl rfl
   have q72 := @Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 2 (Scale.v ledgerD))) (Tropic.Op.leSub q14 2 (Scale.v ledgerD)) (Scale.two_le (QS 510000000))
   have q75 := fun (q69 : ¬Tropic.Promo q14 true q15 (Scale.v ledgerD)) => have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q67 q69) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q71 q72) :); (Tropic.Lin.finish q14 q52 true q15 true (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 45 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 6))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 45 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 45 10))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q73) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) (Tropic.Step.pos_one q14) :)
   have q76 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75)
   have q77 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q20)
   have q78 := Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q68 (Tropic.Step.cmp_link _ q57 _ _ q76 q19) q77
   have q82 := fun (q80 : Tropic.Good q14 false false q26) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q80)
   have q91 := fun (q79 : Tropic.Cmp q14 q57 q26 q15) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 5 q26 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q79 q82 (Tropic.Mag.twoMark q14 q17) :);
     have q84 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 5 q26 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q58 _ q83) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q18) q84 :); have q86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 q52 q17 q57 _ _
     (@Tropic.spot_intro q14 q52 7 _ 45 rfl rfl) _ _ q55 (Tropic.Step.cost_ub _ _ q65) (@Tropic.Step.cmp_link q14 q57 _ _ (@Tropic.Step.cost_lb q14 _) (Tropic.Step.cmp_z _ _ _ _ q18)) (@Tropic.Mag.twoMark q14 q17)) _ q85 :);
     have q87 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q14 q52 7 _ 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q58 _ q86) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q88 := (Tropic.Mag.marked _ _ _ _ _
     (@Tropic.spot_intro q14 q52 7 _ 45 rfl rfl) q87 :); have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.weak q14 q52 q17 q57 _ _ q55 _ _ (@Tropic.spot_intro q14 q52 7 _ 45 rfl rfl) (@Tropic.Step.cost_lb q14 _)
     (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q14 q17)) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ q55 q18 q19 _ (Tropic.Mag.plus _ _ _ _ q63 _ q89)
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :)
   have q92 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 5 q26 45 rfl rfl) _ _ q67 (Tropic.Step.cost_ub _ _ q91) q82 (Tropic.Mag.twoMark q14 q20)
   have q93 := Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q78 _ q92)
   have q94 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 5 q26 45 rfl rfl) _ q93 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q95 := Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q18) q94
   have q96 := Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q66 _ q95)
   have q97 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q14 _ 7 _ 45 rfl rfl) _ q96 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q98 := Tropic.spot_intro q14 q52 7 (Tropic.Step.cost q14 (Q 510000000)) 45 rfl rfl
   have q99 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q98 q97) _ (@Tropic.Mag.weak q14 q52 q20 q57 _ _ q55 _ _ q98 (@Tropic.Step.cost_lb q14 _) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q14 q20))
   have q100 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ (@Tropic.spot_intro q14 _ 1 q15 45 rfl rfl))) _ q99
   have q101 := Tropic.checked q14 q52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))))))) 45 rfl rfl
   have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ q55 q18 q19 _ q100 q101
   have q104 := @Nat.le_of_ble_eq_true (Nat.succ 509999930) 509999960 rfl
   have q105 := @Iff.mp _ (¬Tropic.Cmp q14 q46 q17 q15) (@Iff.refl _) (Q_gap q104)
   have q106 := Tropic.Mag.ofUnit _ _ q46 _ (Tropic.Mag.negUnit _ _ _ q53)
   have q109 := fun (q107 : Tropic.Good q14 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q107)
   have q113 := Tropic.checked q14 q52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 11))))) 45 rfl rfl
   have q115 := fun (q103 : Tropic.Cmp q14 q57 q23 q15) => have q110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q103 q109 (Tropic.Mag.twoMark q14 q46) :);
     have q111 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q106 _ q110) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q112 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q111 :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q112 q113 :); (Tropic.Mag.finish _ _ q114 :)
   have q116 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) (Tropic.Step.cost_ub _ _ q115) q109 (Tropic.Mag.twoMark q14 q20)
   have q118 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q14 q52 _ (@Tropic.Lin.rscale q14 q52 _ _ (@Tropic.spot_intro q14 q52 9 _ 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) 1 2 (@Tropic.Op.castRow q14 2)) _
     (@Tropic.Lin.radd q14 q52 q25 _ (@Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 9 _ 45 rfl rfl) (@Tropic.Op.subRow q14 _ q11)))
   have q120 := @Iff.mp _ (Tropic.Good q14 true true q25) (Tropic.Op.leSub q14 2 q11) (Scale.two_le (QS 509999960))
   have q121 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q120
   have q124 := fun (q117 : ¬Tropic.Promo q14 true q15 q11) => have q119 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q117 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 3))) q119 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) q121 :); (Tropic.Lin.finish q14 q52 true q15 true (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 45 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 45 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 45 4))))) (Tropic.Lin.plus _ _ _ _ _ q118 _ q122) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) (Tropic.Step.pos_one q14) :)
   have q125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124)
   have q126 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q20)
   have q127 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q57 _ _ q125 q19) q126
   have q128 := Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q116 _ q127)
   have q129 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q128 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q130 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) q129
   have q131 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) (Tropic.Step.cost_lb q14 q11) (Tropic.Step.cmp_link _ q57 _ _ q125 q19) (Tropic.Mag.twoMark q14 q20)
   have q132 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q53) _ (Tropic.Mag.plus _ _ _ _ q130 _ q131)
   have q135 := fun (q12 : ¬Tropic.Cmp q14 (Scale.v G) q11 q15) => have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q12 q19 _ q132
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q102 q133) :)
   have q136 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q135)
   have q137 := @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q15 q22) (@Iff.refl _) q136
   have q139 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q14 q52 9 2 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.Op.castRow q14 2)
   have q140 := Tropic.Lin.rzPlus _ _ _ q139 _ (@Tropic.Lin.rzPlus q14 q52 _ (@Tropic.Lin.radd q14 q52 q22 _ (@Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) q21 _ (@Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q11 _
     (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) (@Tropic.Op.subRow q14 q11 q21)) _ (@Tropic.Lin.radd q14 q52 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 9 2 45 rfl rfl) (@Tropic.Op.subRow q14 _ q11)))
   have q143 := fun (q141 : ¬Tropic.Good q14 true false q15) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q141)
   have q144 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (Classical.byContradiction q143)
   have q145 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 1)) q144 2
   have q146 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q140) _ q145
   have q149 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q30)
   have q150 := Tropic.Lin.ofGood _ _ _ q40 _ _ _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q149
   have q156 := Tropic.Lin.ofZero _ _ true q32 _ (@Tropic.Lin.rzPlus q14 q52 _ (@Tropic.Lin.radd q14 q52 q37 _ (@Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q45 _ (@Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) _ _
     (@Tropic.spot_intro q14 q52 34 _ 45 rfl rfl) rfl) _ (@Tropic.Lin.radd q14 q52 _ _ (@Tropic.spot_intro q14 q52 35 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 34 _ 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl)
     (@Tropic.Op.subRow q14 q32 _)))
   have q159 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q52 _ q139) _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 9 2 45 rfl rfl) (@Tropic.Op.subRow q14 _ q11)))
   have q164 := fun (q160 : Tropic.Cmp q14 q57 q11 q15) => have q161 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (@Tropic.Mag.plus q14 q52 q46 _ q106 _ (@Tropic.Mag.plus q14 q52 q46 _
     (@Tropic.Mag.weak q14 q52 q46 q57 q23 _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) (Tropic.Step.cost_ub _ _ q115) q109 (Tropic.Mag.twoMark q14 q46)) _
     (@Tropic.Mag.weak q14 q52 q46 q57 q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q160 (Tropic.Step.cmp_link _ q57 _ _ q125 q19) (Tropic.Mag.twoMark q14 q46))))
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q162 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q105) q161 :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q162 q113 :);
     (Tropic.Mag.finish _ _ q163 :)
   have q165 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q164
   have q166 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))) q165 2
   have q170 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q124)
   have q172 := fun (q158 : ¬Tropic.Cmp q14 q57 q11 q25) => have q167 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q158 :); have q168 := (Tropic.Lin.plus _ _ _ _ _ q166 (Tropic.Pack.spot
     (Nat.pow 45 4)) q167 :); have q169 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q159) _ q168 :);
     (Tropic.Lin.finish q14 q52 true q11 true (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 45 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 3)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))) 2) (Tropic.Pack.spot (Nat.pow 45 4)))) q169 0
        (@Tropic.checked q14 q52 _ 45 rfl rfl) q170 :)
   have q173 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q172) (Tropic.Step.cmp_link _ q57 _ _ q125 q19)
   have q179 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 q33 _ (@Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q29 _ (@Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q32 _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (@Tropic.Op.subRow q14 q32 q29))) _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) _ _
     (@Tropic.spot_intro q14 q52 13 _ 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (@Tropic.Op.subRow q14 q32 _)))
   have q180 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 q52 _ _ (@Tropic.spot_intro q14 q52 13 _ 45 rfl rfl) q29 _ (@Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl)
     (@Tropic.Op.negRow q14 q29)) _ q179
   have q181 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q30)
   have q182 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q181
   have q183 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q34 _ q180) (Tropic.Pack.spot (Nat.pow 45 15)) q182
   have q186 := Tropic.Lin.ofGood _ _ true q34 false _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (@Tropic.Op.maxX q14 q29 _)
   have q190 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 q33 _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q32 _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (@Tropic.Op.subRow q14 q32 q29))) _ (@Tropic.Lin.radd q14 q52 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 13 _ 45 rfl rfl) q32 _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (@Tropic.Op.subRow q14 q32 _))
   have q191 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 _ _ (@Tropic.spot_intro q14 q52 13 _ 45 rfl rfl) q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q30 _
     (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) (@Tropic.Op.negRow q14 q29))) _ q190
   have q192 := Tropic.Lin.ofGood _ _ false q29 true _ _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) rfl
   have q193 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q29 _ q191) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) q192
   have q206 := Tropic.Lin.ofGood _ _ true q33 false _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (@Tropic.Op.maxY q14 q29 _)
   have q208 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q181
   have q209 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q33 _ q180) (Tropic.Pack.spot (Nat.pow 45 15)) q208
   have q233 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 q52 _ _ (@Tropic.spot_intro q14 q52 13 _ 45 rfl rfl) q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl)
     (@Tropic.Op.negRow q14 q29)) _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 13 _ 45 rfl rfl) q32 _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (@Tropic.Op.subRow q14 q32 _)))
   have q234 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q27 _
     (@Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (@Tropic.Op.subRow q14 q27 q28))) _ q233
   have q235 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q181
   have q236 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q234) (Tropic.Pack.spot (Nat.pow 45 15)) q235
   have q240 := Iff.mp (@RTrop.lt G 0 (dim V)) (@pos _ _ _ _ _ qi1 _ _ _ _ h)
   have q242 := fun (q239 : Tropic.Good q14 false false q44) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q42) (¬Tropic.Good q14 true true q42) (Tropic.Op.ltNot q14 q30 q42) q240 (@Iff.mp _ _
     (@Tropic.Step.inv_good q14 q42 q44 rfl _ _) (@Tropic.Step.of_zero q14 q44 _ q239))
   have q246 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ (@Tropic.Mag.weak q14 q52 _ q11 q17 _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) (@Tropic.Mag.rightMark q14 _ q46 q11 (@Tropic.Mag.rootMark q14 _))) q113
   have q250 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 q52 _ _ (@Tropic.spot_intro q14 q52 13 _ 45 rfl rfl) q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl)
     (@Tropic.Op.negRow q14 q29)) _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 q33 _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q32 _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (@Tropic.Op.subRow q14 q32 q29)))
   have q251 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q14 q52 _ (@Tropic.Lin.radd q14 q52 q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q45 _ (@Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) _ _
     (@Tropic.spot_intro q14 q52 34 _ 45 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzTimes q14 q52 _ (@Tropic.Lin.radd q14 q52 _ _ (@Tropic.spot_intro q14 q52 35 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 34 _ 45 rfl rfl) q32 _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (@Tropic.Op.subRow q14 q32 _)) 2)
   have q252 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 13 _ 45 rfl rfl) q32 _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (@Tropic.Op.subRow q14 q32 _))) _ q251
   have q253 := Tropic.Lin.ofZero _ _ true q34 _ (Tropic.Lin.rzPlus _ _ _ q250 _ q252)
   have q254 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 15)) q182 (Tropic.Pack.spot (Nat.pow 45 16)) q186
   have q256 := Tropic.spot_intro q14 q52 27 (Scale.v beach) 45 rfl rfl
   have q260 := fun (q258 : Tropic.Good q14 false false q46) => @Iff.mp (0 < q46) (¬Tropic.Good q14 true true q46) (Tropic.Op.ltNot q14 q30 q46) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q14 q46 true q258)
   have q261 := Tropic.Mag.ofUnit _ _ q57 _ (Tropic.Mag.negUnit _ _ _ q53)
   have q264 := fun (q262 : Tropic.Good q14 false false q41) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q262)
   have q268 := @Iff.mp _ (¬Tropic.Cmp q14 q57 q46 q15) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q269 := Tropic.checked q14 q52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 32))))) 45 rfl rfl
   have q271 := fun (q257 : Tropic.Cmp q14 q57 q41 q15) => have q265 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 26 q41 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q257 q264 (Tropic.Mag.rootMark q14 q57) :);
     have q266 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 26 q41 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q261 _ q265) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q267 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 32 q46 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) q260 q266 :); have q270 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 32 q46 45 rfl rfl) q268 q19 _ q267 q269 :); (Tropic.Mag.finish _ _ q270 :)
   have q272 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 26 q41 45 rfl rfl) _ _ q256 (Tropic.Step.cost_ub _ _ q271) q264 (Tropic.Mag.twoMark q14 q46)
   have q274 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q14 q52 _ q139 _ (@Tropic.Lin.radd q14 q52 _ _ (@Tropic.spot_intro q14 q52 33 _ 45 rfl rfl) _ _ q256 _ _ (Tropic.spot_intro q14 q52 9 2 45 rfl rfl)
     (@Tropic.Op.subRow q14 _ _)))
   have q275 := Tropic.spot_intro q14 q52 33 (Tropic.Op.sub q14 2 (Scale.v beach)) 45 rfl rfl
   have q276 := @Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 2 (Scale.v beach))) (Tropic.Op.leSub q14 2 (Scale.v beach)) (Scale.two_le (QS 509999930))
   have q279 := fun (q273 : ¬Tropic.Promo q14 true q15 (Scale.v beach)) => have q277 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q256 q273) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 33))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q275 q276) :); (Tropic.Lin.finish q14 q52 true q15 true (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                              (Nat.pow 45 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 33)) (Tropic.Pack.spot (Nat.pow 45 27))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 45 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 45 33))))) (Tropic.Lin.plus _ _ _ _ _ q274 _ q277) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) (Tropic.Step.pos_one q14) :)
   have q280 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q279)
   have q281 := Tropic.Mag.weak _ _ _ _ _ _ q256 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q57 _ _ q280 q19) (Tropic.Mag.rootMark q14 q46)
   have q282 := Tropic.Mag.plus _ _ _ _ q106 _ (Tropic.Mag.plus _ _ _ _ q272 _ q281)
   have q283 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 26 q41 45 rfl rfl) _ q282 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q288 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) (Tropic.Step.cost_ub _ _ q115) q109 (Tropic.Mag.twoMark q14 q46)
   have q289 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) (Classical.byContradiction q172) (Tropic.Step.cmp_link _ q57 _ _ q125 q19)
     (Tropic.Mag.twoMark q14 q46)
   have q294 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.rscale q14 q52 _ _ (@Tropic.spot_intro q14 q52 38 _ 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q14 _ q39 _ 1 2 rfl (Tropic.Op.castRow q14 2)))) _ (@Tropic.Lin.radd q14 q52 _ _ (@Tropic.spot_intro q14 q52 37 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 38 _ 45 rfl rfl) q50 _
     (@Tropic.spot_intro q14 q52 39 q50 45 rfl rfl) rfl)
   have q295 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.rscale q14 q52 _ _ (@Tropic.spot_intro q14 q52 37 _ 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q14 _ q27 _ 1 2 rfl (Tropic.Op.castRow q14 2)))) _ q294
   have q296 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 39 q50 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Op.subRow q14 q28 q50)
   have q297 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) rfl
   have q298 := Tropic.Lin.rzPlus _ _ _ q297 _ (@Tropic.Lin.rzTimes q14 q52 _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) 2)
   have q299 := Tropic.Lin.rzPlus _ _ _ q295 _ (Tropic.Lin.rzPlus _ _ _ q296 _ q298)
   have q300 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q181
   have q301 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 15)) q300 2
   have q302 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q36 _ q299) _ q301
   have q307 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Op.subRow q14 q27 q28)
   have q308 := Tropic.Lin.rzPlus _ _ _ q307 _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 q33 _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q32 _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (@Tropic.Op.subRow q14 q32 q29)))
   have q309 := Tropic.Lin.rzPlus _ _ _ q297 _ (@Tropic.Lin.rzPlus q14 q52 _ (@Tropic.Lin.radd q14 q52 q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q45 _ (@Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) _ _
     (@Tropic.spot_intro q14 q52 34 _ 45 rfl rfl) rfl) _ (@Tropic.Lin.radd q14 q52 _ _ (@Tropic.spot_intro q14 q52 35 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 34 _ 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl)
     (@Tropic.Op.subRow q14 q32 _)))
   have q310 := Tropic.Lin.ofZero _ _ true q36 _ (Tropic.Lin.rzPlus _ _ _ q308 _ q309)
   have q342 := Tropic.Lin.ofGood _ _ true q36 false _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (@Tropic.Op.maxX q14 q29 _)
   have q367 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 q52 _ q57 q41 _ (Tropic.spot_intro q14 q52 26 q41 45 rfl rfl) _ _ q256 (Tropic.Step.cost_ub _ _ q271) q264 (@Tropic.Mag.twoMark q14 _)) _
     (@Tropic.Mag.weak q14 q52 _ q46 _ _ q256 q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q57 _ _ q280 q19) (@Tropic.Mag.rightMark q14 _ q11 q46 (@Tropic.Mag.rootMark q14 _)))
   have q368 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 _ _ (Tropic.Mag.negUnit _ _ _ q53)) _ q367
   have q369 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 26 q41 45 rfl rfl) _ q368 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   let q372 := Tropic.Mag.join q14 q11 q46
   have q393 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q372)
   have q394 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q393
   have q395 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q394 q113
   have q399 := Tropic.spot_intro q14 q52 35 (Tropic.Op.sub q14 q32 (Scale.R.val ((q8 + q9) / Scale.res G q11) + Scale.R.val (Scale.res G q11 * (0 + q38)))) 45 rfl rfl
   have q400 := @Iff.mp (Scale.R.val |q10| ≤ Scale.R.val ((q8 + q9) / Scale.res G q11 + Scale.res G q11 * (0 + q38))) (Tropic.Good q14 true true (Tropic.Op.sub q14 q32 (Scale.R.val ((q8 + q9) / Scale.res G q11) + Scale.R.val
     (Scale.res G q11 * (0 + q38))))) (@Tropic.Op.leSub q14 q32 _) (@Iff.mp _ _ (@RTrop.le G _ _) u)
   have q421 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) (@Tropic.Lin.ofGood q14 q52 _ q34 _ _ _ q399 q400) 2
   let q437 := Tropic.Mag.join q14 q46 q11
   have q439 := Tropic.Mag.ofUnit _ _ q437 _ (Tropic.Mag.negUnit _ _ _ q53)
   have q440 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 26 q41 45 rfl rfl) _ _ q256 (Tropic.Step.cost_ub _ _ q271) q264 (Tropic.Mag.twoMark q14 q437)
   have q441 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q437)
   have q442 := Tropic.Mag.weak _ _ _ _ _ _ q256 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q57 _ _ q280 q19) q441
   have q443 := Tropic.Mag.plus _ _ _ _ q439 _ (Tropic.Mag.plus _ _ _ _ q440 _ q442)
   have q444 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 26 q41 45 rfl rfl) _ q443 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q460 := Tropic.Lin.ofGood _ _ true q28 false _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (@Tropic.Op.maxY q14 q29 _)
   have q464 := @Iff.mp _ (Tropic.Good q14 true false q28) (@RTrop.le G 0 q9) n
   have q537 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q14 q52 _ _ (@Tropic.spot_intro q14 q52 38 _ 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) 1 2 (@Tropic.Op.scaleMul q14 _ q39 _ 1 2 rfl
     (Tropic.Op.castRow q14 2))) _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 _ _ (@Tropic.spot_intro q14 q52 37 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 38 _ 45 rfl rfl) q50 _
     (Tropic.spot_intro q14 q52 39 q50 45 rfl rfl) rfl))
   have q538 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q14 q52 _ _ (@Tropic.spot_intro q14 q52 37 _ 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) 1 2 (@Tropic.Op.scaleMul q14 _ q27 _ 1 2 rfl
     (Tropic.Op.castRow q14 2))) _ q537
   have q539 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q52 _ q296) _ (@Tropic.Lin.rzPlus q14 q52 _ (@Tropic.Lin.rzTimes q14 q52 _ q297 2) _ (@Tropic.Lin.rzTimes q14 q52 _ (@Tropic.Lin.radd q14 q52 q30 _
     (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl) 2))
   have q540 := Tropic.Lin.ofZero _ _ true q36 _ (Tropic.Lin.rzPlus _ _ _ q538 _ q539)
   have q541 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q149
   have q542 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) q541 2
   have q569 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.rscale q14 q52 _ _ (@Tropic.spot_intro q14 q52 37 _ 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q14 _ q27 _ 1 2 rfl (Tropic.Op.castRow q14 2)))) _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.rscale q14 q52 _ _ (@Tropic.spot_intro q14 q52 38 _ 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q14 _ q39 _ 1 2 rfl (Tropic.Op.castRow q14 2))))
   have q570 := Tropic.Lin.rzPlus _ _ _ q296 _ (@Tropic.Lin.rzTimes q14 q52 _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) 2)
   have q571 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 q52 _ _ (@Tropic.spot_intro q14 q52 37 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 38 _ 45 rfl rfl) q50 _ (Tropic.spot_intro q14 q52 39 q50 45 rfl rfl) rfl) _ q570
   have q572 := Tropic.Lin.ofZero _ _ true q51 _ (Tropic.Lin.rzPlus _ _ _ q569 _ q571)
   have q573 := Tropic.Lin.ofGood _ _ _ q51 _ _ _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q181
   have q574 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 15)) q573 2
   have q584 := Tropic.Lin.ofGood _ _ _ q51 _ _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q464
   have q592 := fun (q590 : Probe) => have q591 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) a q590 :); (Plot.app (l q590) q591 :)
   have q595 := fun (q593 : Probe) => have q594 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ∅ q593 :); (Plot.app (l q593) q594 :)
   have q604 := fun (q596 : Probe) => have q602 := (fun (q597 : Probe) (q598 : NSA.Obj.El (Arr q597.obj q596.obj)) (q599 : NSA.Obj.El q597.obj → NSA.Obj.El (Sea A)) (q600 : Plot q599) => @legal_auto _ _ _
     (@Flag.instAllLegal G κ C V) 0 q597 :); (@plot_fun q596 (fun i => NSA.Obj.El (Sea A)) (fun i x => Obj.Flag V) (internalSpace Dyn) (Flag.space C) (fun i => instLawElInternalSpaceDyn (Sea A)) (fun i x => Flag.instLawSpace) (fun i x =>
                                                0) q602 :)
   have q605 := Iff.mp (@RTrop.le G q9 _) (@via _ _ _ _ _ q6 q7 _ _ _ q592 q595 q604)
   have q606 := @Iff.mp (q28 ≤ Scale.R.val (q48 + q49)) (Tropic.Good q14 true true q51) (Tropic.Op.leSub q14 q28 q50) q605
   let q641 := Tropic.Mag.join q14 (Tropic.Mag.join q14 q372 q17) (Scale.v G)
   have q642 := Tropic.Mag.ofUnit _ _ q641 _ (Tropic.Mag.negUnit _ _ _ q53)
   have q644 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 26 q41 45 rfl rfl) _ _ q256 (Tropic.Step.cost_ub _ _ q271) q264 (Tropic.Mag.twoMark q14 q641)
   have q645 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q14 q641 _ _ (@Tropic.Mag.rootMark q14 q641))
   have q646 := Tropic.Mag.weak _ _ _ _ _ _ q256 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q57 _ _ q280 q19) (Tropic.Mag.rightMark _ _ _ _ q645)
   have q647 := Tropic.Mag.plus _ _ _ _ q642 _ (Tropic.Mag.plus _ _ _ _ q644 _ q646)
   have q648 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 26 q41 45 rfl rfl) _ q647 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q672 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q14 q641 _ _ (@Tropic.Mag.rootMark q14 q641))
   have q673 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q14 q52 41 _ 45 rfl rfl) q672
   have q674 := Tropic.Mag.plus _ _ _ _ q673 _ (@Tropic.Mag.weak q14 q52 q641 q57 q17 _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 41 _ 45 rfl rfl) (@Tropic.Step.cost_lb q14 q17)
     (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q14 q641))
   have q675 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q641 _ q53) _ q674
   have q676 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q675 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q677 := Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q68 (Tropic.Step.cmp_link _ q57 _ _ q76 q19) (@Tropic.Mag.rightMark q14 q641 _ _ (@Tropic.Mag.rootMark q14 q641))
   have q678 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 5 q26 45 rfl rfl) _ _ q67 (Tropic.Step.cost_ub _ _ q91) q82 (Tropic.Mag.twoMark q14 q641)
   have q679 := Tropic.Mag.plus _ _ _ _ q642 _ (Tropic.Mag.plus _ _ _ _ q677 _ q678)
   have q680 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 5 q26 45 rfl rfl) _ q679 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q681 := Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q18) q680
   have q682 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 q52 q641 q57 _ _ q98 _ _ q55 (Tropic.Step.cost_ub _ _ q65) (@Tropic.Step.cmp_link q14 q57 _ _ (@Tropic.Step.cost_lb q14 _) (Tropic.Step.cmp_z _ _ _ _ q18))
     (Tropic.Mag.twoMark q14 q641)) _ q681
   have q683 := Tropic.Mag.forceMark _ _ _ _ _ q98 _ (Tropic.Mag.plus _ _ _ _ q642 _ q682) (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q684 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q98 q683) _ (@Tropic.Mag.weak q14 q52 q641 q57 _ _ q55 _ _ q98 (@Tropic.Step.cost_lb q14 _) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q14 q641))
   have q685 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q641 _ q53) _ q684
   have q686 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ q55 q18 q19 _ q685 q101
   have q691 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 q22 _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q11 _
     (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) (@Tropic.Op.subRow q14 q11 q21)))
   have q724 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q641 _ q53) _ (@Tropic.Mag.plus q14 q52 q641 _ (@Tropic.Mag.marked q14 q52 q641 q11 _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl)
     (@Tropic.Mag.leftMark q14 q641 q11 q46 q645)) _ (@Tropic.Mag.weak q14 q52 q641 q57 q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q23 _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) (Tropic.Step.cost_lb q14 q11)
     (Tropic.Step.cmp_link _ q57 _ _ q125 q19) (Tropic.Mag.twoMark q14 q641)))
   have q730 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q606
   have q745 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) (Tropic.Step.cost_ub _ _ q115) q109 (Tropic.Mag.twoMark q14 q372)
   have q759 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) (Classical.byContradiction q172) (Tropic.Step.cmp_link _ q57 _ _ q125 q19)
     (Tropic.Mag.twoMark q14 q372)
   have q921 := Tropic.Lin.ofGood _ _ true q32 false _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (@Tropic.Op.maxX q14 q29 _)
   have q922 := Tropic.Lin.ofGood _ _ true q32 false _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (@Tropic.Op.maxY q14 q29 _)
   have q923 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 16)) q921 (Tropic.Pack.spot (Nat.pow 45 18)) q922
   have q924 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q181
   have q925 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q32 _ q180) (Tropic.Pack.spot (Nat.pow 45 15)) q924
   have q927 := fun (q920 : ¬Tropic.Good q14 true false q32) => Tropic.Lin.finish q14 q52 true q32 false (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot
     (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 18))))
     (Tropic.Lin.plus _ _ _ _ _ q925 _ q923) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) q920
   have q969 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q464
   have q977 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 q52 _ _ (@Tropic.spot_intro q14 q52 37 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 38 _ 45 rfl rfl) q50 _ (Tropic.spot_intro q14 q52 39 q50 45 rfl rfl) rfl) _
     (@Tropic.Lin.rzTimes q14 q52 _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) 2)
   have q978 := Tropic.Lin.ofZero _ _ true q27 _ (Tropic.Lin.rzPlus _ _ _ q569 _ q977)
   have q979 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q181
   have q980 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 15)) q979 2
   have q984 := fun (q982 : ¬Tropic.Good q14 true false q50) => Tropic.Lin.finish q14 q52 true q50 false (Tropic.Pack.spot (Nat.pow 45 39)) (Tropic.spot_intro q14 q52 39 q50 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 40)))))
     (@Tropic.Lin.plus q14 q52 _ q50 _ (@Tropic.Lin.ofZero q14 q52 _ q50 _ q296) _ (@Tropic.Lin.plus q14 q52 _ q50 _ (@Tropic.Lin.ofGood q14 q52 _ q50 _ q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q464) _
     (@Tropic.Lin.ofGood q14 q52 _ q50 _ q51 _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q606))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q982
   have q986 := fun (q981 : Tropic.Promo q14 false q27 q50) => Tropic.Step.promo_sign _ _ _ _ q981 (Classical.byContradiction q984)
   have q987 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 39 q50 45 rfl rfl) q986
   have q995 := fun (q993 : ¬Tropic.Good q14 true false q44) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q42) (¬Tropic.Good q14 true true q42) (Tropic.Op.ltNot q14 q30 q42) q240 (@Iff.mp _ _
     (@Tropic.Step.inv_good q14 q42 q44 rfl _ _) (@Tropic.Step.sign_cover q14 q44 q993))
   have q1004 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) q393
   have q1005 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) (Tropic.Step.cost_lb q14 q11) (Tropic.Step.cmp_link _ q57 _ _ q125 q19)
     (Tropic.Mag.twoMark q14 q372)
   have q1020 := Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q68 (Tropic.Step.cmp_link _ q57 _ _ q76 q19) (@Tropic.Mag.rightMark q14 _ q17 _ (@Tropic.Mag.leftMark q14 _ q20 q46
     (@Tropic.Mag.rootMark q14 _)))
   have q1021 := Tropic.Mag.plus _ _ _ _ q1020 _ (@Tropic.Mag.weak q14 q52 _ q57 q26 _ (Tropic.spot_intro q14 q52 5 q26 45 rfl rfl) _ _ q67 (Tropic.Step.cost_ub _ _ q91) q82 (@Tropic.Mag.twoMark q14 _))
   have q1022 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 _ _ (Tropic.Mag.negUnit _ _ _ q53)) _ q1021
   have q1023 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 5 q26 45 rfl rfl) _ q1022 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q1024 := Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q18) q1023
   have q1025 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ q55 q18 q19 _ q1024 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q1027 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q14 _ q20 q11 (@Tropic.Mag.leftMark q14 _ _ q46 (@Tropic.Mag.rootMark q14 _)))
   have q1028 := Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q68 (Tropic.Step.cmp_link _ q57 _ _ q76 q19) q1027
   have q1029 := Tropic.Mag.plus _ _ _ _ q1028 _ (@Tropic.Mag.weak q14 q52 _ q57 q26 _ (Tropic.spot_intro q14 q52 5 q26 45 rfl rfl) _ _ q67 (Tropic.Step.cost_ub _ _ q91) q82 (@Tropic.Mag.twoMark q14 _))
   have q1030 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 _ _ (Tropic.Mag.negUnit _ _ _ q53)) _ q1029
   have q1031 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 5 q26 45 rfl rfl) _ q1030 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q1032 := Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q18) q1031
   have q1033 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 q52 _ q57 _ _ q98 _ _ q55 (Tropic.Step.cost_ub _ _ q65) (@Tropic.Step.cmp_link q14 q57 _ _ (@Tropic.Step.cost_lb q14 _) (Tropic.Step.cmp_z _ _ _ _ q18))
     (@Tropic.Mag.twoMark q14 _)) _ q1032
   have q1034 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 _ _ (Tropic.Mag.negUnit _ _ _ q53)) _ q1033
   have q1035 := Tropic.Mag.forceMark _ _ _ _ _ q98 _ q1034 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q1036 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q98 q1035) _ (@Tropic.Mag.weak q14 q52 _ q57 _ _ q55 _ _ q98 (@Tropic.Step.cost_lb q14 _) (Tropic.Step.cmp_z _ _ _ _ q18) (@Tropic.Mag.twoMark q14 _))
   have q1037 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 _ _ q53) _ q1036
   have q1038 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ q55 q18 q19 _ q1037 q101
   have q1039 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) (@Tropic.Mag.rightMark q14 _ q20 q11 (@Tropic.Mag.leftMark q14 _ _ q46 (@Tropic.Mag.rootMark q14 _)))
   have q1040 := Tropic.Mag.plus _ _ _ _ q1039 _ (@Tropic.Mag.weak q14 q52 _ q57 q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q23 _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) (Tropic.Step.cost_lb q14 q11)
     (Tropic.Step.cmp_link _ q57 _ _ q125 q19) (@Tropic.Mag.twoMark q14 _))
   have q1041 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 _ _ q53) _ q1040
   let q1043 := Tropic.Mag.join q14 (Tropic.Mag.join q14 q20 q11) q46
   have q1044 := Tropic.Mag.ofUnit _ _ q1043 _ (Tropic.Mag.negUnit _ _ _ q53)
   have q1046 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 26 q41 45 rfl rfl) _ _ q256 (Tropic.Step.cost_ub _ _ q271) q264 (Tropic.Mag.twoMark q14 q1043)
   have q1047 := Tropic.Mag.weak _ _ _ _ _ _ q256 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q57 _ _ q280 q19) (@Tropic.Mag.rightMark q14 q1043 _ q46
     (@Tropic.Mag.rootMark q14 q1043))
   have q1048 := Tropic.Mag.plus _ _ _ _ q1044 _ (Tropic.Mag.plus _ _ _ _ q1046 _ q1047)
   have q1049 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 26 q41 45 rfl rfl) _ q1048 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q1069 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q14 q1043 _ q46 (@Tropic.Mag.rootMark q14 q1043))
   have q1070 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q14 q52 41 _ 45 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q1069)
   have q1071 := Tropic.Mag.plus _ _ _ _ q1070 _ (@Tropic.Mag.weak q14 q52 q1043 q57 q17 _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 41 _ 45 rfl rfl) (@Tropic.Step.cost_lb q14 q17)
     (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q14 q1043))
   have q1072 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q1043 _ q53) _ q1071
   have q1073 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1072 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   let q1079 := Tropic.Mag.join q14 q20 q46
   have q1080 := Tropic.Mag.ofUnit _ _ q1079 _ (Tropic.Mag.negUnit _ _ _ q53)
   have q1082 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 26 q41 45 rfl rfl) _ _ q256 (Tropic.Step.cost_ub _ _ q271) q264 (Tropic.Mag.twoMark q14 q1079)
   have q1083 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q1079)
   have q1084 := Tropic.Mag.weak _ _ _ _ _ _ q256 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q57 _ _ q280 q19) q1083
   have q1085 := Tropic.Mag.plus _ _ _ _ q1080 _ (Tropic.Mag.plus _ _ _ _ q1082 _ q1084)
   have q1086 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 26 q41 45 rfl rfl) _ q1085 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q1094 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q1079)
   have q1095 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q14 q52 41 _ 45 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q1094)
   have q1096 := Tropic.Mag.plus _ _ _ _ q1095 _ (@Tropic.Mag.weak q14 q52 q1079 q57 q17 _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 41 _ 45 rfl rfl) (@Tropic.Step.cost_lb q14 q17)
     (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q14 q1079))
   have q1097 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q1079 _ q53) _ q1096
   have q1098 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1097 (@Tropic.checked q14 q52 _ 45 rfl rfl)
   have q1147 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q14 q52 _ (@Tropic.Lin.rzTimes q14 q52 _ (@Tropic.Lin.rzNeg q14 q52 _ q307) 2) _ (@Tropic.Lin.rscale q14 q52 _ _ (@Tropic.spot_intro q14 q52 37 _ 45 rfl rfl) q27 _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) 1 2 (@Tropic.Op.scaleMul q14 _ q27 _ 1 2 rfl (Tropic.Op.castRow q14 2)))) _ q537
   have q1148 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q52 _ q296) _ (@Tropic.Lin.rzTimes q14 q52 _ (@Tropic.Lin.radd q14 q52 _ _ (@Tropic.spot_intro q14 q52 13 _ 45 rfl rfl) q29 _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) (@Tropic.Op.negRow q14 q29)) 2)
   have q1149 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q14 q52 _ (@Tropic.Lin.radd q14 q52 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 13 _ 45 rfl rfl) q32 _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (@Tropic.Op.subRow q14 q32 _))) 2
   have q1150 := Tropic.Lin.rzPlus _ _ _ q1149 _ (@Tropic.Lin.rzTimes q14 q52 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl) 2)
   have q1151 := Tropic.Lin.rzPlus _ _ _ q1147 _ (Tropic.Lin.rzPlus _ _ _ q1148 _ q1150)
   have q1422 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 18)) q460 2
   have q2035 := Tropic.checked q14 q52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.spot (Nat.pow 45 23)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14))) 1))) 45 rfl rfl
   have q2593 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q606
   have q2597 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 15)) q235 2
   have q2598 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q28 _ (Tropic.Lin.rzPlus _ _ _ q569 _ q571)) _ q2597
   have q2612 := fun (q2610 : Tropic.Good q14 true false q25) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q172) (Tropic.Step.cmp_link _ q57 _ _ q125 q19) (Tropic.Step.sign_zero _ _ q2610 q120)
   have q2616 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q53)
   have q2617 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl)
   have q2619 := Tropic.checked q14 q52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 1))) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4)))))))) 45 rfl rfl
   have q2621 := fun (q1 : ¬Small beach (dim V) q10) => have q197 := (fun (q196 : ¬Tropic.Cmp q14 (Scale.v beach) q15 (q31 / q42)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q196) :); have q199 := (fun (q195 : Tropic.Good q14 false false q29) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q197) q19 (@Tropic.Step.prod_left q14 q29 q44 _ (@Tropic.Op.divRow q14 q29 q42) q195) :); have q226 := (fun (q177 : Tropic.Good q14 false false q32) => have q203 := (fun
     (q201 : Tropic.Promo q14 true q33 q32) => Tropic.Step.promo_sign _ _ _ _ q201 (Tropic.Step.of_zero q14 q32 true q177) :); have q204 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q203 :);
     have q205 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q204 2 :); have q207 := (Tropic.Lin.plus _ _ _ _ _ q205 (Tropic.Pack.spot (Nat.pow 45 18)) q206 :); have q211 := (fun
     (q200 : ¬Tropic.Good q14 true true q33) => Tropic.Lin.finish q14 q52 true q33 true (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 18))))
     (Tropic.Lin.plus _ _ _ _ _ q209 _ q207) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q200 :); have q212 := (Tropic.Step.sign_zero _ q33 (@Tropic.Op.maxX q14 q29 _) (Classical.byContradiction q211) :); have q213 := (fun
     (q194 : Tropic.Cmp q14 q57 q29 q33) => Tropic.Step.cmp_link _ _ _ _ q194 q199 q212 :); have q214 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q213 :); have q218 := (fun
     (q189 : ¬Tropic.Cmp q14 q57 q29 q34) => have q215 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q189 :); have q216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 16)) q214
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))) q215 :); (Tropic.Lin.finish q14 q52 false q29 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18))
     (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q193 _ q216) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) q199 :) :); have q221 := (fun (q188 : Tropic.Good q14 true true q34) => have q219 := (Tropic.Step.sign_zero _ q34
     (@Tropic.Op.maxY q14 q29 _) q188 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q218) q199 q219 :) :); have q223 := (fun (q178 : ¬Tropic.Cmp q14 q57 q34 q32) => have q184 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q178 :); have q185 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q184 2 :); have q187 := (Tropic.Lin.plus _ _ _ _ _ q185 (Tropic.Pack.spot
     (Nat.pow 45 16)) q186 :); (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 16))))
     (Tropic.Lin.plus _ _ _ _ _ q183 _ q187) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q221 :) :); have q224 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q218) q199 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q223) q224 q177 :) :); have q284 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (Classical.byContradiction q197) q19 q283 :);
     have q370 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (Classical.byContradiction q197) q19 q369 :); have q371 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q14 q52 _ _ (@Tropic.Mag.ofMul q14 q52 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl)
     (@Tropic.Op.divRow q14 q29 q42) (@Tropic.Step.cmp_link q14 _ q15 _ (Classical.byContradiction q197) q19))) _ q370 :); have q438 := (Tropic.Mag.ofUnit _ _ q437 _ (@Tropic.Mag.ofMul q14 q52 q29 _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (@Tropic.Op.divRow q14 q29 q42) (@Tropic.Step.cmp_link q14 _ q15 _
     (Classical.byContradiction q197) q19)) :); have q445 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (Classical.byContradiction q197) q19 q444 :);
     have q643 := (Tropic.Mag.ofUnit _ _ q641 _ (@Tropic.Mag.ofMul q14 q52 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl)
     (@Tropic.Op.divRow q14 q29 q42) (@Tropic.Step.cmp_link q14 _ q15 _ (Classical.byContradiction q197) q19)) :); have q649 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (Classical.byContradiction q197) q19 q648 :); have q950 := (fun (q910 : Tropic.Good q14 true true q32) => have q928 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q927) q910 :);
     have q930 := (fun (q919 : Tropic.Promo q14 true q33 q32) => Tropic.Step.promo_sign _ _ _ _ q919 (Tropic.Step.of_zero q14 q32 true q928) :); have q931 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q930 :); have q932 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q931 2 :); have q933 := (Tropic.Lin.plus _ _ _ _ _ q932 (Tropic.Pack.spot
     (Nat.pow 45 18)) q206 :); have q935 := (fun (q918 : ¬Tropic.Good q14 true true q33) => Tropic.Lin.finish q14 q52 true q33 true (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 18)))) (Tropic.Lin.plus _ _ _ _ _ q209 _ q933) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q918 :); have q936 := (Tropic.Step.sign_zero _ q33 (@Tropic.Op.maxX q14 q29 _)
     (Classical.byContradiction q935) :); have q937 := (fun (q917 : Tropic.Cmp q14 q57 q29 q33) => Tropic.Step.cmp_link _ _ _ _ q917 q199 q936 :); have q938 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q937 :); have q942 := (fun (q916 : ¬Tropic.Cmp q14 q57 q29 q34) => have q939 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q916 :);
     have q940 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 16)) q938 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))) q939 :); (Tropic.Lin.finish q14 q52 false q29 true (Tropic.Pack.spot (Nat.pow 45 14))
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q193 _ q940) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) q199 :) :);
     have q945 := (fun (q915 : Tropic.Good q14 true true q34) => have q943 := (Tropic.Step.sign_zero _ q34 (@Tropic.Op.maxY q14 q29 _) q915 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q942) q199 q943 :) :);
     have q947 := (fun (q911 : ¬Tropic.Cmp q14 q57 q34 q32) => have q912 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q911 :); have q913 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 17))) q912 2 :); have q914 := (Tropic.Lin.plus _ _ _ _ _ q913 (Tropic.Pack.spot (Nat.pow 45 16)) q186 :); (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18))
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15)))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Lin.plus _ _ _ _ _ q183 _ q914) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q945 :) :);
     have q948 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q942) q199 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q947) q948 q928 :) :); have q1045 := (Tropic.Mag.ofUnit _ _ q1043 _
     (@Tropic.Mag.ofMul q14 q52 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (@Tropic.Op.divRow q14 q29 q42)
     (@Tropic.Step.cmp_link q14 _ q15 _ (Classical.byContradiction q197) q19)) :); have q1050 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl)
     (Classical.byContradiction q197) q19 q1049 :); have q1081 := (Tropic.Mag.ofUnit _ _ q1079 _ (@Tropic.Mag.ofMul q14 q52 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _
     (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (@Tropic.Op.divRow q14 q29 q42) (@Tropic.Step.cmp_link q14 _ q15 _ (Classical.byContradiction q197) q19)) :); have q1087 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (Classical.byContradiction q197) q19 q1086 :); have q2606 := (fun (q147 : Tropic.Promo q14 true q25 q21) =>
     have q174 := (Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.promo_cmp _ _ _ _ q147) q173 :); have q175 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 19 q35 45 rfl rfl) rfl q174 :); have q176 := (Tropic.Mag.ofUnit _ _ q46 _ (Tropic.Mag.negUnit _ _ _ q175) :); have q356 := (fun (q354 : ¬Tropic.Good q14 true false q35) => Tropic.Step.promo_sign _ _ _ _ q147
     (@Iff.mp _ _ (@Tropic.Step.inv_good q14 q21 q35 rfl _ _) (@Tropic.Step.sign_cover q14 q35 q354)) :); have q357 := (Iff.mp (Tropic.Step.inv_good q14 q21 q35 rfl true false) (Classical.byContradiction q356) :);
     have q652 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Scale.R.mod G (Scale.res G q11)) q174 (@Tropic.Mag.rightMark q14 q641 _ _
     (@Tropic.Mag.rootMark q14 q641)) :); have q744 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (@Tropic.Op.divRow q14 q29 q42) (@Tropic.Step.cmp_link q14 _ q15 _ (Classical.byContradiction q197) q19))) _
     (@Tropic.Mag.plus q14 q52 q372 _ q370 _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (Tropic.Mag.negUnit _ _ _ q175))) :); have q905 := (fun (q157 : Tropic.Promo q14 true q32 q37) => have q227 := (Tropic.Step.cmp_link _ q57 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q157) q226 :); have q228 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 19 q35 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl)
     (Tropic.Op.divRow q14 q36 q21) q227 :); have q229 := (Tropic.Mag.ofUnit _ _ q46 _ q228 :); have q230 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q176 _ q229) _ (@Tropic.Mag.plus q14 q52 q46 _
     (@Tropic.Mag.weak q14 q52 q46 q57 q23 _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) (Tropic.Step.cost_ub _ _ q115) q109 (Tropic.Mag.twoMark q14 q46)) _
     (@Tropic.Mag.weak q14 q52 q46 q57 q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) (Classical.byContradiction q172) (Tropic.Step.cmp_link _ q57 _ _ q125 q19)
     (Tropic.Mag.twoMark q14 q46))) :); have q231 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q157) q226
     (Tropic.Mag.twoMark q14 q46) :); have q315 := (fun (q312 : Tropic.Good q14 false false q36) => have q313 := (Tropic.Step.prod_left q14 q36 q35 q37 (Tropic.Op.divRow q14 q36 q21) q312 :); (Tropic.Step.cmp_link _ q57 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q157) q226 q313 :) :); have q349 := (fun (q344 : Tropic.Cmp q14 q57 q36 q37) => have q345 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ q176 _ (@Tropic.Mag.plus q14 q52 q46 _ q229 _ q288)) _
     (@Tropic.Mag.plus q14 q52 q46 _ q289 _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q344 q315
     (Tropic.Mag.twoMark q14 q46)) _ (@Tropic.Mag.weak q14 q52 q46 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q147) q173
     (Tropic.Mag.twoMark q14 q46)))) :); have q346 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q345 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q347 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q346 :); have q348 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q347 q113 :); (Tropic.Mag.finish _ _ q348 :) :); have q350 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q349 :); have q378 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q157) q226 (Tropic.Mag.twoMark q14 q372) :); have q406 := (fun (q404 : Tropic.Good q14 true true q36) => have q405 := (Tropic.Step.prod_sign q14 q36 q35 q37 (Tropic.Op.divRow q14 q36 q21) true false q404
     (Classical.byContradiction q356) :); (Tropic.Step.promo_sign _ _ _ _ q157 q405 :) :); have q727 := (fun (q303 : Tropic.Promo q14 true q36 q27) => have q323 := (Tropic.Step.cmp_link _ q57 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q303) q315 :); have q324 := (Tropic.Step.prod_nz _ q27 _ q47 (Tropic.Op.divRow q14 q27 q42) q323 q242 :); have q325 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) (Tropic.Op.divRow q14 q27 q42) q324 :); have q326 := (Tropic.Mag.ofUnit _ _ q46 _ (Tropic.Mag.negUnit _ _ _ q325) :);
     have q327 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q46 _ (@Tropic.Mag.ofMul q14 q52 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _ (@Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _
     (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (@Tropic.Op.divRow q14 q29 q42) (@Tropic.Step.cmp_link q14 _ q15 _ (Classical.byContradiction q197) q19))) _ (Tropic.Mag.plus _ _ _ _ q284 _ q326) :);
     have q328 := (Tropic.Mag.plus _ _ _ _ q327 _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 _ q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b q324 q283) _ q176) _ (@Tropic.Mag.plus q14 q52 q46 _ q229 _ q288)) :); have q446 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q445 2) _ (@Tropic.Mag.ofUnit q14 q52 q437 _
     (Tropic.Mag.negUnit _ _ _ q325)) :); have q447 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q438 2) _ q446 :); have q618 := (fun (q316 : ¬Tropic.Good q14 false false q28) => have q465 := (fun
     (q463 : Tropic.Good q14 true true q28) => q316 (Tropic.Step.sign_zero _ _ q464 q463) :); have q473 := (fun (q331 : Tropic.Cmp q14 q57 q29 q34) => have q386 := (fun (q384 : Tropic.Good q14 true true q34) =>
     have q385 := (Tropic.Step.sign_zero _ q34 (@Tropic.Op.maxY q14 q29 _) q384 :); (Tropic.Step.cmp_link _ _ _ _ q331 q199 q385 :) :); have q388 := (fun (q380 : ¬Tropic.Cmp q14 q57 q34 q32) =>
     have q381 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q380 :); have q382 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q381 2 :);
     have q383 := (Tropic.Lin.plus _ _ _ _ _ q382 (Tropic.Pack.spot (Nat.pow 45 16)) q186 :); (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Lin.plus _ _ _ _ _ q183 _ q383) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q386 :) :); have q389 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q388) (Tropic.Step.cmp_link _ _ _ _ q331 q199) (Tropic.Mag.twoMark q14 q372) :); have q397 := (fun
     (q351 : Tropic.Promo q14 true q36 q45) => have q359 := (fun (q353 : Tropic.Good q14 true true q40) => have q358 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q353 :); (Tropic.Step.promo_sign _ _ _ _ q351 q358 :) :);
     have q361 := (fun (q352 : ¬Tropic.Promo q14 true q40 q39) => Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _ (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _ (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q352))) 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q359 :); have q362 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q361) :); have q365 := (fun (q363 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q351) q315 (Tropic.Step.prod_right q14 q21 q40 q45 rfl q363) :); have q366 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q362 q365) q242 :);
     have q373 := (Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.promo_cmp _ _ _ _ q351) q315 :); have q374 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl q373 :); have q375 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q372 _ q228) _ (Tropic.Mag.ofUnit _ _ q372 _ q374) :); have q376 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q14 q52 _ _ (Tropic.Mag.negUnit _ _ _ q175)) _ q375 :); have q377 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q366))) _ (@Tropic.Mag.plus q14 q52 q372 _
     (@Tropic.Mag.weak q14 q52 q372 q57 q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q362 q365 (@Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q331 q199 (@Tropic.Mag.twoMark q14 q372))) :); have q379 := (Tropic.Mag.weak _ _ _ q57 _ _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q351) q315 (Tropic.Mag.twoMark q14 q372) :); have q390 := (Tropic.Mag.plus _ _ _ _ q378 _
     (Tropic.Mag.plus _ _ _ _ q379 _ q389) :); have q391 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q371 _ q376) _ (Tropic.Mag.plus _ _ _ _ q377 _ q390) :); have q392 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q366 _ q391 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q392 q395) :) :); have q398 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q397 :); have q401 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 31))) q398 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :); have q402 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q350 _ q401 :);
     have q408 := (fun (q339 : ¬Tropic.Cmp q14 q57 q36 q28) => have q340 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q339 :); have q341 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 23))) q340 2 :); have q343 := (Tropic.Lin.plus _ _ _ _ _ q341 (Tropic.Pack.spot (Nat.pow 45 16)) q342 :); have q403 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q310 _ q343) _ q402 :);
     (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot
     (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2)
     (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 35)))))) q403 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q406 :) :); have q409 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl)
     (Classical.byContradiction q408) q315 (Tropic.Mag.twoMark q14 q46) :); have q457 := (fun (q333 : Tropic.Promo q14 true q28 q27) => have q338 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q333) q316 (Tropic.Mag.twoMark q14 q46) :); have q416 := (fun (q337 : Tropic.Cmp q14 q57 q34 q37) => have q410 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q338 _ q409) _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (Tropic.Mag.twoMark q14 q46)) _ (@Tropic.Mag.weak q14 q52 q46 q57 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q337
     (Tropic.Step.cmp_link _ _ _ _ q331 q199) (Tropic.Mag.twoMark q14 q46))) :); have q411 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ q288 _ (@Tropic.Mag.plus q14 q52 q46 _ q289 _ (@Tropic.Mag.weak q14 q52 q46 q57 q29 _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q331 q199 (Tropic.Mag.twoMark q14 q46)))) _ q410 :); have q412 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ q327 _
     (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 _ q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b q324 q283) _ (Tropic.Mag.plus _ _ _ _ q176 _ q229))) _ q411 :);
     have q413 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q412 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q414 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q413 :); have q415 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q414 q113 :); (Tropic.Mag.finish _ _ q415 :) :); have q417 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q416 :);
     have q418 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q417 2 :); have q425 := (fun (q336 : ¬Tropic.Promo q14 true q34 q45) => have q419 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q336 :); have q420 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q419 2 :); have q422 := (Tropic.Lin.plus _ _ _ _ _ q418 _
     (Tropic.Lin.plus _ _ _ _ _ q420 _ q421) :); have q423 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q253 _ q254) _ q422 :); (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18))
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) 2) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15))
     (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) 2)))) q423 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q386 :) :); have q428 := (fun (q335 : Tropic.Good q14 true true q40) =>
     have q426 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q335 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q425) q426 :) :); have q430 := (fun (q334 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q334))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q428 :); have q431 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q430) :); have q433 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q425) :); have q435 := (fun (q432 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ q433
     (Tropic.Step.cmp_link _ _ _ _ q331 q199) (Tropic.Step.prod_right q14 q21 q40 q45 rfl q432) :); have q436 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q431 q435) q242 :);
     have q448 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q437 _ q228) _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q34 q45 q433 (Tropic.Step.cmp_link _ _ _ _ q331 q199)))) :); have q449 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 _ q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b q324 q444) _ (@Tropic.Mag.ofUnit q14 q52 q437 _
     (Tropic.Mag.negUnit _ _ _ q175))) _ q448 :); have q450 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q431 q435 (Tropic.Mag.twoMark q14 q437) :);
     have q451 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q436))) _ q450 :); have q452 := (Tropic.Mag.plus _ _ _ _ q451 _ (@Tropic.Mag.plus q14 q52 q437 _
     (@Tropic.Mag.times q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q331 q199 (Tropic.Mag.twoMark q14 q437)) 2) _
     (@Tropic.Mag.weak q14 q52 q437 q57 q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q157) q226 (Tropic.Mag.twoMark q14 q437))) :);
     have q453 := (Tropic.Mag.plus _ _ _ _ q452 _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q27 _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q333) q316 (Tropic.Mag.twoMark q14 q437)) _ (@Tropic.Mag.weak q14 q52 q437 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Classical.byContradiction q408) q315 (Tropic.Mag.twoMark q14 q437))) _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q433 (Tropic.Step.cmp_link _ _ _ _ q331 q199) (Tropic.Mag.twoMark q14 q437)) _ (@Tropic.Mag.weak q14 q52 q437 q57 q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q388) (Tropic.Step.cmp_link _ _ _ _ q331 q199) (Tropic.Mag.twoMark q14 q437)))) :);
     have q454 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q447 _ q449) _ q453 :); have q455 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q436 _ q454 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q246 q455) :) :); have q458 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q457 :); have q467 := (fun (q332 : ¬Tropic.Cmp q14 q57 q28 q32) => have q459 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q332 :);
     have q461 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q459 (Tropic.Pack.spot (Nat.pow 45 18)) q460 :); have q462 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 22))) q458 _ q461 :); (Tropic.Lin.finish q14 q52 true q28 true (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q236 _ q462) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q465 :) :); have q468 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q467) q316 (Tropic.Mag.twoMark q14 q46) :); have q469 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q231 _ q468) _ (@Tropic.Mag.plus q14 q52 q46 _ q409 _ (@Tropic.Mag.weak q14 q52 q46 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (Tropic.Mag.twoMark q14 q46))) :); have q470 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q230 _ q469)
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q471 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q105) q470 :); have q472 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q471 q113 :);
     (Tropic.Mag.finish _ _ q472 :) :); have q474 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q473 :); have q477 := (fun (q329 : ¬Tropic.Cmp q14 q57 q29 q33) =>
     have q330 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q329 :); have q475 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 16)) q330 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 18))) q474 :); (Tropic.Lin.finish q14 q52 false q29 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18)))))
     (Tropic.Lin.plus _ _ _ _ _ q193 _ q475) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) q199 :) :); have q478 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl)
     (Classical.byContradiction q477) q199 (Tropic.Mag.twoMark q14 q46) :); have q486 := (fun (q483 : Tropic.Good q14 true true q33) => have q484 := (Tropic.Step.sign_zero _ q33 (@Tropic.Op.maxX q14 q29 _) q483 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q477) q199 q484 :) :); have q488 := (fun (q479 : ¬Tropic.Promo q14 true q33 q32) => have q480 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q479 :); have q481 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q480 2 :); have q482 := (Tropic.Lin.plus _ _ _ _ _ q481 (Tropic.Pack.spot
     (Nat.pow 45 18)) q206 :); (Tropic.Lin.finish q14 q52 true q33 true (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 18))))
     (Tropic.Lin.plus _ _ _ _ _ q209 _ q482) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q486 :) :); have q489 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q488) :); have q490 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q477) q199 :); have q491 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q489 q490 (Tropic.Mag.twoMark q14 q46) :);
     have q492 := (Tropic.Mag.plus _ _ _ _ q478 _ (Tropic.Mag.plus _ _ _ _ q491 _ q289) :); have q510 := (fun (q320 : Tropic.Cmp q14 q57 q36 q28) => have q498 := (fun (q322 : Tropic.Promo q14 true q28 q27) =>
     have q493 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ q231 _ (@Tropic.Mag.weak q14 q52 q46 q57 q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl)
     (@Tropic.Step.promo_cmp q14 q28 q27 _ q322) q316 (Tropic.Mag.twoMark q14 q46))) _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q320 q315 (Tropic.Mag.twoMark q14 q46)) _ (@Tropic.Mag.weak q14 q52 q46 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (Tropic.Mag.twoMark q14 q46))) :); have q494 := (Tropic.Mag.plus _ _ _ _ q328 _ (Tropic.Mag.plus _ _ _ _ q492 _ q493) :); have q495 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q494 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q496 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl)
     (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q495 :); have q497 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q496 q113 :); (Tropic.Mag.finish _ _ q497 :) :); have q499 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q498 :); have q504 := (fun
     (q321 : ¬Tropic.Cmp q14 q57 q28 q32) => have q500 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q321 :); have q501 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) q500 (Tropic.Pack.spot (Nat.pow 45 18)) q460 :); have q502 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q499 _ q501 :); (Tropic.Lin.finish q14 q52 true q28 true (Tropic.Pack.spot
     (Nat.pow 45 23)) (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot
     (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot
     (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.spot (Nat.pow 45 18)))))
     (Tropic.Lin.plus _ _ _ _ _ q236 _ q502) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q465 :) :); have q505 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl)
     (Classical.byContradiction q504) q316 (Tropic.Mag.twoMark q14 q46) :); have q506 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q231 _ q505) _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q36 _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q320 q315 (Tropic.Mag.twoMark q14 q46)) _ (@Tropic.Mag.weak q14 q52 q46 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _
     (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (Tropic.Mag.twoMark q14 q46))) :); have q507 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q230 _ q506) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q508 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _
     (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q507 :); have q509 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q508 q113 :);
     (Tropic.Mag.finish _ _ q509 :) :); have q511 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q510 :); have q512 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 23))) q511 2 :); have q513 := (Tropic.Lin.plus _ _ _ _ _ q512 (Tropic.Pack.spot (Nat.pow 45 16)) q342 :); have q519 := (fun (q319 : ¬Tropic.Promo q14 true q36 q45) => have q514 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q319 :); have q515 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q514 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))
     (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :); have q516 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q350 _ q515 :); have q517 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q310 _ q513) _ q516 :); (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot
     (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2) (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))))) q517 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q406 :) :); have q522 := (fun (q318 : Tropic.Good q14 true true q40) =>
     have q520 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q318 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q519) q520 :) :); have q524 := (fun (q317 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q317))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q522 :); have q525 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q524) :); have q527 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q519) :); have q529 := (fun (q526 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ q527 q315
     (Tropic.Step.prod_right q14 q21 q40 q45 rfl q526) :); have q530 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q525 q529) q242 :); have q531 := (Tropic.Mag.weak _ _ _ q57 _ _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q525 q529 (Tropic.Mag.twoMark q14 q372) :); have q532 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _
     (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl)
     (Tropic.Op.divRow q14 q39 q42) q530))) _ q531 :); have q533 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.scaleLB q14 q52 q372 q11 _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl)) _
     (@Tropic.Mag.weak q14 q52 q372 q57 q23 _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) (Tropic.Step.cost_ub _ _ q115) q109 (Tropic.Mag.twoMark q14 q372))) _ q532 :);
     have q534 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q372 _ q371 _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (Tropic.Mag.negUnit _ _ _ q175)) _ (Tropic.Mag.ofUnit _ _ q372 _ q228))) _ q533 :);
     have q543 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) q511 3 :); have q549 := (fun (q546 : ¬Tropic.Good q14 true false q40) =>
     have q547 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 (Tropic.Step.sign_cover _ _ q546) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q519) q547 :) :); have q551 := (fun
     (q545 : Tropic.Promo q14 false q36 q40) => Tropic.Step.promo_sign _ _ _ _ q545 (Classical.byContradiction q549) :); have q552 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q551 :);
     have q553 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 25)) q552 2 :); have q557 := (fun (q536 : ¬Tropic.Cmp q14 q57 q36 q51) => have q544 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q536 :); have q554 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 40)) q544 _ q553 :); have q555 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q540 _ q542) _
     (Tropic.Lin.plus _ _ _ _ _ q543 _ q554) :); (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 45 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 24)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot
     (Nat.pow 45 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 39))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 39)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) 2)))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 45 25)) 2)))) q555 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) q406 :) :); have q558 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) (Classical.byContradiction q557) q315 (Tropic.Mag.twoMark q14 q46) :); have q564 := (fun (q535 : Tropic.Cmp q14 q57 q51 q27) => have q559 := (Tropic.Mag.plus _ _ _ _ q558 _
     (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q51 _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q535 (@Tropic.Step.cmp_link q14 q57 q36 q51
     (Classical.byContradiction q557) q315) (Tropic.Mag.twoMark q14 q46)) _ q478) :); have q560 := (Tropic.Mag.plus _ _ _ _ q559 _ (@Tropic.Mag.plus q14 q52 q46 _ (Tropic.Mag.plus _ _ _ _ q491 _ q289) _
     (@Tropic.Mag.plus q14 q52 q46 _ q231 _ (@Tropic.Mag.weak q14 q52 q46 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q147) q173
     (Tropic.Mag.twoMark q14 q46)))) :); have q561 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q328 _ q560) (@Tropic.checked q14 q52 _ 45 rfl rfl) :);
     have q562 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q561 :);
     have q563 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q562 q113 :); (Tropic.Mag.finish _ _ q563 :) :);
     have q565 := (Tropic.Mag.strong _ _ q372 _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q564 q323 :); have q566 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (Classical.byContradiction q477) q199 (Tropic.Mag.twoMark q14 q372) :); have q567 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q565 _ q566) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q33 _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q489 q490
     (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) (Classical.byContradiction q172)
     (Tropic.Step.cmp_link _ q57 _ _ q125 q19) (Tropic.Mag.twoMark q14 q372))) :); have q581 := (fun (q575 : Tropic.Promo q14 true q51 q27) => have q576 := (Tropic.Mag.plus _ _ _ _ q558 _ (@Tropic.Mag.plus q14 q52 q46 _
     (@Tropic.Mag.weak q14 q52 q46 q57 q51 _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (@Tropic.Step.promo_cmp q14 q51 q27 _ q575) (@Tropic.Step.cmp_link q14 q57 q36 q51
     (Classical.byContradiction q557) q315) (Tropic.Mag.twoMark q14 q46)) _ q478) :); have q577 := (Tropic.Mag.plus _ _ _ _ q576 _ (@Tropic.Mag.plus q14 q52 q46 _ (Tropic.Mag.plus _ _ _ _ q491 _ q289) _
     (@Tropic.Mag.plus q14 q52 q46 _ q231 _ (@Tropic.Mag.weak q14 q52 q46 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q147) q173
     (Tropic.Mag.twoMark q14 q46)))) :); have q578 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q328 _ q577) (@Tropic.checked q14 q52 _ 45 rfl rfl) :);
     have q579 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q578 :);
     have q580 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q579 q113 :); (Tropic.Mag.finish _ _ q580 :) :);
     have q582 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q581 :); have q583 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q582 2 :); have q608 := (fun
     (q589 : Tropic.Good q14 true false q51) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q557) q315 (Tropic.Step.sign_zero _ _ q589 q606) :); have q610 := (fun (q568 : ¬Tropic.Promo q14 true q51 q40) =>
     have q585 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q568 :); have q586 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) q585 2 :);
     have q587 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 23)) q584 _ q586 :); have q588 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q572 _ q574) _ (Tropic.Lin.plus _ _ _ _ _ q583 _ q587) :);
     (Tropic.Lin.finish q14 q52 true q51 false (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 38)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 24)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 39)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23)))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) 2)))) (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 15)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 25))) 2)))) q588 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q608 :) :); have q611 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q610) :); have q612 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q557) q315 :); have q613 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q611 q612 (Tropic.Mag.twoMark q14 q372) :);
     have q614 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q378 _ q613) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _
     (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q27 _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q303) q315 (Tropic.Mag.twoMark q14 q372))) :); have q615 := (Tropic.Mag.plus _ _ _ _ q534 _ (Tropic.Mag.plus _ _ _ _ q567 _ q614) :);
     have q616 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q530 _ q615
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q616 q395) :) :); have q620 := (fun (q311 : Tropic.Cmp q14 q57 q36 q28) => Tropic.Step.cmp_link _ _ _ _ q311 q315
     (Classical.byContradiction q618) :); have q621 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q620 :); have q622 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 23))) q621 2 :); have q623 := (Tropic.Lin.plus _ _ _ _ _ q622 (Tropic.Pack.spot (Nat.pow 45 16)) q342 :); have q629 := (fun (q306 : ¬Tropic.Promo q14 true q36 q45) => have q624 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q306 :); have q625 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q624 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))
     (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :); have q626 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q350 _ q625 :); have q627 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q310 _ q623) _ q626 :); (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot
     (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2) (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))))) q627 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q406 :) :); have q632 := (fun (q305 : Tropic.Good q14 true true q40) =>
     have q630 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q305 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q629) q630 :) :); have q634 := (fun (q304 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q304))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q632 :); have q635 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q634) :); have q637 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q629) :); have q639 := (fun (q636 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ q637 q315
     (Tropic.Step.prod_right q14 q21 q40 q45 rfl q636) :); have q640 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q635 q639) q242 :); have q650 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q14 q52 q641 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl
     (@Tropic.Step.cmp_link q14 q57 q36 q45 q637 q315))) _ (@Tropic.Mag.ofUnit q14 q52 q641 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q640))) :); have q651 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q642 _ q643) _
     (Tropic.Mag.plus _ _ _ _ q649 _ q650) :); have q657 := (fun (q655 : Tropic.Cmp q14 q57 q29 q28) => Tropic.Step.cmp_link _ _ _ _ q655 q199 (Classical.byContradiction q618) :); have q658 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q657 :); have q662 := (fun (q653 : ¬Tropic.Cmp q14 q57 q29 q27) => have q654 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q653 :);
     have q659 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q654 (Tropic.Pack.spot (Nat.pow 45 23)) q658 :); have q660 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q29 _
     (@Tropic.Lin.rzNeg q14 q52 _ q307)) _ q659 :); (Tropic.Lin.finish q14 q52 false q29 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.spot
     (Nat.pow 45 23)))) q660 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q199 :) :); have q663 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl)
     (Classical.byContradiction q662) q199 (Tropic.Mag.twoMark q14 q641) :); have q666 := (fun (q664 : ¬Tropic.Promo q14 true q27 q36) => Tropic.Lin.finish q14 q52 true q27 true (Tropic.Pack.spot (Nat.pow 45 22))
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) (@Tropic.Lin.plus q14 q52 _ q27 _ (@Tropic.Lin.ofZero q14 q52 _ q27 _
     (@Tropic.Lin.rzNeg q14 q52 _ q297)) _ (@Tropic.Lin.plus q14 q52 _ q27 _ (@Tropic.Lin.ofGood q14 q52 _ q27 _ q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q464) _ (@Tropic.Lin.ofNotPromo q14 q52 q27 _ q36 _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q664))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q303) :); have q667 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q666) :);
     have q668 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q667 q323 (Tropic.Mag.twoMark q14 q641) :); have q669 := (Tropic.Mag.plus _ _ _ _ q668 _
     (@Tropic.Mag.plus q14 q52 q641 _ (@Tropic.Mag.weak q14 q52 q641 q57 q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q635 q639 (Tropic.Mag.twoMark q14 q641)) _
     (@Tropic.Mag.weak q14 q52 q641 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q637 q315 (Tropic.Mag.twoMark q14 q641))) :); have q670 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q652 _ q663) _ q669 :); have q671 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@error G κ C V A qi1 X f m s h)) q640 _ (Tropic.Mag.plus _ _ _ _ q651 _ q670) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q687 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q671 q676) q686 :);
     have q693 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q36 q45 q637 q315))) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.marked q14 q52 q372 q11 _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) q393) _
     (@Tropic.Mag.weak q14 q52 q372 q57 q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q23 _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) (Tropic.Step.cost_lb q14 q11) (Tropic.Step.cmp_link _ q57 _ _ q125 q19)
     (Tropic.Mag.twoMark q14 q372))) :); have q694 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q640))) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Classical.byContradiction q662) q199 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q27 _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q667 q323 (Tropic.Mag.twoMark q14 q372))) :); have q699 := (fun (q692 : Tropic.Cmp q14 q57 q21 q11) =>
     have q695 := (Tropic.Mag.plus _ _ _ _ q694 _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q635 q639
     (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q692 q174
     (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q637 q315 (Tropic.Mag.twoMark q14 q372)))) :);
     have q696 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q371 _ q693) _ q695 :); have q697 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q640 _ q696 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q697 q395) :) :);
     have q700 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q699 :); have q704 := (fun (q690 : ¬Tropic.Promo q14 false q21 q22) => have q701 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) q690 :); have q702 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) q700 (Tropic.Pack.spot (Nat.pow 45 0)) q701 :); (Tropic.Lin.finish q14 q52 true q21 true
     (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.spot (Nat.pow 45 0)))) (Tropic.Lin.plus _ _ _ _ _ q691 _ q702) 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q147) :) :); have q705 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q704) :); have q708 := (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q704) :); have q710 := (fun (q707 : Tropic.Promo q14 true q15 q22) => Tropic.Step.promo_sign _ _ _ _ q707 (Tropic.Step.sign_cover _ _ q708) :); have q711 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) q710 :); have q712 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) q711 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) q121 :); have q716 := (fun
     (q706 : ¬Tropic.Promo q14 true q15 q21) => have q713 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q706 :); have q714 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q15 _ q140)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) q713 :); (Tropic.Lin.finish q14 q52 true q15 true (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 4))))) (Tropic.Lin.plus _ _ _ _ _ q714 _ q712) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) (Tropic.Step.pos_one q14) :) :); have q717 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q716) :);
     have q718 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q717 q19 (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q719 := (Tropic.Mag.weak _ _ _ q57 _ _
     (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) q705 q174 (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q721 := (fun (q689 : ¬Tropic.Cmp q14 (Scale.v G) q15 q22) =>
     have q720 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q689 (Tropic.Step.cmp_link _ q57 _ _ q705 q174) _ (Tropic.Mag.plus _ _ _ _ q718 _ q719)
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q720 :) :); have q723 := (fun (q688 : Tropic.Cmp q14 (Scale.v G) q11 q15) => @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q15 q22) (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx G q11) q688) (Classical.byContradiction q721) :); have q725 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q723 q19 _ q724
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q687 q725) :) :); have q728 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q727 :);
     have q729 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q728 3 :); have q736 := (fun (q293 : ¬Tropic.Promo q14 true q36 q40) => have q731 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q293 :); have q732 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) q731 2 :); have q733 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 40))) q730 _ q732 :); have q734 := (Tropic.Lin.plus _ _ _ _ _ q302 _ (Tropic.Lin.plus _ _ _ _ _ q729 _ q733) :); (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20))
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 24)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 39)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22))
     (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) 2)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 15)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) 3) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 40))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) 2)))) q734 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q406 :) :); have q737 := (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q736) :); have q739 := (fun (q292 : ¬Tropic.Promo q14 true q40 q39) => Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _ (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _ (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q292))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q737 :); have q740 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q739) :); have q741 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q736) :); have q742 := (Tropic.Step.cmp_link _ q57 _ _ q740 (Tropic.Step.cmp_link _ q57 _ _ q741 q315) :); have q743 := (Tropic.Step.prod_nz _ q39 _ q43 (Tropic.Op.divRow q14 q39 q42) q742 q242 :);
     have q746 := (Tropic.Mag.plus _ _ _ _ q745 _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q743))) :); have q747 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q372 _
     (Tropic.Mag.ofUnit _ _ q372 _ q228) _ (@Tropic.Mag.scaleLB q14 q52 q372 q11 _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl))) _ q746 :); have q765 := (fun (q291 : Tropic.Cmp q14 q57 q29 q33) => have q754 := (fun
     (q752 : Tropic.Good q14 true true q33) => have q753 := (Tropic.Step.sign_zero _ q33 (@Tropic.Op.maxX q14 q29 _) q752 :); (Tropic.Step.cmp_link _ _ _ _ q291 q199 q753 :) :); have q756 := (fun (q748 : ¬Tropic.Promo q14 true q33 q32) =>
     have q749 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q748 :); have q750 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q749 2 :);
     have q751 := (Tropic.Lin.plus _ _ _ _ _ q750 (Tropic.Pack.spot (Nat.pow 45 18)) q206 :); (Tropic.Lin.finish q14 q52 true q33 true (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 18)))) (Tropic.Lin.plus _ _ _ _ _ q209 _ q751) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q754 :) :); have q757 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q756) :);
     have q758 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q757 (Tropic.Step.cmp_link _ _ _ _ q291 q199) (Tropic.Mag.twoMark q14 q372) :);
     have q760 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q758 _ q759) _ (@Tropic.Mag.plus q14 q52 q372 _ q378 _ (@Tropic.Mag.weak q14 q52 q372 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _
     (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (Tropic.Mag.twoMark q14 q372))) :); have q761 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q740 (Tropic.Step.cmp_link _ q57 _ _ q741 q315) (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.plus q14 q52 q372 _
     (@Tropic.Mag.weak q14 q52 q372 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q741 q315 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q33 _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q291 q199 (Tropic.Mag.twoMark q14 q372)))) _ q760 :); have q762 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q744 _ q747) _ q761 :); have q763 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@error G κ C V A qi1 X f m s h)) q743 _ q762 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q763 q395) :) :); have q766 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q765 :); have q770 := (fun (q290 : ¬Tropic.Cmp q14 q57 q29 q34) => have q767 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q290 :);
     have q768 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 16)) q766 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))) q767 :); (Tropic.Lin.finish q14 q52 false q29 true (Tropic.Pack.spot (Nat.pow 45 14))
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q193 _ q768) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) q199 :) :);
     have q771 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Classical.byContradiction q770) q199 (Tropic.Mag.twoMark q14 q46) :);
     have q772 := (Tropic.Mag.plus _ _ _ _ q288 _ (Tropic.Mag.plus _ _ _ _ q289 _ q771) :); have q778 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q372 _ q228) _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q21 _
     (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.prod_nz q14 q21 q40 q45 rfl q174
     (Tropic.Step.cmp_link _ q57 _ _ q741 q315)))) :); have q779 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (Tropic.Mag.negUnit _ _ _ q175)) _ q778 :); have q780 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _
     (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q743))) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q740 (Tropic.Step.cmp_link _ q57 _ _ q741 q315) (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Classical.byContradiction q770) q199 (Tropic.Mag.twoMark q14 q372))) :); have q789 := (fun (q786 : Tropic.Good q14 true true q34) => have q787 := (Tropic.Step.sign_zero _ q34
     (@Tropic.Op.maxY q14 q29 _) q786 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q770) q199 q787 :) :); have q791 := (fun (q782 : ¬Tropic.Cmp q14 q57 q34 q32) => have q783 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q782 :); have q784 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q783 2 :); have q785 := (Tropic.Lin.plus _ _ _ _ _ q784 (Tropic.Pack.spot
     (Nat.pow 45 16)) q186 :); (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 16))))
     (Tropic.Lin.plus _ _ _ _ _ q183 _ q785) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q789 :) :); have q792 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q770) q199 :); have q793 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q791) q792 (Tropic.Mag.twoMark q14 q372) :); have q798 := (fun (q777 : Tropic.Promo q14 true q36 q45) =>
     have q781 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q777) q315 (Tropic.Mag.twoMark q14 q372) :);
     have q794 := (Tropic.Mag.plus _ _ _ _ q378 _ (Tropic.Mag.plus _ _ _ _ q781 _ q793) :); have q795 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q371 _ q779) _ (Tropic.Mag.plus _ _ _ _ q780 _ q794) :);
     have q796 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q743 _ q795
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q796 q395) :) :); have q799 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q798 :);
     have q800 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q799 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :);
     have q801 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q350 _ q800 :); have q804 := (fun (q773 : ¬Tropic.Cmp q14 q57 q36 q28) => have q774 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q773 :); have q775 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) q774 2 :); have q776 := (Tropic.Lin.plus _ _ _ _ _ q775 (Tropic.Pack.spot
     (Nat.pow 45 16)) q342 :); have q802 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q310 _ q776) _ q801 :); (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20))
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35))
     (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2) (Tropic.Pack.spot (Nat.pow 45 16))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))))) q802 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q406 :) :); have q805 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q804) q315 :); have q830 := (fun (q811 : Tropic.Promo q14 true q36 q45) => have q815 := (fun
     (q813 : Tropic.Good q14 true true q40) => have q814 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q813 :); (Tropic.Step.promo_sign _ _ _ _ q811 q814 :) :); have q817 := (fun (q812 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q812))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q815 :); have q818 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q817) :); have q821 := (fun (q819 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.promo_cmp _ _ _ _ q811) q315 (Tropic.Step.prod_right q14 q21 q40 q45 rfl q819) :);
     have q822 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q818 q821) q242 :); have q823 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q372 _ q228) _
     (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl
     (@Tropic.Step.cmp_link q14 q57 q36 q45 (Tropic.Step.promo_cmp _ _ _ _ q811) q315))) :); have q824 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (Tropic.Mag.negUnit _ _ _ q175)) _ q823 :);
     have q825 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q822))) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q818 q821 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Classical.byContradiction q770) q199 (Tropic.Mag.twoMark q14 q372))) :); have q826 := (Tropic.Mag.plus _ _ _ _ q825 _ (@Tropic.Mag.plus q14 q52 q372 _ q378 _
     (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q811) q315
     (Tropic.Mag.twoMark q14 q372)) _ q793)) :); have q827 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q371 _ q824) _ q826 :); have q828 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q822 _ q827 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q828 q395) :) :);
     have q831 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q830 :); have q832 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q831 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 35))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :); have q833 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q350 _ q832 :); have q836 := (fun (q807 : ¬Tropic.Cmp q14 q57 q36 q28) =>
     have q808 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q807 :); have q809 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) q808 2 :);
     have q810 := (Tropic.Lin.plus _ _ _ _ _ q809 (Tropic.Pack.spot (Nat.pow 45 16)) q342 :); have q834 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q310 _ q810) _ q833 :); (Tropic.Lin.finish q14 q52 true q36 true
     (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14))
     (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2) (Tropic.Pack.spot
     (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))))) q834 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q406 :) :); have q837 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Classical.byContradiction q836) q315
     (Tropic.Mag.twoMark q14 q46) :); have q881 := (fun (q879 : Tropic.Good q14 true true q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q804) q315 (Tropic.Step.sign_zero _ _ q464 q879) :); have q889 := (fun
     (q243 : ¬Tropic.Good q14 false false q47) => have q285 := (Tropic.Mag.ofUnit _ _ q46 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q44 _
     (@Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q47 _ (@Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) (Tropic.Op.divRow q14 q27 q42) q243)) :); have q286 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q46 _
     (@Tropic.Mag.ofMul q14 q52 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _ (@Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (@Tropic.Op.divRow q14 q29 q42)
     (@Tropic.Step.cmp_link q14 _ q15 _ (Classical.byContradiction q197) q19))) _ (Tropic.Mag.plus _ _ _ _ q284 _ q285) :); have q287 := (Tropic.Mag.plus _ _ _ _ q286 _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 _ q47 _
     (@Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b q243 q283) _ (Tropic.Mag.plus _ _ _ _ q176 _ q229)) :); have q863 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q445 2) _
     (@Tropic.Mag.ofUnit q14 q52 q437 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q47 _
     (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) (Tropic.Op.divRow q14 q27 q42) q243))) :); have q864 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q438 2) _ q863 :); have q874 := (fun (q245 : Tropic.Promo q14 true q28 q27) =>
     have q806 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q245) q805 (Tropic.Mag.twoMark q14 q46) :); have q843 := (fun
     (q255 : Tropic.Cmp q14 q57 q34 q37) => have q838 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q806 _ q837) _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q25 _
     (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (Tropic.Mag.twoMark q14 q46)) _ (@Tropic.Mag.weak q14 q52 q46 q57 q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q255 q792 (Tropic.Mag.twoMark q14 q46))) :); have q839 := (Tropic.Mag.plus _ _ _ _ q287 _ (Tropic.Mag.plus _ _ _ _ q772 _ q838) :);
     have q840 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q839 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q841 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q840 :); have q842 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q841 q113 :); (Tropic.Mag.finish _ _ q842 :) :); have q844 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q843 :);
     have q845 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q844 2 :); have q851 := (fun (q249 : ¬Tropic.Promo q14 true q34 q45) => have q846 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q249 :); have q847 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q846 2 :); have q848 := (Tropic.Lin.plus _ _ _ _ _ q845 _
     (Tropic.Lin.plus _ _ _ _ _ q847 _ q421) :); have q849 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q253 _ q254) _ q848 :); (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18))
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) 2) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15))
     (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) 2)))) q849 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q789 :) :); have q854 := (fun (q248 : Tropic.Good q14 true true q40) =>
     have q852 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q248 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q851) q852 :) :); have q856 := (fun (q247 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q247))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q854 :); have q857 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q856) :); have q859 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q851) :); have q861 := (fun (q858 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ q859 q792
     (Tropic.Step.prod_right q14 q21 q40 q45 rfl q858) :); have q862 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q857 q861) q242 :); have q865 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q14 q52 q437 _ q228) _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q34 q45 q859 q792))) :); have q866 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 _ q47 _
     (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b q243 q444) _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (Tropic.Mag.negUnit _ _ _ q175))) _ q865 :); have q867 := (Tropic.Mag.weak _ _ _ q57 _ _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q857 q861 (Tropic.Mag.twoMark q14 q437) :); have q868 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q437 _
     (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl)
     (Tropic.Op.divRow q14 q39 q42) q862))) _ q867 :); have q869 := (Tropic.Mag.plus _ _ _ _ q868 _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.times q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q29 _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Classical.byContradiction q770) q199 (Tropic.Mag.twoMark q14 q437)) 2) _ (@Tropic.Mag.weak q14 q52 q437 q57 q32 _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q157) q226 (Tropic.Mag.twoMark q14 q437))) :); have q870 := (Tropic.Mag.plus _ _ _ _ q869 _
     (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q245) q805 (Tropic.Mag.twoMark q14 q437)) _ (@Tropic.Mag.weak q14 q52 q437 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl)
     (Classical.byContradiction q836) q315 (Tropic.Mag.twoMark q14 q437))) _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q45 _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q859 q792 (Tropic.Mag.twoMark q14 q437)) _ (@Tropic.Mag.weak q14 q52 q437 q57 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl)
     (Classical.byContradiction q791) q792 (Tropic.Mag.twoMark q14 q437)))) :); have q871 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q864 _ q866) _ q870 :); have q872 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q862 _ q871 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q246 q872) :) :); have q875 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q874 :); have q883 := (fun (q244 : ¬Tropic.Cmp q14 q57 q28 q32) =>
     have q876 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q244 :); have q877 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q876 (Tropic.Pack.spot
     (Nat.pow 45 18)) q460 :); have q878 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q875 _ q877 :); (Tropic.Lin.finish q14 q52 true q28 true (Tropic.Pack.spot (Nat.pow 45 23))
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q236 _ q878) 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q881 :) :); have q884 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q883) q805
     (Tropic.Mag.twoMark q14 q46) :); have q885 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q231 _ q884) _ (@Tropic.Mag.plus q14 q52 q46 _ q837 _ (@Tropic.Mag.weak q14 q52 q46 q57 q25 _
     (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (Tropic.Mag.twoMark q14 q46))) :); have q886 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q230 _ q885) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q887 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q886 :); have q888 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q887 q113 :); (Tropic.Mag.finish _ _ q888 :) :); have q891 := (fun (q238 : ¬Tropic.Good q14 false false q27) => Tropic.Step.prod_nz q14 q27 q44 q47
     (Tropic.Op.divRow q14 q27 q42) q238 q242 (Classical.byContradiction q889) :); have q892 := (Tropic.Step.of_zero q14 q27 true (Classical.byContradiction q891) :); have q893 := (fun (q237 : Tropic.Promo q14 true q28 q27) =>
     Tropic.Step.promo_sign _ _ _ _ q237 q892 :); have q894 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q893 :); have q899 := (fun (q232 : ¬Tropic.Cmp q14 q57 q28 q32) =>
     have q895 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q232 :); have q896 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q895 (Tropic.Pack.spot
     (Nat.pow 45 18)) q460 :); have q897 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q894 _ q896 :); (Tropic.Lin.finish q14 q52 true q28 true (Tropic.Pack.spot (Nat.pow 45 23))
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q236 _ q897) 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q881 :) :); have q900 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q899) q805
     (Tropic.Mag.twoMark q14 q46) :); have q901 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q231 _ q900) _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Classical.byContradiction q804) q315 (Tropic.Mag.twoMark q14 q46)) _ (@Tropic.Mag.weak q14 q52 q46 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _
     (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (Tropic.Mag.twoMark q14 q46))) :); have q902 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q230 _ q901) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q903 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _
     (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q902 :); have q904 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q903 q113 :);
     (Tropic.Mag.finish _ _ q904 :) :); have q906 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q905 :); have q907 := (Tropic.Lin.plus _ _ _ _ _ q156 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 21))) q906 :); have q952 := (fun (q155 : ¬Tropic.Promo q14 true q32 q45) => have q908 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q155 :); have q909 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q908 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) (@Tropic.Lin.ofGood q14 q52 _ q32 _ _ _ q399 q400) :); (Tropic.Lin.finish q14 q52 true q32 true (Tropic.Pack.spot
     (Nat.pow 45 17)) (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))))) (Tropic.Lin.plus _ _ _ _ _ q907 _ q909) 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q950 :) :); have q955 := (fun (q154 : Tropic.Good q14 true true q40) => have q953 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q154 :); (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q952) q953 :) :); have q957 := (fun (q148 : ¬Tropic.Promo q14 true q40 q39) => have q151 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q148 :);
     have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) q150 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))) q151 :); have q153 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q40 _
     (@Tropic.Lin.radd q14 q52 q30 _ (@Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (@Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _ q152 :);
     (Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) q153 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q955 :) :); have q958 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q957) :); have q960 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q952) :); have q962 := (fun
     (q959 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ q960 q226 (Tropic.Step.prod_right q14 q21 q40 q45 rfl q959) :); have q963 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42)
     (Tropic.Step.cmp_link _ q57 _ _ q958 q962) q242 :); have q964 := (Tropic.Mag.plus _ _ _ _ q370 _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q963))) :); have q965 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl)
     (@Tropic.Op.divRow q14 q29 q42) (@Tropic.Step.cmp_link q14 _ q15 _ (Classical.byContradiction q197) q19))) _ q964 :); have q975 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q958 q962 (Tropic.Mag.twoMark q14 q372) :); have q1002 := (Tropic.Mag.plus _ _ _ _ q370 _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q21 _
     (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q32 q45 q960 q226))) :);
     have q1003 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _
     (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (@Tropic.Op.divRow q14 q29 q42) (@Tropic.Step.cmp_link q14 _ q15 _ (Classical.byContradiction q197) q19))) _ q1002 :); have q1006 := (Tropic.Mag.plus _ _ _ _ q1005 _
     (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _
     (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q963))) :); have q1007 := (Tropic.Mag.plus _ _ _ _ q1003 _ (Tropic.Mag.plus _ _ _ _ q1004 _ q1006) :); have q1015 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q14 q52 q641 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl
     (@Tropic.Step.cmp_link q14 q57 q32 q45 q960 q226))) _ (@Tropic.Mag.ofUnit q14 q52 q641 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q963))) :); have q1016 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q642 _ q643) _
     (Tropic.Mag.plus _ _ _ _ q649 _ q1015) :); have q1051 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q1043 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q32 q45 q960 q226))) _ (@Tropic.Mag.ofUnit q14 q52 q1043 _ (@Tropic.Mag.negUnit q14 q52 _
     (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q963))) :);
     have q1052 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1044 _ q1045) _ (Tropic.Mag.plus _ _ _ _ q1050 _ q1051) :); have q1054 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q960 q226 (Tropic.Mag.twoMark q14 q1043) :); have q1088 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q1079 _ (@Tropic.Mag.ofMul q14 q52 q21 _
     (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q32 q45 q960 q226))) _
     (@Tropic.Mag.ofUnit q14 q52 q1079 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _
     (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q963))) :); have q1089 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1080 _ q1081) _ (Tropic.Mag.plus _ _ _ _ q1087 _ q1088) :);
     have q1090 := (Tropic.Mag.strong _ _ q1079 _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q963 :);
     have q1119 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q960 q226 (Tropic.Mag.twoMark q14 q641) :); have q1139 := (fun
     (q1010 : Tropic.Promo q14 false q21 q22) => have q1078 := (Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1010) q174 :); have q1091 := (Tropic.Mag.plus _ _ _ _ q1090 _ (@Tropic.Mag.plus q14 q52 q1079 _
     (@Tropic.Mag.weak q14 q52 q1079 q57 q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q958 q962 (Tropic.Mag.twoMark q14 q1079)) _ (@Tropic.Mag.weak q14 q52 q1079 q57 q21 _
     (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q22 _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1010) q174 (Tropic.Mag.twoMark q14 q1079))) :); have q1100 := (fun (q1019 : Tropic.Cmp q14 q57 q29 q34) =>
     have q1053 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q1019 q199 (Tropic.Mag.twoMark q14 q1043) :); have q1061 := (fun
     (q1059 : Tropic.Good q14 true true q34) => have q1060 := (Tropic.Step.sign_zero _ q34 (@Tropic.Op.maxY q14 q29 _) q1059 :); (Tropic.Step.cmp_link _ _ _ _ q1019 q199 q1060 :) :); have q1063 := (fun
     (q1055 : ¬Tropic.Cmp q14 q57 q34 q32) => have q1056 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1055 :); have q1057 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) q1056 2 :); have q1058 := (Tropic.Lin.plus _ _ _ _ _ q1057 (Tropic.Pack.spot (Nat.pow 45 16)) q186 :); (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18))
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15)))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Lin.plus _ _ _ _ _ q183 _ q1058) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1061 :) :);
     have q1064 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q1063) (Tropic.Step.cmp_link _ _ _ _ q1019 q199)
     (Tropic.Mag.twoMark q14 q1043) :); have q1065 := (Tropic.Mag.plus _ _ _ _ q1053 _ (Tropic.Mag.plus _ _ _ _ q1054 _ q1064) :); have q1066 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q1043 _
     (@Tropic.Mag.weak q14 q52 q1043 _ q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Scale.R.mod G (Scale.res G q11)) q174 q1027) _ (@Tropic.Mag.weak q14 q52 q1043 q57 q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q958 q962 (Tropic.Mag.twoMark q14 q1043))) _ q1065 :); have q1067 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q963 _ (Tropic.Mag.plus _ _ _ _ q1052 _ q1066)
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1075 := (fun (q1026 : ¬Tropic.Cmp q14 (Scale.v G) q11 q15) => have q1042 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q1026 q19 _ q1041 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1068 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q1038 q1042) q1067 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q1068 q1073) :) :); have q1076 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q1075) :); have q1077 := (@Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q15 q22) (@Iff.refl _) q1076 :);
     have q1092 := (Tropic.Mag.plus _ _ _ _ q1091 _ (@Tropic.Mag.plus q14 q52 q1079 _ (@Tropic.Mag.weak q14 q52 q1079 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q1019 q199
     (Tropic.Mag.twoMark q14 q1079)) _ (@Tropic.Mag.plus q14 q52 q1079 _ (@Tropic.Mag.weak q14 q52 q1079 q57 q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q960 q226
     (Tropic.Mag.twoMark q14 q1079)) _ (@Tropic.Mag.weak q14 q52 q1079 q57 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q1063)
     (Tropic.Step.cmp_link _ _ _ _ q1019 q199) (Tropic.Mag.twoMark q14 q1079)))) :); have q1093 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q1077 q1078 _
     (Tropic.Mag.plus _ _ _ _ q1089 _ q1092) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1099 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q1025 q1093) q1098 :); (Tropic.Mag.finish _ _ q1099 :) :);
     have q1101 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q1100 :); have q1104 := (fun (q1017 : ¬Tropic.Cmp q14 q57 q29 q33) => have q1018 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q1017 :); have q1102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 16)) q1018 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))) q1101 :);
     (Tropic.Lin.finish q14 q52 false q29 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16))
     (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q193 _ q1102) 1
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q199 :) :); have q1105 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (Classical.byContradiction q1104) q199
     (Tropic.Mag.twoMark q14 q641) :); have q1113 := (fun (q1110 : Tropic.Good q14 true true q33) => have q1111 := (Tropic.Step.sign_zero _ q33 (@Tropic.Op.maxX q14 q29 _) q1110 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1104) q199 q1111 :) :); have q1115 := (fun (q1106 : ¬Tropic.Promo q14 true q33 q32) => have q1107 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1106 :);
     have q1108 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q1107 2 :); have q1109 := (Tropic.Lin.plus _ _ _ _ _ q1108 (Tropic.Pack.spot (Nat.pow 45 18)) q206 :);
     (Tropic.Lin.finish q14 q52 true q33 true (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot
     (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 18)))) (Tropic.Lin.plus _ _ _ _ _ q209 _ q1109) 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q1113 :) :); have q1116 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1115) :); have q1117 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1104) q199 :);
     have q1118 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1116 q1117 (Tropic.Mag.twoMark q14 q641) :); have q1120 := (Tropic.Mag.plus _ _ _ _ q1105 _
     (Tropic.Mag.plus _ _ _ _ q1118 _ q1119) :); have q1121 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q641 _ q652 _ (@Tropic.Mag.weak q14 q52 q641 q57 q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q958 q962 (Tropic.Mag.twoMark q14 q641))) _ q1120 :); have q1122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q963 _ (Tropic.Mag.plus _ _ _ _ q1016 _ q1121) (@Tropic.checked q14 q52 _ 45 rfl rfl) :);
     have q1123 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q1122 q676) q686 :); have q1125 := (fun (q1014 : ¬Tropic.Cmp q14 (Scale.v G) q11 q15) => have q1124 := (Tropic.Mag.joinOut _ _ _ _ q1123
     (@Tropic.Mag.forceOut q14 q52 q641 _ q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q1014 q19 _ q724 (@Tropic.checked q14 q52 _ 45 rfl rfl)) :); (Tropic.Mag.finish _ _ q1124 :) :);
     have q1126 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q1125) :); have q1127 := (@Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q15 q22) (@Iff.refl _) q1126 :); have q1129 := (fun
     (q1013 : Tropic.Promo q14 true q15 q21) => have q1128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q1127 q1078 _ (@Tropic.Mag.plus q14 q52 _ _
     (@Tropic.Mag.weak q14 q52 _ q57 q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (@Tropic.Step.promo_cmp q14 q15 q21 _ q1013) q19 (Tropic.Mag.twoMark q14 (Scale.v G))) _
     (@Tropic.Mag.weak q14 q52 _ q57 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q22 _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1010) q174 (Tropic.Mag.twoMark q14 (Scale.v G))))
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q1128 :) :); have q1130 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q1129 :); have q1131 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q14 q52 _ q15 _ q140) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) q1130 :); have q1135 := (fun (q1012 : ¬Tropic.Promo q14 true q15 q22) => have q1132 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) q1012 :); have q1133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) q1132 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) q121 :);
     (Tropic.Lin.finish q14 q52 true q15 true (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))) (Tropic.Lin.plus _ _ _ _ _ q1131 _ q1133) 1
     (@Tropic.checked q14 q52 _ 45 rfl rfl) (Tropic.Step.pos_one q14) :) :); have q1137 := (fun (q1011 : ¬Tropic.Good q14 true false q22) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1135)
     (Tropic.Step.sign_cover _ _ q1011) :); (Tropic.Step.promo_sign _ _ _ _ q1010 (Classical.byContradiction q1137) :) :); have q1140 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) q1139 :);
     have q1143 := (fun (q1008 : ¬Tropic.Cmp q14 q57 q21 q11) => have q1009 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q1008 :); have q1141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 3))) q1009 (Tropic.Pack.spot (Nat.pow 45 0)) q1140 :); (Tropic.Lin.finish q14 q52 true q21 true (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 3))) (Tropic.Pack.spot (Nat.pow 45 0)))) (Tropic.Lin.plus _ _ _ _ _ q691 _ q1141) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q147) :) :); have q1144 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) (Classical.byContradiction q1143) q174 (Tropic.Mag.twoMark q14 q372) :); have q1145 := (Tropic.Mag.weak _ _ _ q57 _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q960 q226 (Tropic.Mag.twoMark q14 q372) :); have q1219 := (fun (q1217 : Tropic.Good q14 false false q35) => Tropic.Step.cmp_link _ q57 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (@Iff.mp _ _ (@Tropic.Step.inv_good q14 q21 q35 rfl _ _) q1217) :); have q1225 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q29 _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (@Tropic.Op.divRow q14 q29 q42) (@Tropic.Step.cmp_link q14 _ q15 _
     (Classical.byContradiction q197) q19))) _ (@Tropic.Mag.plus q14 q52 q372 _ q370 _ (@Tropic.Mag.ofUnit q14 q52 q372 _ q175)) :); have q1387 := (fun (q1384 : ¬Tropic.Good q14 true false q40) =>
     have q1385 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 (Tropic.Step.sign_cover _ _ q1384) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q952) q1385 :) :); have q1389 := (fun
     (q1383 : Tropic.Promo q14 false q36 q40) => Tropic.Step.promo_sign _ _ _ _ q1383 (Classical.byContradiction q1387) :); have q1390 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q1389 :);
     have q1391 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 25)) q1390 2 :); have q1397 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (Tropic.Mag.twoMark q14 q46) :); have q1425 := (fun (q1423 : Tropic.Promo q14 false q28 q40) => Tropic.Step.promo_sign _ _ _ _ q1423 (Classical.byContradiction q1387) :);
     have q1426 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q1425 :); have q1427 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 25)) q1426 2 :); have q2004 := (fun
     (q973 : Tropic.Cmp q14 q57 q29 q27) => have q974 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q973 q199 (Tropic.Mag.twoMark q14 q372) :);
     have q1237 := (Tropic.Mag.ofUnit _ _ q46 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q47 _
     (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) (Tropic.Op.divRow q14 q27 q42) (@Tropic.Step.prod_nz q14 q27 q44 q47 (Tropic.Op.divRow q14 q27 q42) (Tropic.Step.cmp_link _ _ _ _ q973 q199) q242))) :);
     have q1238 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q46 _ (@Tropic.Mag.ofMul q14 q52 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _
     (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (@Tropic.Op.divRow q14 q29 q42) (@Tropic.Step.cmp_link q14 _ q15 _ (Classical.byContradiction q197) q19))) _ (Tropic.Mag.plus _ _ _ _ q284 _ q1237) :);
     have q1326 := (Tropic.Mag.ofUnit _ _ q437 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q47 _
     (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) (Tropic.Op.divRow q14 q27 q42) (@Tropic.Step.prod_nz q14 q27 q44 q47 (Tropic.Op.divRow q14 q27 q42) (Tropic.Step.cmp_link _ _ _ _ q973 q199) q242))) :);
     have q1327 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q445 2) _ q1326 :); have q1328 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q438 2) _ q1327 :); have q1436 := (fun (q1001 : Tropic.Cmp q14 q57 q27 q28) =>
     have q1164 := (Tropic.Step.cmp_link _ _ _ _ q1001 (Tropic.Step.cmp_link _ _ _ _ q973 q199) :); have q1213 := (fun (q1211 : Tropic.Good q14 true true q28) => Tropic.Step.cmp_link _ _ _ _ q1001 (Tropic.Step.cmp_link _ _ _ _ q973 q199)
     (Tropic.Step.sign_zero _ _ q464 q1211) :); have q1417 := (fun (q1152 : Tropic.Cmp q14 q57 q28 q51) => have q1166 := (fun (q1163 : Tropic.Good q14 true false q51) => Tropic.Step.cmp_link _ _ _ _ q1152 q1164
     (Tropic.Step.sign_zero _ _ q1163 q606) :); have q1195 := (fun (q1154 : ¬Tropic.Promo q14 true q51 q27) => have q1157 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q1154 :);
     have q1158 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q1157 2 :); have q1168 := (fun (q1156 : Tropic.Good q14 true true q40) => have q1159 := (Tropic.Lin.ofGood _ _ _ q51 _ _ _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q1156 :); have q1160 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) q1159 2 :); have q1161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 45 23)) q584 _ q1160 :); have q1162 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q572 _ q574) _ (Tropic.Lin.plus _ _ _ _ _ q1158 _ q1161) :); (Tropic.Lin.finish q14 q52 true q51 false (Tropic.Pack.spot
     (Nat.pow 45 40)) (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 24)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 39)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) 2)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 15)) 2)) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) 2)))) q1162 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q1166 :) :); have q1170 := (fun (q1155 : ¬Tropic.Promo q14 true q40 q39) => Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _ (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _ (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1155))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1168 :); have q1171 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1170) :); have q1178 := (fun
     (q1172 : Tropic.Good q14 false false q40) => have q1173 := (Tropic.Lin.ofGood _ _ _ q51 _ _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Step.of_zero q14 q40 true q1172) :); have q1174 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) q1173 2 :); have q1175 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 23)) q584 _ q1174 :); have q1176 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q572 _ q574) _ (Tropic.Lin.plus _ _ _ _ _ q1158 _ q1175) :); (Tropic.Lin.finish q14 q52 true q51 false (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 24)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 39)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot
     (Nat.pow 45 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 25))))) 2)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 15)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) 2) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 23)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) 2)))) q1176 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1166 :) :); have q1179 := (Tropic.Step.prod_nz q14 q39 q44 q43
     (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q1171 q1178) q242 :); have q1180 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q1179))) _ q974 :);
     have q1181 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1171 q1178 (Tropic.Mag.twoMark q14 q372) :); have q1188 := (fun
     (q1182 : ¬Tropic.Promo q14 true q51 q40) => have q1183 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q1182 :); have q1184 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 25))) q1183 2 :); have q1185 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 23)) q584 _ q1184 :); have q1186 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q572 _ q574) _
     (Tropic.Lin.plus _ _ _ _ _ q1158 _ q1185) :); (Tropic.Lin.finish q14 q52 true q51 false (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 24)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37))
     (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 39)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 39))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 23)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 25))))) 2)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 15)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) 2)))) q1186 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1166 :) :); have q1189 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1188) :);
     have q1190 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q1189 (Tropic.Step.cmp_link _ _ _ _ q1152 q1164) (Tropic.Mag.twoMark q14 q372) :);
     have q1191 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q1001
     (Tropic.Step.cmp_link _ _ _ _ q973 q199) (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q51 _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q1152 q1164
     (Tropic.Mag.twoMark q14 q372))) _ (Tropic.Mag.plus _ _ _ _ q1181 _ q1190) :); have q1192 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q371 _ q1180) _ q1191 :); have q1193 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q1179 _ q1192 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q1193 q395) :) :); have q1196 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1195) :); have q1198 := (fun (q1153 : ¬Tropic.Promo q14 true q27 q36) => Tropic.Lin.finish q14 q52 true q27 true
     (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) (@Tropic.Lin.plus q14 q52 _ q27 _ (@Tropic.Lin.ofZero q14 q52 _ q27 _
     (@Tropic.Lin.rzNeg q14 q52 _ q297)) _ (@Tropic.Lin.plus q14 q52 _ q27 _ q969 _ (@Tropic.Lin.ofNotPromo q14 q52 q27 _ q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q1153))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1196 :);
     have q1204 := (fun (q1202 : ¬Tropic.Good q14 true false q27) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1195) (Tropic.Step.sign_cover _ _ q1202) :); have q1206 := (fun (q1201 : Tropic.Promo q14 false q28 q27) =>
     Tropic.Step.promo_sign _ _ _ _ q1201 (Classical.byContradiction q1204) :); have q1207 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q1206 :); have q1215 := (fun
     (q1200 : ¬Tropic.Cmp q14 q57 q28 q36) => have q1208 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q1200 :); have q1209 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 22)) q1207
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))) q1208 :); have q1210 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q28 _ (@Tropic.Lin.rzNeg q14 q52 _ q297)) _ q1209 :); (Tropic.Lin.finish q14 q52 true q28 true
     (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) q1210 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1213 :) :);
     have q1216 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1215) q1164 :); have q1220 := (Tropic.Step.prod_nz _ q36 _ q37 (Tropic.Op.divRow q14 q36 q21) q1216 q1219 :); have q1221 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 19 q35 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Tropic.Op.divRow q14 q36 q21) q1220 :);
     have q1222 := (Tropic.Mag.ofUnit _ _ q46 _ q1221 :); have q1223 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q176 _ q1222) _ (@Tropic.Mag.plus q14 q52 q46 _ q288 _ q289) :); have q1226 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ q1221)) _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q32 q45 q960 q226))) :); have q1227 := (Tropic.Mag.plus _ _ _ _ q1226 _
     (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.times q14 q52 q372 _ q1004 2) _ (@Tropic.Mag.times q14 q52 q372 _ q1005 2)) :); have q1228 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _
     (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q963))) _
     (@Tropic.Mag.plus q14 q52 q372 _ q974 _ (@Tropic.Mag.weak q14 q52 q372 q57 q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (@Tropic.Step.promo_cmp q14 q27 q36 _
     (Classical.byContradiction q1198)) (Tropic.Step.cmp_link _ _ _ _ q973 q199) (Tropic.Mag.twoMark q14 q372))) :); have q1233 := (fun (q1224 : ¬Tropic.Cmp q14 q57 q32 q37) => have q1229 := (Tropic.Mag.plus _ _ _ _ q1228 _
     (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.plus q14 q52 q372 _ q975 _ (@Tropic.Mag.times q14 q52 q372 _ q1144 2)) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.strong q14 q52 q372 q57 q37 _
     (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1224 q1220) _ q1145)) :); have q1230 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1225 _ q1227) _ q1229 :);
     have q1231 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q963 _ q1230
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q1231 q395) :) :); have q1234 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Classical.byContradiction q1233) q226 (Tropic.Mag.twoMark q14 q46) :); have q1239 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 _ q47 _
     (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b (@Tropic.Step.prod_nz q14 q27 q44 q47 (Tropic.Op.divRow q14 q27 q42) (Tropic.Step.cmp_link _ _ _ _ q973 q199) q242) q283) _ q176) _
     (@Tropic.Mag.plus q14 q52 q46 _ q1222 _ q288) :); have q1249 := (Tropic.Mag.plus _ _ _ _ q1238 _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 _ q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b (@Tropic.Step.prod_nz q14 q27 q44 q47 (Tropic.Op.divRow q14 q27 q42) (Tropic.Step.cmp_link _ _ _ _ q973 q199) q242) q283) _ (Tropic.Mag.plus _ _ _ _ q176 _ q1222)) :); have q1260 := (fun
     (q1255 : Tropic.Cmp q14 q57 q36 q37) => have q1256 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ q176 _ (@Tropic.Mag.plus q14 q52 q46 _ q1222 _ q288)) _ (@Tropic.Mag.plus q14 q52 q46 _ q289 _
     (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q1255 q1216 (Tropic.Mag.twoMark q14 q46)) _
     (@Tropic.Mag.weak q14 q52 q46 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (Tropic.Mag.twoMark q14 q46)))) :);
     have q1257 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q1256 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1258 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q1257 :); have q1259 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1258 q113 :); (Tropic.Mag.finish _ _ q1259 :) :); have q1261 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q1260 :);
     have q1277 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Classical.byContradiction q1233) q226 (Tropic.Mag.twoMark q14 q372) :); have q1415 := (fun
     (q1199 : ¬Tropic.Good q14 true true q36) => have q1350 := (fun (q1242 : Tropic.Cmp q14 q57 q29 q34) => have q1285 := (fun (q1283 : Tropic.Good q14 true true q34) => have q1284 := (Tropic.Step.sign_zero _ q34
     (@Tropic.Op.maxY q14 q29 _) q1283 :); (Tropic.Step.cmp_link _ _ _ _ q1242 q199 q1284 :) :); have q1287 := (fun (q1279 : ¬Tropic.Cmp q14 q57 q34 q32) => have q1280 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1279 :); have q1281 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q1280 2 :); have q1282 := (Tropic.Lin.plus _ _ _ _ _ q1281 (Tropic.Pack.spot
     (Nat.pow 45 16)) q186 :); (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 16))))
     (Tropic.Lin.plus _ _ _ _ _ q183 _ q1282) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1285 :) :); have q1288 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl)
     (Classical.byContradiction q1287) (Tropic.Step.cmp_link _ _ _ _ q1242 q199) (Tropic.Mag.twoMark q14 q372) :); have q1293 := (fun (q1262 : Tropic.Promo q14 true q36 q45) => have q1266 := (fun (q1264 : Tropic.Good q14 true true q40) =>
     have q1265 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q1264 :); (Tropic.Step.promo_sign _ _ _ _ q1262 q1265 :) :); have q1268 := (fun (q1263 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1263))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1266 :); have q1269 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q1268) :); have q1272 := (fun (q1270 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1262) q1216 (Tropic.Step.prod_right q14 q21 q40 q45 rfl q1270) :);
     have q1273 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q1269 q1272) q242 :); have q1274 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ q1221) _
     (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl
     (@Tropic.Step.cmp_link q14 q57 q36 q45 (Tropic.Step.promo_cmp _ _ _ _ q1262) q1216))) :); have q1275 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (Tropic.Mag.negUnit _ _ _ q175)) _ q1274 :);
     have q1276 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q1273))) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1269 q1272 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q1242 q199 (Tropic.Mag.twoMark q14 q372))) :); have q1278 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q1262) q1216 (Tropic.Mag.twoMark q14 q372) :); have q1289 := (Tropic.Mag.plus _ _ _ _ q1277 _ (Tropic.Mag.plus _ _ _ _ q1278 _ q1288) :); have q1290 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q371 _ q1275) _ (Tropic.Mag.plus _ _ _ _ q1276 _ q1289) :); have q1291 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q1273 _ q1290 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q1291 q395) :) :);
     have q1294 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q1293 :); have q1295 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q1294 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 35))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :); have q1296 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q1261 _ q1295 :); have q1299 := (fun
     (q1251 : ¬Tropic.Cmp q14 q57 q36 q28) => have q1252 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q1251 :); have q1253 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 23))) q1252 2 :); have q1254 := (Tropic.Lin.plus _ _ _ _ _ q1253 (Tropic.Pack.spot (Nat.pow 45 16)) q342 :); have q1297 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q310 _ q1254) _ q1296 :);
     (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot
     (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2)
     (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 35)))))) q1297 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1199 :) :); have q1300 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl)
     (Classical.byContradiction q1299) q1216 (Tropic.Mag.twoMark q14 q46) :); have q1338 := (fun (q1244 : Tropic.Promo q14 true q28 q27) => have q1250 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1244) q1164 (Tropic.Mag.twoMark q14 q46) :); have q1306 := (fun (q1248 : Tropic.Cmp q14 q57 q34 q37) => have q1301 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q1250 _ q1300) _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (Tropic.Mag.twoMark q14 q46)) _ (@Tropic.Mag.weak q14 q52 q46 q57 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q1248
     (Tropic.Step.cmp_link _ _ _ _ q1242 q199) (Tropic.Mag.twoMark q14 q46))) :); have q1302 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ q288 _ (@Tropic.Mag.plus q14 q52 q46 _ q289 _ (@Tropic.Mag.weak q14 q52 q46 q57 q29 _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q1242 q199 (Tropic.Mag.twoMark q14 q46)))) _ q1301 :); have q1303 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q1249 _ q1302) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1304 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q1303 :); have q1305 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1304 q113 :); (Tropic.Mag.finish _ _ q1305 :) :); have q1307 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q1306 :);
     have q1308 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q1307 2 :); have q1314 := (fun (q1247 : ¬Tropic.Promo q14 true q34 q45) => have q1309 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q1247 :); have q1310 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q1309 2 :); have q1311 := (Tropic.Lin.plus _ _ _ _ _ q1308 _
     (Tropic.Lin.plus _ _ _ _ _ q1310 _ q421) :); have q1312 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q253 _ q254) _ q1311 :); (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18))
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) 2) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15))
     (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) 2)))) q1312 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1285 :) :); have q1317 := (fun (q1246 : Tropic.Good q14 true true q40) =>
     have q1315 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q1246 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1314) q1315 :) :); have q1319 := (fun (q1245 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1245))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1317 :); have q1320 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q1319) :); have q1322 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1314) :); have q1324 := (fun (q1321 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ q1322
     (Tropic.Step.cmp_link _ _ _ _ q1242 q199) (Tropic.Step.prod_right q14 q21 q40 q45 rfl q1321) :); have q1325 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q1320 q1324) q242 :);
     have q1329 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q437 _ q1221) _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q34 q45 q1322 (Tropic.Step.cmp_link _ _ _ _ q1242 q199)))) :); have q1330 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 _ q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b (@Tropic.Step.prod_nz q14 q27 q44 q47
     (Tropic.Op.divRow q14 q27 q42) (Tropic.Step.cmp_link _ _ _ _ q973 q199) q242) q444) _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (Tropic.Mag.negUnit _ _ _ q175))) _ q1329 :); have q1331 := (Tropic.Mag.weak _ _ _ q57 _ _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1320 q1324 (Tropic.Mag.twoMark q14 q437) :); have q1332 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q437 _
     (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl)
     (Tropic.Op.divRow q14 q39 q42) q1325))) _ q1331 :); have q1333 := (Tropic.Mag.plus _ _ _ _ q1332 _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.times q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q29 _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q1242 q199 (Tropic.Mag.twoMark q14 q437)) 2) _ (@Tropic.Mag.weak q14 q52 q437 q57 q32 _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Classical.byContradiction q1233) q226 (Tropic.Mag.twoMark q14 q437))) :); have q1334 := (Tropic.Mag.plus _ _ _ _ q1333 _
     (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q1244) q1164 (Tropic.Mag.twoMark q14 q437)) _ (@Tropic.Mag.weak q14 q52 q437 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl)
     (Classical.byContradiction q1299) q1216 (Tropic.Mag.twoMark q14 q437))) _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q45 _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q1322 (Tropic.Step.cmp_link _ _ _ _ q1242 q199) (Tropic.Mag.twoMark q14 q437)) _ (@Tropic.Mag.weak q14 q52 q437 q57 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q32 _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q1287) (Tropic.Step.cmp_link _ _ _ _ q1242 q199) (Tropic.Mag.twoMark q14 q437)))) :); have q1335 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q1328 _ q1330) _ q1334 :); have q1336 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@error G κ C V A qi1 X f m s h)) q1325 _ q1335 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q246 q1336) :) :); have q1339 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q1338 :); have q1344 := (fun (q1243 : ¬Tropic.Cmp q14 q57 q28 q32) => have q1340 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1243 :);
     have q1341 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q1340 (Tropic.Pack.spot (Nat.pow 45 18)) q460 :); have q1342 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 22))) q1339 _ q1341 :); (Tropic.Lin.finish q14 q52 true q28 true (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q236 _ q1342) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1213 :) :); have q1345 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q1344) q1164 (Tropic.Mag.twoMark q14 q46) :); have q1346 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q1234 _ q1345) _ (@Tropic.Mag.plus q14 q52 q46 _ q1300 _ (@Tropic.Mag.weak q14 q52 q46 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (Tropic.Mag.twoMark q14 q46))) :); have q1347 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q1223 _ q1346)
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1348 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q105) q1347 :); have q1349 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1348 q113 :);
     (Tropic.Mag.finish _ _ q1349 :) :); have q1351 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q1350 :); have q1354 := (fun (q1240 : ¬Tropic.Cmp q14 q57 q29 q33) =>
     have q1241 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q1240 :); have q1352 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 16)) q1241 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 18))) q1351 :); (Tropic.Lin.finish q14 q52 false q29 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18)))))
     (Tropic.Lin.plus _ _ _ _ _ q193 _ q1352) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) q199 :) :); have q1355 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl)
     (Classical.byContradiction q1354) q199 (Tropic.Mag.twoMark q14 q46) :); have q1363 := (fun (q1360 : Tropic.Good q14 true true q33) => have q1361 := (Tropic.Step.sign_zero _ q33 (@Tropic.Op.maxX q14 q29 _) q1360 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1354) q199 q1361 :) :); have q1365 := (fun (q1356 : ¬Tropic.Promo q14 true q33 q32) => have q1357 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1356 :); have q1358 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q1357 2 :); have q1359 := (Tropic.Lin.plus _ _ _ _ _ q1358 (Tropic.Pack.spot
     (Nat.pow 45 18)) q206 :); (Tropic.Lin.finish q14 q52 true q33 true (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 18))))
     (Tropic.Lin.plus _ _ _ _ _ q209 _ q1359) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1363 :) :); have q1366 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1365) :); have q1367 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1354) q199 :); have q1368 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1366 q1367 (Tropic.Mag.twoMark q14 q46) :);
     have q1369 := (Tropic.Mag.plus _ _ _ _ q1355 _ (Tropic.Mag.plus _ _ _ _ q1368 _ q289) :); have q1381 := (fun (q1373 : Tropic.Cmp q14 q57 q36 q51) => have q1374 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q1373 q1216 (Tropic.Mag.twoMark q14 q46) :); have q1375 := (Tropic.Mag.plus _ _ _ _ q1374 _ (@Tropic.Mag.plus q14 q52 q46 _
     (@Tropic.Mag.weak q14 q52 q46 q57 q51 _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (@Tropic.Step.promo_cmp q14 q51 q27 _ (Classical.byContradiction q1195))
     (Tropic.Step.cmp_link _ _ _ _ q1152 q1164) (Tropic.Mag.twoMark q14 q46)) _ q1355) :); have q1376 := (Tropic.Mag.plus _ _ _ _ q1375 _ (@Tropic.Mag.plus q14 q52 q46 _ (Tropic.Mag.plus _ _ _ _ q1368 _ q289) _
     (@Tropic.Mag.plus q14 q52 q46 _ q1234 _ (@Tropic.Mag.weak q14 q52 q46 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q147) q173
     (Tropic.Mag.twoMark q14 q46)))) :); have q1377 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1238 _ q1239) _ q1376 :); have q1378 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q1377
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1379 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q105) q1378 :); have q1380 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1379 q113 :);
     (Tropic.Mag.finish _ _ q1380 :) :); have q1382 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q1381 :); have q1392 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 45 40)) q1382 _ q1391 :); have q1395 := (fun (q1370 : ¬Tropic.Cmp q14 q57 q36 q28) => have q1371 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q1370 :);
     have q1372 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) q1371 3 :); have q1393 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q540 _ q542) _ (Tropic.Lin.plus _ _ _ _ _ q1372 _ q1392) :);
     (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 38)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 24)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 39))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20)))) 2) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 15))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 25)) 2)))) q1393 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1199 :) :); have q1396 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl)
     (Classical.byContradiction q1395) q1216 (Tropic.Mag.twoMark q14 q46) :); have q1403 := (fun (q1236 : Tropic.Promo q14 true q28 q27) => have q1398 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ q1234 _
     (@Tropic.Mag.weak q14 q52 q46 q57 q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (@Tropic.Step.promo_cmp q14 q28 q27 _ q1236) q1164 (Tropic.Mag.twoMark q14 q46))) _
     (Tropic.Mag.plus _ _ _ _ q1396 _ q1397) :); have q1399 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1238 _ q1239) _ (Tropic.Mag.plus _ _ _ _ q1369 _ q1398) :); have q1400 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q1399 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1401 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl)
     (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q1400 :); have q1402 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1401 q113 :); (Tropic.Mag.finish _ _ q1402 :) :); have q1404 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q1403 :); have q1409 := (fun
     (q1235 : ¬Tropic.Cmp q14 q57 q28 q32) => have q1405 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1235 :); have q1406 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) q1405 (Tropic.Pack.spot (Nat.pow 45 18)) q460 :); have q1407 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q1404 _ q1406 :); (Tropic.Lin.finish q14 q52 true q28 true
     (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14))
     (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))))
     (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.spot (Nat.pow 45 18)))))
     (Tropic.Lin.plus _ _ _ _ _ q236 _ q1407) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1213 :) :); have q1410 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl)
     (Classical.byContradiction q1409) q1164 (Tropic.Mag.twoMark q14 q46) :); have q1411 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1234 _ q1410) _ (Tropic.Mag.plus _ _ _ _ q1396 _ q1397) :);
     have q1412 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q1223 _ q1411) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1413 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q1412 :); have q1414 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1413 q113 :); (Tropic.Mag.finish _ _ q1414 :) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1198)
     (Classical.byContradiction q1415) :) :); have q1418 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q1417 :); have q1419 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q1151)
     (Tropic.Pack.spot (Nat.pow 45 40)) q1418 :); have q1430 := (fun (q1146 : ¬Tropic.Cmp q14 q57 q28 q32) => have q1420 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1146 :);
     have q1421 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q1420 2 :); have q1428 := (Tropic.Lin.plus _ _ _ _ _ q1421 _ (Tropic.Lin.plus _ _ _ _ _ q1422 _ q1427) :);
     (Tropic.Lin.finish q14 q52 true q28 true (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) 2) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 38)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 24)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 39))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 39))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 23))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) 2) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) 2)))) (Tropic.Pack.spot (Nat.pow 45 40))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 18)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 25)) 2))))
     (Tropic.Lin.plus _ _ _ _ _ q1419 _ q1428) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1213 :) :); have q1431 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl)
     (Classical.byContradiction q1430) q1164 (Tropic.Mag.twoMark q14 q372) :); have q1432 := (Tropic.Mag.plus _ _ _ _ q1144 _ (Tropic.Mag.plus _ _ _ _ q1145 _ q1431) :); have q1433 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q14 q52 q372 _ q974 _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q1001
     (Tropic.Step.cmp_link _ _ _ _ q973 q199) (Tropic.Mag.twoMark q14 q372)) _ q975)) _ q1432 :); have q1434 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q963 _ (Tropic.Mag.plus _ _ _ _ q1007 _ q1433) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q1434 q395) :) :);
     have q1437 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q1436 :); have q1442 := (fun (q1000 : ¬Tropic.Cmp q14 q57 q27 q36) => have q1438 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q1000 :); have q1439 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 23)) q1437 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))) q1438 :);
     have q1440 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q27 _ (@Tropic.Lin.rzNeg q14 q52 _ q297)) _ q1439 :); (Tropic.Lin.finish q14 q52 false q27 true (Tropic.Pack.spot (Nat.pow 45 22))
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) q1440 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q973 q199) :) :);
     have q1443 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1442) (Tropic.Step.cmp_link _ _ _ _ q973 q199) :); have q1447 := (Tropic.Mag.ofUnit _ _ q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q36 _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q35 _ (Tropic.spot_intro q14 q52 19 q35 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Tropic.Op.divRow q14 q36 q21) (@Tropic.Step.prod_nz q14 q36 q35 q37
     (Tropic.Op.divRow q14 q36 q21) q1443 q1219))) :); have q1448 := (Tropic.Mag.plus _ _ _ _ q1447 _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q32 q45 q960 q226))) :); have q1449 := (Tropic.Mag.plus _ _ _ _ q1448 _
     (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.times q14 q52 q372 _ q1004 2) _ (@Tropic.Mag.times q14 q52 q372 _ q1005 2)) :); have q1450 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _
     (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q963))) _
     (@Tropic.Mag.plus q14 q52 q372 _ q974 _ (@Tropic.Mag.weak q14 q52 q372 q57 q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Classical.byContradiction q1442)
     (Tropic.Step.cmp_link _ _ _ _ q973 q199) (Tropic.Mag.twoMark q14 q372))) :); have q1455 := (fun (q1446 : ¬Tropic.Cmp q14 q57 q32 q37) => have q1451 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q372 _ q975 _
     (@Tropic.Mag.times q14 q52 q372 _ q1144 2)) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.strong q14 q52 q372 q57 q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1446
     (@Tropic.Step.prod_nz q14 q36 q35 q37 (Tropic.Op.divRow q14 q36 q21) q1443 q1219)) _ q1145) :); have q1452 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1225 _ q1449) _ (Tropic.Mag.plus _ _ _ _ q1450 _ q1451) :);
     have q1453 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q963 _ q1452
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q1453 q395) :) :); have q1984 := (fun (q1445 : ¬Tropic.Good q14 true true q37) => have q1456 := (Tropic.Step.promo_intro _ _ _ _
     (Classical.byContradiction q1455) q1445 :); have q1457 := (Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1456) q226 :); have q1458 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 19 q35 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Tropic.Op.divRow q14 q36 q21) q1457 :); have q1459 := (Tropic.Mag.ofUnit _ _ q46 _ q1458 :); have q1460 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q176 _ q1459) _ (@Tropic.Mag.plus q14 q52 q46 _ q288 _ q289) :); have q1461 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q1456) q226 (Tropic.Mag.twoMark q14 q46) :); have q1487 := (fun (q1484 : Tropic.Good q14 false false q36) => have q1485 := (Tropic.Step.prod_left q14 q36 q35 q37 (Tropic.Op.divRow q14 q36 q21) q1484 :);
     (Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1456) q226 q1485 :) :); have q1520 := (fun (q1515 : Tropic.Cmp q14 q57 q36 q37) => have q1516 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ q176 _
     (@Tropic.Mag.plus q14 q52 q46 _ q1459 _ q288)) _ (@Tropic.Mag.plus q14 q52 q46 _ q289 _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q37 _
     (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q1515 q1487 (Tropic.Mag.twoMark q14 q46)) _ q1397)) :); have q1517 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q1516
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1518 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q105) q1517 :); have q1519 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1518 q113 :);
     (Tropic.Mag.finish _ _ q1519 :) :); have q1521 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q1520 :); have q1537 := (Tropic.Mag.weak _ _ _ q57 _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1456) q226 (Tropic.Mag.twoMark q14 q372) :); have q1560 := (fun (q1558 : Tropic.Good q14 true true q36) =>
     have q1559 := (Tropic.Step.prod_sign q14 q36 q35 q37 (Tropic.Op.divRow q14 q36 q21) true false q1558 (Classical.byContradiction q356) :); (Tropic.Step.promo_sign _ _ _ _ q1456 q1559 :) :); have q1810 := (fun
     (q1479 : Tropic.Promo q14 true q36 q27) => have q1495 := (Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1479) q1487 :); have q1496 := (Tropic.Step.prod_nz _ q27 _ q47 (Tropic.Op.divRow q14 q27 q42) q1495 q242 :);
     have q1497 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) (Tropic.Op.divRow q14 q27 q42) q1496 :);
     have q1498 := (Tropic.Mag.ofUnit _ _ q46 _ (Tropic.Mag.negUnit _ _ _ q1497) :); have q1499 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q46 _ (@Tropic.Mag.ofMul q14 q52 q29 _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (@Tropic.Op.divRow q14 q29 q42) (@Tropic.Step.cmp_link q14 _ q15 _
     (Classical.byContradiction q197) q19))) _ (Tropic.Mag.plus _ _ _ _ q284 _ q1498) :); have q1500 := (Tropic.Mag.plus _ _ _ _ q1499 _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 _ q47 _
     (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b q1496 q283) _ q176) _ (@Tropic.Mag.plus q14 q52 q46 _ q1459 _ q288)) :); have q1728 := (fun
     (q1488 : ¬Tropic.Good q14 false false q28) => have q1605 := (fun (q1604 : Tropic.Good q14 true true q28) => q1488 (Tropic.Step.sign_zero _ _ q464 q1604) :); have q1613 := (fun (q1503 : Tropic.Cmp q14 q57 q29 q34) => have q1545 := (fun
     (q1543 : Tropic.Good q14 true true q34) => have q1544 := (Tropic.Step.sign_zero _ q34 (@Tropic.Op.maxY q14 q29 _) q1543 :); (Tropic.Step.cmp_link _ _ _ _ q1503 q199 q1544 :) :); have q1547 := (fun
     (q1539 : ¬Tropic.Cmp q14 q57 q34 q32) => have q1540 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1539 :); have q1541 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) q1540 2 :); have q1542 := (Tropic.Lin.plus _ _ _ _ _ q1541 (Tropic.Pack.spot (Nat.pow 45 16)) q186 :); (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18))
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15)))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Lin.plus _ _ _ _ _ q183 _ q1542) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1545 :) :);
     have q1548 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q1547) (Tropic.Step.cmp_link _ _ _ _ q1503 q199)
     (Tropic.Mag.twoMark q14 q372) :); have q1553 := (fun (q1522 : Tropic.Promo q14 true q36 q45) => have q1526 := (fun (q1524 : Tropic.Good q14 true true q40) =>
     have q1525 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q1524 :); (Tropic.Step.promo_sign _ _ _ _ q1522 q1525 :) :); have q1528 := (fun (q1523 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1523))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1526 :); have q1529 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q1528) :); have q1532 := (fun (q1530 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1522) q1487 (Tropic.Step.prod_right q14 q21 q40 q45 rfl q1530) :);
     have q1533 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q1529 q1532) q242 :); have q1534 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ q1458) _
     (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl
     (@Tropic.Step.cmp_link q14 q57 q36 q45 (Tropic.Step.promo_cmp _ _ _ _ q1522) q1487))) :); have q1535 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (Tropic.Mag.negUnit _ _ _ q175)) _ q1534 :);
     have q1536 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q1533))) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1529 q1532 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q1503 q199 (Tropic.Mag.twoMark q14 q372))) :); have q1538 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q1522) q1487 (Tropic.Mag.twoMark q14 q372) :); have q1549 := (Tropic.Mag.plus _ _ _ _ q1537 _ (Tropic.Mag.plus _ _ _ _ q1538 _ q1548) :); have q1550 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q371 _ q1535) _ (Tropic.Mag.plus _ _ _ _ q1536 _ q1549) :); have q1551 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q1533 _ q1550 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q1551 q395) :) :);
     have q1554 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q1553 :); have q1555 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q1554 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 35))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :); have q1556 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q1521 _ q1555 :); have q1562 := (fun
     (q1511 : ¬Tropic.Cmp q14 q57 q36 q28) => have q1512 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q1511 :); have q1513 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 23))) q1512 2 :); have q1514 := (Tropic.Lin.plus _ _ _ _ _ q1513 (Tropic.Pack.spot (Nat.pow 45 16)) q342 :); have q1557 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q310 _ q1514) _ q1556 :);
     (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot
     (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2)
     (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 35)))))) q1557 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1560 :) :); have q1563 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl)
     (Classical.byContradiction q1562) q1487 (Tropic.Mag.twoMark q14 q46) :); have q1599 := (fun (q1505 : Tropic.Promo q14 true q28 q27) => have q1510 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1505) q1488 (Tropic.Mag.twoMark q14 q46) :); have q1570 := (fun (q1509 : Tropic.Cmp q14 q57 q34 q37) => have q1564 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q1510 _ q1563) _ (@Tropic.Mag.plus q14 q52 q46 _ q1397 _ (@Tropic.Mag.weak q14 q52 q46 q57 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q1509
     (Tropic.Step.cmp_link _ _ _ _ q1503 q199) (Tropic.Mag.twoMark q14 q46))) :); have q1565 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ q288 _ (@Tropic.Mag.plus q14 q52 q46 _ q289 _ (@Tropic.Mag.weak q14 q52 q46 q57 q29 _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q1503 q199 (Tropic.Mag.twoMark q14 q46)))) _ q1564 :); have q1566 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ q1499 _
     (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 _ q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b q1496 q283) _ (Tropic.Mag.plus _ _ _ _ q176 _ q1459))) _ q1565 :);
     have q1567 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q1566 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1568 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q1567 :); have q1569 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1568 q113 :); (Tropic.Mag.finish _ _ q1569 :) :); have q1571 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q1570 :);
     have q1572 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q1571 2 :); have q1578 := (fun (q1508 : ¬Tropic.Promo q14 true q34 q45) => have q1573 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q1508 :); have q1574 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q1573 2 :); have q1575 := (Tropic.Lin.plus _ _ _ _ _ q1572 _
     (Tropic.Lin.plus _ _ _ _ _ q1574 _ q421) :); have q1576 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q253 _ q254) _ q1575 :); (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18))
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) 2) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15))
     (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) 2)))) q1576 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1545 :) :); have q1581 := (fun (q1507 : Tropic.Good q14 true true q40) =>
     have q1579 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q1507 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1578) q1579 :) :); have q1583 := (fun (q1506 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1506))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1581 :); have q1584 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q1583) :); have q1586 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1578) :); have q1588 := (fun (q1585 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ q1586
     (Tropic.Step.cmp_link _ _ _ _ q1503 q199) (Tropic.Step.prod_right q14 q21 q40 q45 rfl q1585) :); have q1589 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q1584 q1588) q242 :);
     have q1590 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q437 _ q1458) _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q34 q45 q1586 (Tropic.Step.cmp_link _ _ _ _ q1503 q199)))) :); have q1591 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 _ q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b q1496 q444) _ (@Tropic.Mag.ofUnit q14 q52 q437 _
     (Tropic.Mag.negUnit _ _ _ q175))) _ q1590 :); have q1592 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q437 _ (Tropic.Mag.times _ _ _ _ q438 2) _ (@Tropic.Mag.plus q14 q52 q437 _ (Tropic.Mag.times _ _ _ _ q445 2) _
     (@Tropic.Mag.ofUnit q14 q52 q437 _ (Tropic.Mag.negUnit _ _ _ q1497)))) _ q1591 :); have q1593 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1584 q1588
     (Tropic.Mag.twoMark q14 q437) :); have q1594 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q1589))) _ q1593 :); have q1595 := (Tropic.Mag.plus _ _ _ _ q1594 _ (@Tropic.Mag.plus q14 q52 q437 _
     (@Tropic.Mag.times q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q1503 q199 (Tropic.Mag.twoMark q14 q437)) 2) _
     (@Tropic.Mag.weak q14 q52 q437 q57 q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1456) q226 (Tropic.Mag.twoMark q14 q437))) :);
     have q1596 := (Tropic.Mag.plus _ _ _ _ q1595 _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q27 _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1505) q1488 (Tropic.Mag.twoMark q14 q437)) _ (@Tropic.Mag.weak q14 q52 q437 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Classical.byContradiction q1562) q1487 (Tropic.Mag.twoMark q14 q437))) _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q1586 (Tropic.Step.cmp_link _ _ _ _ q1503 q199) (Tropic.Mag.twoMark q14 q437)) _ (@Tropic.Mag.weak q14 q52 q437 q57 q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q1547) (Tropic.Step.cmp_link _ _ _ _ q1503 q199) (Tropic.Mag.twoMark q14 q437)))) :);
     have q1597 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q1589 _
     (Tropic.Mag.plus _ _ _ _ q1592 _ q1596) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q246 q1597) :) :); have q1600 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q1599 :); have q1607 := (fun (q1504 : ¬Tropic.Cmp q14 q57 q28 q32) => have q1601 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1504 :);
     have q1602 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q1601 (Tropic.Pack.spot (Nat.pow 45 18)) q460 :); have q1603 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 22))) q1600 _ q1602 :); (Tropic.Lin.finish q14 q52 true q28 true (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q236 _ q1603) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1605 :) :); have q1608 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q1607) q1488 (Tropic.Mag.twoMark q14 q46) :); have q1609 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q1461 _ q1608) _ (@Tropic.Mag.plus q14 q52 q46 _ q1563 _ q1397) :); have q1610 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q1460 _ q1609)
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1611 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q105) q1610 :); have q1612 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1611 q113 :);
     (Tropic.Mag.finish _ _ q1612 :) :); have q1614 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q1613 :); have q1617 := (fun (q1501 : ¬Tropic.Cmp q14 q57 q29 q33) =>
     have q1502 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q1501 :); have q1615 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 16)) q1502 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 18))) q1614 :); (Tropic.Lin.finish q14 q52 false q29 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18)))))
     (Tropic.Lin.plus _ _ _ _ _ q193 _ q1615) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) q199 :) :); have q1618 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl)
     (Classical.byContradiction q1617) q199 (Tropic.Mag.twoMark q14 q46) :); have q1626 := (fun (q1623 : Tropic.Good q14 true true q33) => have q1624 := (Tropic.Step.sign_zero _ q33 (@Tropic.Op.maxX q14 q29 _) q1623 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1617) q199 q1624 :) :); have q1628 := (fun (q1619 : ¬Tropic.Promo q14 true q33 q32) => have q1620 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1619 :); have q1621 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q1620 2 :); have q1622 := (Tropic.Lin.plus _ _ _ _ _ q1621 (Tropic.Pack.spot
     (Nat.pow 45 18)) q206 :); (Tropic.Lin.finish q14 q52 true q33 true (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 18))))
     (Tropic.Lin.plus _ _ _ _ _ q209 _ q1622) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1626 :) :); have q1629 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1628) :); have q1630 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1617) q199 :); have q1631 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1629 q1630 (Tropic.Mag.twoMark q14 q46) :);
     have q1632 := (Tropic.Mag.plus _ _ _ _ q1618 _ (Tropic.Mag.plus _ _ _ _ q1631 _ q289) :); have q1650 := (fun (q1492 : Tropic.Cmp q14 q57 q36 q28) => have q1638 := (fun (q1494 : Tropic.Promo q14 true q28 q27) =>
     have q1633 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ q1461 _ (@Tropic.Mag.weak q14 q52 q46 q57 q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl)
     (@Tropic.Step.promo_cmp q14 q28 q27 _ q1494) q1488 (Tropic.Mag.twoMark q14 q46))) _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q1492 q1487 (Tropic.Mag.twoMark q14 q46)) _ q1397) :); have q1634 := (Tropic.Mag.plus _ _ _ _ q1500 _ (Tropic.Mag.plus _ _ _ _ q1632 _ q1633) :);
     have q1635 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q1634 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1636 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q1635 :); have q1637 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1636 q113 :); (Tropic.Mag.finish _ _ q1637 :) :); have q1639 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q1638 :); have q1644 := (fun
     (q1493 : ¬Tropic.Cmp q14 q57 q28 q32) => have q1640 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1493 :); have q1641 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) q1640 (Tropic.Pack.spot (Nat.pow 45 18)) q460 :); have q1642 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q1639 _ q1641 :); (Tropic.Lin.finish q14 q52 true q28 true
     (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14))
     (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))))
     (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.spot (Nat.pow 45 18)))))
     (Tropic.Lin.plus _ _ _ _ _ q236 _ q1642) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1605 :) :); have q1645 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl)
     (Classical.byContradiction q1644) q1488 (Tropic.Mag.twoMark q14 q46) :); have q1646 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1461 _ q1645) _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q36 _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q1492 q1487 (Tropic.Mag.twoMark q14 q46)) _ q1397) :); have q1647 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q1460 _ q1646) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1648 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q1647 :); have q1649 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1648 q113 :); (Tropic.Mag.finish _ _ q1649 :) :); have q1651 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q1650 :);
     have q1652 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) q1651 2 :); have q1653 := (Tropic.Lin.plus _ _ _ _ _ q1652 (Tropic.Pack.spot (Nat.pow 45 16)) q342 :); have q1659 := (fun
     (q1491 : ¬Tropic.Promo q14 true q36 q45) => have q1654 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q1491 :); have q1655 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 31))) q1654 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :); have q1656 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 21))) q1521 _ q1655 :); have q1657 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q310 _ q1653) _ q1656 :); (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20))
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35))
     (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2) (Tropic.Pack.spot (Nat.pow 45 16))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))))) q1657 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q1560 :) :); have q1662 := (fun (q1490 : Tropic.Good q14 true true q40) => have q1660 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q1490 :); (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q1659) q1660 :) :); have q1664 := (fun (q1489 : ¬Tropic.Promo q14 true q40 q39) => Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _ (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _ (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1489))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1662 :); have q1665 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1664) :); have q1667 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q1659) :); have q1669 := (fun (q1666 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ q1667 q1487 (Tropic.Step.prod_right q14 q21 q40 q45 rfl q1666) :);
     have q1670 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q1665 q1669) q242 :); have q1671 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1665 q1669 (Tropic.Mag.twoMark q14 q372) :); have q1672 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q1670))) _ q1671 :);
     have q1673 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.scaleLB q14 q52 q372 q11 _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl)) _ q745) _ q1672 :); have q1674 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q14 q52 q372 _ q371 _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (Tropic.Mag.negUnit _ _ _ q175)) _ (@Tropic.Mag.ofUnit q14 q52 q372 _ q1458))) _ q1673 :);
     have q1677 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) q1651 3 :); have q1683 := (fun (q1680 : ¬Tropic.Good q14 true false q40) =>
     have q1681 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 (Tropic.Step.sign_cover _ _ q1680) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1659) q1681 :) :); have q1685 := (fun
     (q1679 : Tropic.Promo q14 false q36 q40) => Tropic.Step.promo_sign _ _ _ _ q1679 (Classical.byContradiction q1683) :); have q1686 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q1685 :);
     have q1687 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 25)) q1686 2 :); have q1691 := (fun (q1676 : ¬Tropic.Cmp q14 q57 q36 q51) => have q1678 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q1676 :); have q1688 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 40)) q1678 _ q1687 :); have q1689 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q540 _ q542) _
     (Tropic.Lin.plus _ _ _ _ _ q1677 _ q1688) :); (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 45 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 24)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot
     (Nat.pow 45 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 39))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 39)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) 2)))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 45 25)) 2)))) q1689 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1560 :) :); have q1692 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) (Classical.byContradiction q1691) q1487 (Tropic.Mag.twoMark q14 q46) :); have q1698 := (fun (q1675 : Tropic.Cmp q14 q57 q51 q27) => have q1693 := (Tropic.Mag.plus _ _ _ _ q1692 _
     (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q51 _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q1675 (@Tropic.Step.cmp_link q14 q57 q36 q51
     (Classical.byContradiction q1691) q1487) (Tropic.Mag.twoMark q14 q46)) _ q1618) :); have q1694 := (Tropic.Mag.plus _ _ _ _ q1693 _ (@Tropic.Mag.plus q14 q52 q46 _ (Tropic.Mag.plus _ _ _ _ q1631 _ q289) _
     (@Tropic.Mag.plus q14 q52 q46 _ q1461 _ q1397)) :); have q1695 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q1500 _ q1694) (@Tropic.checked q14 q52 _ 45 rfl rfl) :);
     have q1696 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q1695 :);
     have q1697 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1696 q113 :); (Tropic.Mag.finish _ _ q1697 :) :);
     have q1699 := (Tropic.Mag.strong _ _ q372 _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q1698 q1495 :); have q1700 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (Classical.byContradiction q1617) q199 (Tropic.Mag.twoMark q14 q372) :); have q1701 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q1699 _ q1700) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q33 _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1629 q1630
     (Tropic.Mag.twoMark q14 q372)) _ q759) :); have q1709 := (fun (q1703 : Tropic.Promo q14 true q51 q27) => have q1704 := (Tropic.Mag.plus _ _ _ _ q1692 _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q51 _
     (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (@Tropic.Step.promo_cmp q14 q51 q27 _ q1703) (@Tropic.Step.cmp_link q14 q57 q36 q51 (Classical.byContradiction q1691) q1487)
     (Tropic.Mag.twoMark q14 q46)) _ q1618) :); have q1705 := (Tropic.Mag.plus _ _ _ _ q1704 _ (@Tropic.Mag.plus q14 q52 q46 _ (Tropic.Mag.plus _ _ _ _ q1631 _ q289) _ (@Tropic.Mag.plus q14 q52 q46 _ q1461 _ q1397)) :);
     have q1706 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q1500 _ q1705) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1707 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q1706 :); have q1708 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1707 q113 :); (Tropic.Mag.finish _ _ q1708 :) :); have q1710 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q1709 :); have q1711 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q1710 2 :); have q1718 := (fun (q1716 : Tropic.Good q14 true false q51) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1691) q1487 (Tropic.Step.sign_zero _ _ q1716 q606) :); have q1720 := (fun (q1702 : ¬Tropic.Promo q14 true q51 q40) => have q1712 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q1702 :); have q1713 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) q1712 2 :); have q1714 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 45 23)) q584 _ q1713 :); have q1715 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q572 _ q574) _ (Tropic.Lin.plus _ _ _ _ _ q1711 _ q1714) :); (Tropic.Lin.finish q14 q52 true q51 false (Tropic.Pack.spot
     (Nat.pow 45 40)) (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 24)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 39)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) 2)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 15)) 2)) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) 2)))) q1715 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q1718 :) :); have q1721 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1720) :); have q1722 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1691) q1487 :);
     have q1723 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q1721 q1722 (Tropic.Mag.twoMark q14 q372) :); have q1724 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q1537 _ q1723) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q1479) q1487 (Tropic.Mag.twoMark q14 q372))) :); have q1725 := (Tropic.Mag.plus _ _ _ _ q1674 _ (Tropic.Mag.plus _ _ _ _ q1701 _ q1724) :); have q1726 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q1670 _ q1725 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q1726 q395) :) :); have q1730 := (fun (q1483 : Tropic.Cmp q14 q57 q36 q28) => Tropic.Step.cmp_link _ _ _ _ q1483 q1487 (Classical.byContradiction q1728) :);
     have q1731 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q1730 :); have q1732 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) q1731 2 :);
     have q1733 := (Tropic.Lin.plus _ _ _ _ _ q1732 (Tropic.Pack.spot (Nat.pow 45 16)) q342 :); have q1739 := (fun (q1482 : ¬Tropic.Promo q14 true q36 q45) => have q1734 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q1482 :); have q1735 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q1734 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))
     (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :); have q1736 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q1521 _ q1735 :); have q1737 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q310 _ q1733) _ q1736 :); (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot
     (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2) (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))))) q1737 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1560 :) :); have q1742 := (fun (q1481 : Tropic.Good q14 true true q40) =>
     have q1740 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q1481 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1739) q1740 :) :); have q1744 := (fun (q1480 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1480))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1742 :); have q1745 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q1744) :); have q1747 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1739) :); have q1749 := (fun (q1746 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ q1747 q1487
     (Tropic.Step.prod_right q14 q21 q40 q45 rfl q1746) :); have q1750 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q1745 q1749) q242 :); have q1751 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q14 q52 q641 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl
     (@Tropic.Step.cmp_link q14 q57 q36 q45 q1747 q1487))) _ (@Tropic.Mag.ofUnit q14 q52 q641 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q1750))) :); have q1752 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q642 _ q643) _
     (Tropic.Mag.plus _ _ _ _ q649 _ q1751) :); have q1757 := (fun (q1755 : Tropic.Cmp q14 q57 q29 q28) => Tropic.Step.cmp_link _ _ _ _ q1755 q199 (Classical.byContradiction q1728) :); have q1758 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q1757 :); have q1762 := (fun (q1753 : ¬Tropic.Cmp q14 q57 q29 q27) => have q1754 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q1753 :);
     have q1759 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q1754 (Tropic.Pack.spot (Nat.pow 45 23)) q1758 :); have q1760 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q29 _
     (@Tropic.Lin.rzNeg q14 q52 _ q307)) _ q1759 :); (Tropic.Lin.finish q14 q52 false q29 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.spot
     (Nat.pow 45 23)))) q1760 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q199 :) :); have q1763 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl)
     (Classical.byContradiction q1762) q199 (Tropic.Mag.twoMark q14 q641) :); have q1766 := (fun (q1764 : ¬Tropic.Promo q14 true q27 q36) => Tropic.Lin.finish q14 q52 true q27 true (Tropic.Pack.spot (Nat.pow 45 22))
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) (@Tropic.Lin.plus q14 q52 _ q27 _ (@Tropic.Lin.ofZero q14 q52 _ q27 _
     (@Tropic.Lin.rzNeg q14 q52 _ q297)) _ (@Tropic.Lin.plus q14 q52 _ q27 _ q969 _ (@Tropic.Lin.ofNotPromo q14 q52 q27 _ q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q1764))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl)
     (Tropic.Step.promo_sign _ _ _ _ q1479) :); have q1767 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1766) :); have q1768 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q1767 q1495 (Tropic.Mag.twoMark q14 q641) :); have q1769 := (Tropic.Mag.plus _ _ _ _ q1768 _ (@Tropic.Mag.plus q14 q52 q641 _ (@Tropic.Mag.weak q14 q52 q641 q57 q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1745 q1749 (Tropic.Mag.twoMark q14 q641)) _ (@Tropic.Mag.weak q14 q52 q641 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q45 _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q1747 q1487 (Tropic.Mag.twoMark q14 q641))) :); have q1770 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q652 _ q1763) _ q1769 :); have q1771 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q1750 _ (Tropic.Mag.plus _ _ _ _ q1752 _ q1770)
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1772 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q1771 q676) q686 :); have q1777 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _
     (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl
     (@Tropic.Step.cmp_link q14 q57 q36 q45 q1747 q1487))) _ (@Tropic.Mag.plus q14 q52 q372 _ q1004 _ q1005) :); have q1778 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _
     (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q1750))) _
     (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Classical.byContradiction q1762) q199
     (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q1767 q1495 (Tropic.Mag.twoMark q14 q372))) :);
     have q1783 := (fun (q1776 : Tropic.Cmp q14 q57 q21 q11) => have q1779 := (Tropic.Mag.plus _ _ _ _ q1778 _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1745 q1749 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q11 _
     (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q1776 q174 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q45 _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q1747 q1487 (Tropic.Mag.twoMark q14 q372)))) :); have q1780 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q371 _ q1777) _ q1779 :); have q1781 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q1750 _ q1780 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q1781 q395) :) :); have q1784 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q1783 :); have q1788 := (fun (q1775 : ¬Tropic.Promo q14 false q21 q22) =>
     have q1785 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) q1775 :); have q1786 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) q1784 (Tropic.Pack.spot
     (Nat.pow 45 0)) q1785 :); (Tropic.Lin.finish q14 q52 true q21 true (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.spot (Nat.pow 45 0))))
     (Tropic.Lin.plus _ _ _ _ _ q691 _ q1786) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q147) :) :); have q1789 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1788) :);
     have q1792 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1788) :); have q1794 := (fun (q1791 : Tropic.Promo q14 true q15 q22) => Tropic.Step.promo_sign _ _ _ _ q1791 (Tropic.Step.sign_cover _ _ q1792) :);
     have q1795 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) q1794 :); have q1796 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) q1795 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 4))) q121 :); have q1800 := (fun (q1790 : ¬Tropic.Promo q14 true q15 q21) => have q1797 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q1790 :);
     have q1798 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q15 _ q140) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) q1797 :); (Tropic.Lin.finish q14 q52 true q15 true (Tropic.Pack.spot (Nat.pow 45 1))
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))) (Tropic.Lin.plus _ _ _ _ _ q1798 _ q1796) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) (Tropic.Step.pos_one q14) :) :); have q1801 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q1800) :); have q1802 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q1801 q19 (Tropic.Mag.twoMark q14 (Scale.v G)) :);
     have q1803 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) q1789 q174 (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q1805 := (fun (q1774 : ¬Tropic.Cmp q14
     (Scale.v G) q15 q22) => have q1804 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q1774 (Tropic.Step.cmp_link _ q57 _ _ q1789 q174) _
     (Tropic.Mag.plus _ _ _ _ q1802 _ q1803) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q1804 :) :); have q1807 := (fun (q1773 : Tropic.Cmp q14 (Scale.v G) q11 q15) => @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q15 q22)
     (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q11) q1773) (Classical.byContradiction q1805) :); have q1808 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q1807 q19 _ q724 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q1772 q1808) :) :); have q1811 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q1810 :); have q1812 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q1811 3 :); have q1818 := (fun (q1478 : ¬Tropic.Promo q14 true q36 q40) =>
     have q1813 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q1478 :); have q1814 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) q1813 2 :);
     have q1815 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 40))) q730 _ q1814 :); have q1816 := (Tropic.Lin.plus _ _ _ _ _ q302 _ (Tropic.Lin.plus _ _ _ _ _ q1812 _ q1815) :);
     (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 24)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 39)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) 2)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 15)) 2)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) 3) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 40))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) 2)))) q1816 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q1560 :) :); have q1819 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1818) :); have q1821 := (fun (q1477 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1477))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1819 :); have q1822 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q1821) :); have q1823 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1818) :); have q1824 := (Tropic.Step.cmp_link _ q57 _ _ q1822 (Tropic.Step.cmp_link _ q57 _ _ q1823 q1487) :);
     have q1825 := (Tropic.Step.prod_nz _ q39 _ q43 (Tropic.Op.divRow q14 q39 q42) q1824 q242 :); have q1826 := (Tropic.Mag.plus _ _ _ _ q745 _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _
     (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q1825))) :);
     have q1827 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.ofUnit q14 q52 q372 _ q1458) _ (@Tropic.Mag.scaleLB q14 q52 q372 q11 _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl))) _ q1826 :); have q1844 := (fun
     (q1476 : Tropic.Cmp q14 q57 q29 q33) => have q1834 := (fun (q1832 : Tropic.Good q14 true true q33) => have q1833 := (Tropic.Step.sign_zero _ q33 (@Tropic.Op.maxX q14 q29 _) q1832 :);
     (Tropic.Step.cmp_link _ _ _ _ q1476 q199 q1833 :) :); have q1836 := (fun (q1828 : ¬Tropic.Promo q14 true q33 q32) => have q1829 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1828 :);
     have q1830 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q1829 2 :); have q1831 := (Tropic.Lin.plus _ _ _ _ _ q1830 (Tropic.Pack.spot (Nat.pow 45 18)) q206 :);
     (Tropic.Lin.finish q14 q52 true q33 true (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot
     (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 18)))) (Tropic.Lin.plus _ _ _ _ _ q209 _ q1831) 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q1834 :) :); have q1837 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1836) :); have q1838 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1837 (Tropic.Step.cmp_link _ _ _ _ q1476 q199) (Tropic.Mag.twoMark q14 q372) :); have q1839 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1838 _ q759) _
     (@Tropic.Mag.plus q14 q52 q372 _ q1537 _ (@Tropic.Mag.weak q14 q52 q372 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q147) q173
     (Tropic.Mag.twoMark q14 q372))) :); have q1840 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1822 (Tropic.Step.cmp_link _ q57 _ _ q1823 q1487) (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q36 _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q1823 q1487 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q33 _
     (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q1476 q199 (Tropic.Mag.twoMark q14 q372)))) _ q1839 :); have q1841 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q744 _ q1827) _ q1840 :);
     have q1842 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q1825 _ q1841
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q1842 q395) :) :); have q1845 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q1844 :);
     have q1849 := (fun (q1475 : ¬Tropic.Cmp q14 q57 q29 q34) => have q1846 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q1475 :); have q1847 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 45 16)) q1845 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))) q1846 :); (Tropic.Lin.finish q14 q52 false q29 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q193 _ q1847) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) q199 :) :); have q1850 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Classical.byContradiction q1849) q199 (Tropic.Mag.twoMark q14 q46) :); have q1851 := (Tropic.Mag.plus _ _ _ _ q288 _ (Tropic.Mag.plus _ _ _ _ q289 _ q1850) :);
     have q1857 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ q1458) _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.prod_nz q14 q21 q40 q45 rfl q174 (Tropic.Step.cmp_link _ q57 _ _ q1823 q1487)))) :);
     have q1858 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (Tropic.Mag.negUnit _ _ _ q175)) _ q1857 :); have q1859 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _
     (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q1825))) _
     (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1822 (Tropic.Step.cmp_link _ q57 _ _ q1823 q1487)
     (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Classical.byContradiction q1849) q199
     (Tropic.Mag.twoMark q14 q372))) :); have q1868 := (fun (q1865 : Tropic.Good q14 true true q34) => have q1866 := (Tropic.Step.sign_zero _ q34 (@Tropic.Op.maxY q14 q29 _) q1865 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1849) q199 q1866 :) :); have q1870 := (fun (q1861 : ¬Tropic.Cmp q14 q57 q34 q32) => have q1862 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1861 :);
     have q1863 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q1862 2 :); have q1864 := (Tropic.Lin.plus _ _ _ _ _ q1863 (Tropic.Pack.spot (Nat.pow 45 16)) q186 :);
     (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot
     (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Lin.plus _ _ _ _ _ q183 _ q1864) 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q1868 :) :); have q1871 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1849) q199 :); have q1872 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q1870) q1871 (Tropic.Mag.twoMark q14 q372) :); have q1877 := (fun (q1856 : Tropic.Promo q14 true q36 q45) => have q1860 := (Tropic.Mag.weak _ _ _ q57 _ _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1856) q1487 (Tropic.Mag.twoMark q14 q372) :); have q1873 := (Tropic.Mag.plus _ _ _ _ q1537 _
     (Tropic.Mag.plus _ _ _ _ q1860 _ q1872) :); have q1874 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q371 _ q1858) _ (Tropic.Mag.plus _ _ _ _ q1859 _ q1873) :); have q1875 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q1825 _ q1874 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q1875 q395) :) :); have q1878 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q1877 :); have q1879 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 31))) q1878 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :); have q1880 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 21))) q1521 _ q1879 :); have q1883 := (fun (q1852 : ¬Tropic.Cmp q14 q57 q36 q28) => have q1853 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q1852 :);
     have q1854 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) q1853 2 :); have q1855 := (Tropic.Lin.plus _ _ _ _ _ q1854 (Tropic.Pack.spot (Nat.pow 45 16)) q342 :);
     have q1881 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q310 _ q1855) _ q1880 :); (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2) (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))))) q1881 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1560 :) :); have q1884 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1883) q1487 :); have q1909 := (fun (q1890 : Tropic.Promo q14 true q36 q45) => have q1894 := (fun (q1892 : Tropic.Good q14 true true q40) =>
     have q1893 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q1892 :); (Tropic.Step.promo_sign _ _ _ _ q1890 q1893 :) :); have q1896 := (fun (q1891 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1891))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1894 :); have q1897 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q1896) :); have q1900 := (fun (q1898 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1890) q1487 (Tropic.Step.prod_right q14 q21 q40 q45 rfl q1898) :);
     have q1901 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q1897 q1900) q242 :); have q1902 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ q1458) _
     (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl
     (@Tropic.Step.cmp_link q14 q57 q36 q45 (Tropic.Step.promo_cmp _ _ _ _ q1890) q1487))) :); have q1903 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (Tropic.Mag.negUnit _ _ _ q175)) _ q1902 :);
     have q1904 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q1901))) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1897 q1900 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Classical.byContradiction q1849) q199 (Tropic.Mag.twoMark q14 q372))) :); have q1905 := (Tropic.Mag.plus _ _ _ _ q1904 _ (@Tropic.Mag.plus q14 q52 q372 _ q1537 _
     (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1890) q1487
     (Tropic.Mag.twoMark q14 q372)) _ q1872)) :); have q1906 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q371 _ q1903) _ q1905 :); have q1907 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q1901 _ q1906 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q1907 q395) :) :);
     have q1910 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q1909 :); have q1911 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q1910 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 35))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :); have q1912 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q1521 _ q1911 :); have q1915 := (fun
     (q1886 : ¬Tropic.Cmp q14 q57 q36 q28) => have q1887 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q1886 :); have q1888 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 23))) q1887 2 :); have q1889 := (Tropic.Lin.plus _ _ _ _ _ q1888 (Tropic.Pack.spot (Nat.pow 45 16)) q342 :); have q1913 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q310 _ q1889) _ q1912 :);
     (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot
     (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2)
     (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 35)))))) q1913 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1560 :) :); have q1916 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl)
     (Classical.byContradiction q1915) q1487 (Tropic.Mag.twoMark q14 q46) :); have q1960 := (fun (q1958 : Tropic.Good q14 true true q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1883) q1487
     (Tropic.Step.sign_zero _ _ q464 q1958) :); have q1968 := (fun (q1465 : ¬Tropic.Good q14 false false q47) => have q1472 := (Tropic.Mag.plus _ _ _ _ q284 _ (@Tropic.Mag.ofUnit q14 q52 q46 _ (@Tropic.Mag.negUnit q14 q52 _
     (@Tropic.Mag.ofMul q14 q52 q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) (Tropic.Op.divRow q14 q27 q42) q1465))) :);
     have q1473 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q46 _ (@Tropic.Mag.ofMul q14 q52 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _
     (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (@Tropic.Op.divRow q14 q29 q42) (@Tropic.Step.cmp_link q14 _ q15 _ (Classical.byContradiction q197) q19))) _ q1472 :); have q1474 := (Tropic.Mag.plus _ _ _ _ q1473 _
     (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 _ q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b q1465 q283) _ (Tropic.Mag.plus _ _ _ _ q176 _ q1459)) :);
     have q1942 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q445 2) _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) (Tropic.Op.divRow q14 q27 q42) q1465))) :); have q1943 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q438 2) _ q1942 :);
     have q1953 := (fun (q1467 : Tropic.Promo q14 true q28 q27) => have q1885 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q1467) q1884 (Tropic.Mag.twoMark q14 q46) :); have q1922 := (fun (q1471 : Tropic.Cmp q14 q57 q34 q37) => have q1917 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1885 _ q1916) _
     (@Tropic.Mag.plus q14 q52 q46 _ q1397 _ (@Tropic.Mag.weak q14 q52 q46 q57 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q1471 q1871 (Tropic.Mag.twoMark q14 q46))) :);
     have q1918 := (Tropic.Mag.plus _ _ _ _ q1474 _ (Tropic.Mag.plus _ _ _ _ q1851 _ q1917) :); have q1919 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q1918 (@Tropic.checked q14 q52 _ 45 rfl rfl) :);
     have q1920 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q1919 :);
     have q1921 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1920 q113 :); (Tropic.Mag.finish _ _ q1921 :) :);
     have q1923 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q1922 :); have q1924 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q1923 2 :); have q1930 := (fun
     (q1470 : ¬Tropic.Promo q14 true q34 q45) => have q1925 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q1470 :); have q1926 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 31))) q1925 2 :); have q1927 := (Tropic.Lin.plus _ _ _ _ _ q1924 _ (Tropic.Lin.plus _ _ _ _ _ q1926 _ q421) :); have q1928 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q253 _ q254) _ q1927 :);
     (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot
     (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 34)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))) 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 31))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) 2)))) q1928 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1868 :) :); have q1933 := (fun
     (q1469 : Tropic.Good q14 true true q40) => have q1931 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q1469 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1930) q1931 :) :); have q1935 := (fun
     (q1468 : ¬Tropic.Promo q14 true q40 q39) => Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _ (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _ (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1468))) 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q1933 :); have q1936 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1935) :); have q1938 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1930) :); have q1940 := (fun
     (q1937 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ q1938 q1871 (Tropic.Step.prod_right q14 q21 q40 q45 rfl q1937) :); have q1941 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42)
     (Tropic.Step.cmp_link _ q57 _ _ q1936 q1940) q242 :); have q1944 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q437 _ q1458) _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (@Tropic.Mag.ofMul q14 q52 q21 _
     (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q34 q45 q1938 q1871))) :);
     have q1945 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 _ q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b q1465 q444) _
     (@Tropic.Mag.ofUnit q14 q52 q437 _ (Tropic.Mag.negUnit _ _ _ q175))) _ q1944 :); have q1946 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q1936 q1940
     (Tropic.Mag.twoMark q14 q437) :); have q1947 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q1941))) _ q1946 :); have q1948 := (Tropic.Mag.plus _ _ _ _ q1947 _ (@Tropic.Mag.plus q14 q52 q437 _
     (@Tropic.Mag.times q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Classical.byContradiction q1849) q199
     (Tropic.Mag.twoMark q14 q437)) 2) _ (@Tropic.Mag.weak q14 q52 q437 q57 q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1456) q226
     (Tropic.Mag.twoMark q14 q437))) :); have q1949 := (Tropic.Mag.plus _ _ _ _ q1948 _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q28 _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1467) q1884 (Tropic.Mag.twoMark q14 q437)) _ (@Tropic.Mag.weak q14 q52 q437 q57 q36 _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Classical.byContradiction q1915) q1487 (Tropic.Mag.twoMark q14 q437))) _ (@Tropic.Mag.plus q14 q52 q437 _
     (@Tropic.Mag.weak q14 q52 q437 q57 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q1938 q1871 (Tropic.Mag.twoMark q14 q437)) _ (@Tropic.Mag.weak q14 q52 q437 q57 q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q1870) q1871 (Tropic.Mag.twoMark q14 q437)))) :); have q1950 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q1943 _ q1945) _ q1949 :); have q1951 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@error G κ C V A qi1 X f m s h)) q1941 _ q1950 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q246 q1951) :) :); have q1954 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q1953 :); have q1962 := (fun (q1466 : ¬Tropic.Cmp q14 q57 q28 q32) => have q1955 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1466 :);
     have q1956 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q1955 (Tropic.Pack.spot (Nat.pow 45 18)) q460 :); have q1957 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 22))) q1954 _ q1956 :); (Tropic.Lin.finish q14 q52 true q28 true (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q236 _ q1957) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1960 :) :); have q1963 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q1962) q1884 (Tropic.Mag.twoMark q14 q46) :); have q1964 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q1461 _ q1963) _ (@Tropic.Mag.plus q14 q52 q46 _ q1916 _ q1397) :); have q1965 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q1460 _ q1964)
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1966 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q105) q1965 :); have q1967 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1966 q113 :);
     (Tropic.Mag.finish _ _ q1967 :) :); have q1970 := (fun (q1464 : ¬Tropic.Good q14 false false q27) => Tropic.Step.prod_nz q14 q27 q44 q47 (Tropic.Op.divRow q14 q27 q42) q1464 q242 (Classical.byContradiction q1968) :);
     have q1971 := (Tropic.Step.of_zero q14 q27 true (Classical.byContradiction q1970) :); have q1972 := (fun (q1463 : Tropic.Promo q14 true q28 q27) => Tropic.Step.promo_sign _ _ _ _ q1463 q1971 :);
     have q1973 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q1972 :); have q1978 := (fun (q1462 : ¬Tropic.Cmp q14 q57 q28 q32) => have q1974 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q1462 :); have q1975 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q1974 (Tropic.Pack.spot (Nat.pow 45 18)) q460 :);
     have q1976 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q1973 _ q1975 :); (Tropic.Lin.finish q14 q52 true q28 true (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q236 _ q1976) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1960 :) :);
     have q1979 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q1978) q1884 (Tropic.Mag.twoMark q14 q46) :);
     have q1980 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1461 _ q1979) _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Classical.byContradiction q1883) q1487 (Tropic.Mag.twoMark q14 q46)) _ q1397) :); have q1981 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q1460 _ q1980) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q1982 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl)
     (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q1981 :); have q1983 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q1982 q113 :); (Tropic.Mag.finish _ _ q1983 :) :); have q1987 := (fun (q999 : Tropic.Good q14 true false q36) => have q1444 := (Tropic.Step.prod_sign q14 q36 q35 q37
     (Tropic.Op.divRow q14 q36 q21) false false q999 (Classical.byContradiction q356) :); have q1985 := (Tropic.Step.sign_zero _ _ q1444 (Classical.byContradiction q1984) :); (Tropic.Step.prod_nz _ q36 _ q37
     (Tropic.Op.divRow q14 q36 q21) q1443 q1219 q1985 :) :); have q1989 := (fun (q998 : Tropic.Promo q14 true q27 q36) => Tropic.Step.promo_sign _ _ _ _ q998 (Tropic.Step.sign_cover _ _ q1987) :);
     have q1990 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q1989 :); have q1991 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 23)) q969 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20))) q1990 :); have q1992 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q27 _ (@Tropic.Lin.rzNeg q14 q52 _ q297)) _ q1991 :); have q1994 := (fun (q997 : ¬Tropic.Good q14 true true q27) =>
     Tropic.Lin.finish q14 q52 true q27 true (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22))
     (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) q1992 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q997 :); have q1995 := (Tropic.Step.prod_sign q14 q27 q44 q47 (Tropic.Op.divRow q14 q27 q42) true false (Classical.byContradiction q1994) (Classical.byContradiction q995) :); have q1997 := (fun
     (q992 : Tropic.Good q14 true false q27) => have q996 := (Tropic.Step.prod_sign q14 q27 q44 q47 (Tropic.Op.divRow q14 q27 q42) false false q992 (Classical.byContradiction q995) :); (Tropic.Step.prod_nz q14 q27 q44 q47
     (Tropic.Op.divRow q14 q27 q42) (Tropic.Step.cmp_link _ _ _ _ q973 q199) q242 (Tropic.Step.sign_zero _ _ q996 q1995) :) :); have q1999 := (fun (q976 : ¬Tropic.Cmp q14 q57 q27 q40) => have q988 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q976 :); have q989 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) q988 2 :); have q990 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 45 39)) q987 _ q989 :); have q991 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q978 _ q980) _ q990 :); (Tropic.Lin.finish q14 q52 true q27 false (Tropic.Pack.spot (Nat.pow 45 22))
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 24)) 2)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 39)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 15)) 2)) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 39)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) 2))) q991 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) q1997 :) :); have q2000 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Classical.byContradiction q1999) (Tropic.Step.cmp_link _ _ _ _ q973 q199) (Tropic.Mag.twoMark q14 q372) :);
     have q2001 := (Tropic.Mag.plus _ _ _ _ q974 _ (Tropic.Mag.plus _ _ _ _ q975 _ q2000) :); have q2002 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q963 _ (Tropic.Mag.plus _ _ _ _ q965 _ q2001) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q2002 q395) :) :);
     have q2005 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q2004 :); have q2006 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 22)) q2005 2 :); have q2011 := (fun
     (q972 : ¬Tropic.Cmp q14 q57 q29 q36) => have q2007 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q972 :); have q2008 := (Tropic.Lin.plus _ _ _ _ _ q2006 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20))) q2007 :); have q2009 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q29 _ (@Tropic.Lin.rzPlus q14 q52 _ q307 _ (@Tropic.Lin.rzNeg q14 q52 _ q297))) _ q2008 :); (Tropic.Lin.finish q14 q52 false q29 false
     (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) q2009 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q199 :) :);
     have q2012 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q2011) q199 :); have q2016 := (Tropic.Mag.ofUnit _ _ q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q36 _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q35 _ (Tropic.spot_intro q14 q52 19 q35 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Tropic.Op.divRow q14 q36 q21) (@Tropic.Step.prod_nz q14 q36 q35 q37
     (Tropic.Op.divRow q14 q36 q21) q2012 q1219))) :); have q2017 := (Tropic.Mag.plus _ _ _ _ q2016 _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q32 q45 q960 q226))) :); have q2018 := (Tropic.Mag.plus _ _ _ _ q2017 _
     (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.times q14 q52 q372 _ q1004 2) _ (@Tropic.Mag.times q14 q52 q372 _ q1005 2)) :); have q2031 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q2004 :); have q2037 := (fun (q2030 : ¬Tropic.Cmp q14 q57 q29 q28) => have q2032 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q2030 :);
     have q2033 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q2031 (Tropic.Pack.spot (Nat.pow 45 23)) q2032 :); have q2034 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q29 _
     (@Tropic.Lin.rzNeg q14 q52 _ q307)) _ q2033 :); (Tropic.Lin.finish q14 q52 false q29 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.spot
     (Nat.pow 45 23)))) q2034 0 q2035 q199 :) :); have q2039 := (fun (q2029 : Tropic.Good q14 true true q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q2037) q199 (Tropic.Step.sign_zero _ _ q464 q2029) :);
     have q2042 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q2037) q199 :); have q2588 := (fun (q968 : ¬Tropic.Good q14 true true q27) => have q2022 := (fun (q2021 : ¬Tropic.Good q14 true false q27) => q968
     (Tropic.Step.sign_cover _ _ q2021) :); have q2024 := (fun (q2020 : Tropic.Promo q14 false q28 q27) => Tropic.Step.promo_sign _ _ _ _ q2020 (Classical.byContradiction q2022) :); have q2025 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q2024 :); have q2041 := (fun (q2019 : ¬Tropic.Cmp q14 q57 q28 q36) => have q2026 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q2019 :);
     have q2027 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 22)) q2025 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))) q2026 :); have q2028 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q28 _
     (@Tropic.Lin.rzNeg q14 q52 _ q297)) _ q2027 :); (Tropic.Lin.finish q14 q52 true q28 true (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20))))) q2028 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2039 :) :); have q2043 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl)
     (Classical.byContradiction q2041) q2042 (Tropic.Mag.twoMark q14 q372) :); have q2044 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q963))) _ (Tropic.Mag.plus _ _ _ _ q2043 _ q975) :);
     have q2049 := (fun (q2015 : ¬Tropic.Cmp q14 q57 q32 q37) => have q2045 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.times q14 q52 q372 _ q1144 2) _ (@Tropic.Mag.strong q14 q52 q372 q57 q37 _
     (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q2015 (@Tropic.Step.prod_nz q14 q36 q35 q37 (Tropic.Op.divRow q14 q36 q21) q2012 q1219))) _ (@Tropic.Mag.plus q14 q52 q372 _ q1145 _
     (@Tropic.Mag.weak q14 q52 q372 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Classical.byContradiction q2037) q199 (Tropic.Mag.twoMark q14 q372))) :);
     have q2046 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1225 _ q2018) _ (Tropic.Mag.plus _ _ _ _ q2044 _ q2045) :); have q2047 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q963 _ q2046 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q2047 q395) :) :);
     have q2578 := (fun (q2014 : ¬Tropic.Good q14 true true q37) => have q2050 := (Tropic.Step.promo_intro _ _ _ _ (Classical.byContradiction q2049) q2014 :); have q2051 := (Tropic.Step.cmp_link _ q57 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q2050) q226 :); have q2052 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 19 q35 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl)
     (Tropic.Op.divRow q14 q36 q21) q2051 :); have q2053 := (Tropic.Mag.ofUnit _ _ q46 _ q2052 :); have q2054 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q176 _ q2053) _ (@Tropic.Mag.plus q14 q52 q46 _ q288 _ q289) :);
     have q2055 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q2050) q226 (Tropic.Mag.twoMark q14 q46) :); have q2081 := (fun
     (q2078 : Tropic.Good q14 false false q36) => have q2079 := (Tropic.Step.prod_left q14 q36 q35 q37 (Tropic.Op.divRow q14 q36 q21) q2078 :); (Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.promo_cmp _ _ _ _ q2050) q226 q2079 :) :);
     have q2114 := (fun (q2109 : Tropic.Cmp q14 q57 q36 q37) => have q2110 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ q176 _ (@Tropic.Mag.plus q14 q52 q46 _ q2053 _ q288)) _ (@Tropic.Mag.plus q14 q52 q46 _ q289 _
     (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q2109 q2081 (Tropic.Mag.twoMark q14 q46)) _ q1397)) :);
     have q2111 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q2110 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q2112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q2111 :); have q2113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q2112 q113 :); (Tropic.Mag.finish _ _ q2113 :) :); have q2115 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q2114 :);
     have q2131 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q2050) q226 (Tropic.Mag.twoMark q14 q372) :);
     have q2154 := (fun (q2152 : Tropic.Good q14 true true q36) => have q2153 := (Tropic.Step.prod_sign q14 q36 q35 q37 (Tropic.Op.divRow q14 q36 q21) true false q2152 (Classical.byContradiction q356) :);
     (Tropic.Step.promo_sign _ _ _ _ q2050 q2153 :) :); have q2404 := (fun (q2073 : Tropic.Promo q14 true q36 q27) => have q2089 := (Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.promo_cmp _ _ _ _ q2073) q2081 :);
     have q2090 := (Tropic.Step.prod_nz _ q27 _ q47 (Tropic.Op.divRow q14 q27 q42) q2089 q242 :); have q2091 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) (Tropic.Op.divRow q14 q27 q42) q2090 :); have q2092 := (Tropic.Mag.ofUnit _ _ q46 _ (Tropic.Mag.negUnit _ _ _ q2091) :); have q2093 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q14 q52 q46 _ (@Tropic.Mag.ofMul q14 q52 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _ (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl)
     (@Tropic.Op.divRow q14 q29 q42) (@Tropic.Step.cmp_link q14 _ q15 _ (Classical.byContradiction q197) q19))) _ (Tropic.Mag.plus _ _ _ _ q284 _ q2092) :); have q2094 := (Tropic.Mag.plus _ _ _ _ q2093 _ (@Tropic.Mag.plus q14 q52 q46 _
     (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 _ q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b q2090 q283) _ q176) _
     (@Tropic.Mag.plus q14 q52 q46 _ q2053 _ q288)) :); have q2322 := (fun (q2082 : ¬Tropic.Good q14 false false q28) => have q2199 := (fun (q2198 : Tropic.Good q14 true true q28) => q2082 (Tropic.Step.sign_zero _ _ q464 q2198) :);
     have q2207 := (fun (q2097 : Tropic.Cmp q14 q57 q29 q34) => have q2139 := (fun (q2137 : Tropic.Good q14 true true q34) => have q2138 := (Tropic.Step.sign_zero _ q34 (@Tropic.Op.maxY q14 q29 _) q2137 :);
     (Tropic.Step.cmp_link _ _ _ _ q2097 q199 q2138 :) :); have q2141 := (fun (q2133 : ¬Tropic.Cmp q14 q57 q34 q32) => have q2134 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q2133 :);
     have q2135 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q2134 2 :); have q2136 := (Tropic.Lin.plus _ _ _ _ _ q2135 (Tropic.Pack.spot (Nat.pow 45 16)) q186 :);
     (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot
     (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Lin.plus _ _ _ _ _ q183 _ q2136) 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q2139 :) :); have q2142 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q2141)
     (Tropic.Step.cmp_link _ _ _ _ q2097 q199) (Tropic.Mag.twoMark q14 q372) :); have q2147 := (fun (q2116 : Tropic.Promo q14 true q36 q45) => have q2120 := (fun (q2118 : Tropic.Good q14 true true q40) =>
     have q2119 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q2118 :); (Tropic.Step.promo_sign _ _ _ _ q2116 q2119 :) :); have q2122 := (fun (q2117 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2117))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2120 :); have q2123 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q2122) :); have q2126 := (fun (q2124 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.promo_cmp _ _ _ _ q2116) q2081 (Tropic.Step.prod_right q14 q21 q40 q45 rfl q2124) :);
     have q2127 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q2123 q2126) q242 :); have q2128 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ q2052) _
     (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl
     (@Tropic.Step.cmp_link q14 q57 q36 q45 (Tropic.Step.promo_cmp _ _ _ _ q2116) q2081))) :); have q2129 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (Tropic.Mag.negUnit _ _ _ q175)) _ q2128 :);
     have q2130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q2127))) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2123 q2126 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q2097 q199 (Tropic.Mag.twoMark q14 q372))) :); have q2132 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q2116) q2081 (Tropic.Mag.twoMark q14 q372) :); have q2143 := (Tropic.Mag.plus _ _ _ _ q2131 _ (Tropic.Mag.plus _ _ _ _ q2132 _ q2142) :); have q2144 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q371 _ q2129) _ (Tropic.Mag.plus _ _ _ _ q2130 _ q2143) :); have q2145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q2127 _ q2144 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q2145 q395) :) :);
     have q2148 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q2147 :); have q2149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q2148 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 35))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :); have q2150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q2115 _ q2149 :); have q2156 := (fun
     (q2105 : ¬Tropic.Cmp q14 q57 q36 q28) => have q2106 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q2105 :); have q2107 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 23))) q2106 2 :); have q2108 := (Tropic.Lin.plus _ _ _ _ _ q2107 (Tropic.Pack.spot (Nat.pow 45 16)) q342 :); have q2151 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q310 _ q2108) _ q2150 :);
     (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot
     (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2)
     (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 35)))))) q2151 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2154 :) :); have q2157 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl)
     (Classical.byContradiction q2156) q2081 (Tropic.Mag.twoMark q14 q46) :); have q2193 := (fun (q2099 : Tropic.Promo q14 true q28 q27) => have q2104 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q2099) q2082 (Tropic.Mag.twoMark q14 q46) :); have q2164 := (fun (q2103 : Tropic.Cmp q14 q57 q34 q37) => have q2158 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q2104 _ q2157) _ (@Tropic.Mag.plus q14 q52 q46 _ q1397 _ (@Tropic.Mag.weak q14 q52 q46 q57 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q2103
     (Tropic.Step.cmp_link _ _ _ _ q2097 q199) (Tropic.Mag.twoMark q14 q46))) :); have q2159 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ q288 _ (@Tropic.Mag.plus q14 q52 q46 _ q289 _ (@Tropic.Mag.weak q14 q52 q46 q57 q29 _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q2097 q199 (Tropic.Mag.twoMark q14 q46)))) _ q2158 :); have q2160 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ q2093 _
     (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 _ q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b q2090 q283) _ (Tropic.Mag.plus _ _ _ _ q176 _ q2053))) _ q2159 :);
     have q2161 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q2160 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q2162 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q2161 :); have q2163 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q2162 q113 :); (Tropic.Mag.finish _ _ q2163 :) :); have q2165 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q2164 :);
     have q2166 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q2165 2 :); have q2172 := (fun (q2102 : ¬Tropic.Promo q14 true q34 q45) => have q2167 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q2102 :); have q2168 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q2167 2 :); have q2169 := (Tropic.Lin.plus _ _ _ _ _ q2166 _
     (Tropic.Lin.plus _ _ _ _ _ q2168 _ q421) :); have q2170 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q253 _ q254) _ q2169 :); (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18))
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) 2) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15))
     (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) 2)))) q2170 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2139 :) :); have q2175 := (fun (q2101 : Tropic.Good q14 true true q40) =>
     have q2173 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q2101 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q2172) q2173 :) :); have q2177 := (fun (q2100 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2100))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2175 :); have q2178 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q2177) :); have q2180 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q2172) :); have q2182 := (fun (q2179 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ q2180
     (Tropic.Step.cmp_link _ _ _ _ q2097 q199) (Tropic.Step.prod_right q14 q21 q40 q45 rfl q2179) :); have q2183 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q2178 q2182) q242 :);
     have q2184 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q437 _ q2052) _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q34 q45 q2180 (Tropic.Step.cmp_link _ _ _ _ q2097 q199)))) :); have q2185 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 _ q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b q2090 q444) _ (@Tropic.Mag.ofUnit q14 q52 q437 _
     (Tropic.Mag.negUnit _ _ _ q175))) _ q2184 :); have q2186 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q437 _ (Tropic.Mag.times _ _ _ _ q438 2) _ (@Tropic.Mag.plus q14 q52 q437 _ (Tropic.Mag.times _ _ _ _ q445 2) _
     (@Tropic.Mag.ofUnit q14 q52 q437 _ (Tropic.Mag.negUnit _ _ _ q2091)))) _ q2185 :); have q2187 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2178 q2182
     (Tropic.Mag.twoMark q14 q437) :); have q2188 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q2183))) _ q2187 :); have q2189 := (Tropic.Mag.plus _ _ _ _ q2188 _ (@Tropic.Mag.plus q14 q52 q437 _
     (@Tropic.Mag.times q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q2097 q199 (Tropic.Mag.twoMark q14 q437)) 2) _
     (@Tropic.Mag.weak q14 q52 q437 q57 q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q2050) q226 (Tropic.Mag.twoMark q14 q437))) :);
     have q2190 := (Tropic.Mag.plus _ _ _ _ q2189 _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q27 _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q2099) q2082 (Tropic.Mag.twoMark q14 q437)) _ (@Tropic.Mag.weak q14 q52 q437 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Classical.byContradiction q2156) q2081 (Tropic.Mag.twoMark q14 q437))) _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q2180 (Tropic.Step.cmp_link _ _ _ _ q2097 q199) (Tropic.Mag.twoMark q14 q437)) _ (@Tropic.Mag.weak q14 q52 q437 q57 q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q2141) (Tropic.Step.cmp_link _ _ _ _ q2097 q199) (Tropic.Mag.twoMark q14 q437)))) :);
     have q2191 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q2183 _
     (Tropic.Mag.plus _ _ _ _ q2186 _ q2190) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q246 q2191) :) :); have q2194 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q2193 :); have q2201 := (fun (q2098 : ¬Tropic.Cmp q14 q57 q28 q32) => have q2195 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q2098 :);
     have q2196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q2195 (Tropic.Pack.spot (Nat.pow 45 18)) q460 :); have q2197 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 22))) q2194 _ q2196 :); (Tropic.Lin.finish q14 q52 true q28 true (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q236 _ q2197) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2199 :) :); have q2202 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q2201) q2082 (Tropic.Mag.twoMark q14 q46) :); have q2203 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q2055 _ q2202) _ (@Tropic.Mag.plus q14 q52 q46 _ q2157 _ q1397) :); have q2204 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q2054 _ q2203)
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q2205 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q105) q2204 :); have q2206 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q2205 q113 :);
     (Tropic.Mag.finish _ _ q2206 :) :); have q2208 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q2207 :); have q2211 := (fun (q2095 : ¬Tropic.Cmp q14 q57 q29 q33) =>
     have q2096 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q2095 :); have q2209 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 16)) q2096 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 18))) q2208 :); (Tropic.Lin.finish q14 q52 false q29 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18)))))
     (Tropic.Lin.plus _ _ _ _ _ q193 _ q2209) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) q199 :) :); have q2212 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl)
     (Classical.byContradiction q2211) q199 (Tropic.Mag.twoMark q14 q46) :); have q2220 := (fun (q2217 : Tropic.Good q14 true true q33) => have q2218 := (Tropic.Step.sign_zero _ q33 (@Tropic.Op.maxX q14 q29 _) q2217 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q2211) q199 q2218 :) :); have q2222 := (fun (q2213 : ¬Tropic.Promo q14 true q33 q32) => have q2214 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q2213 :); have q2215 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q2214 2 :); have q2216 := (Tropic.Lin.plus _ _ _ _ _ q2215 (Tropic.Pack.spot
     (Nat.pow 45 18)) q206 :); (Tropic.Lin.finish q14 q52 true q33 true (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 18))))
     (Tropic.Lin.plus _ _ _ _ _ q209 _ q2216) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2220 :) :); have q2223 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q2222) :); have q2224 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q2211) q199 :); have q2225 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q2223 q2224 (Tropic.Mag.twoMark q14 q46) :);
     have q2226 := (Tropic.Mag.plus _ _ _ _ q2212 _ (Tropic.Mag.plus _ _ _ _ q2225 _ q289) :); have q2244 := (fun (q2086 : Tropic.Cmp q14 q57 q36 q28) => have q2232 := (fun (q2088 : Tropic.Promo q14 true q28 q27) =>
     have q2227 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q46 _ q2055 _ (@Tropic.Mag.weak q14 q52 q46 q57 q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl)
     (@Tropic.Step.promo_cmp q14 q28 q27 _ q2088) q2082 (Tropic.Mag.twoMark q14 q46))) _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q2086 q2081 (Tropic.Mag.twoMark q14 q46)) _ q1397) :); have q2228 := (Tropic.Mag.plus _ _ _ _ q2094 _ (Tropic.Mag.plus _ _ _ _ q2226 _ q2227) :);
     have q2229 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q2228 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q2230 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q2229 :); have q2231 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q2230 q113 :); (Tropic.Mag.finish _ _ q2231 :) :); have q2233 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q2232 :); have q2238 := (fun
     (q2087 : ¬Tropic.Cmp q14 q57 q28 q32) => have q2234 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q2087 :); have q2235 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) q2234 (Tropic.Pack.spot (Nat.pow 45 18)) q460 :); have q2236 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q2233 _ q2235 :); (Tropic.Lin.finish q14 q52 true q28 true
     (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14))
     (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))))
     (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.spot (Nat.pow 45 18)))))
     (Tropic.Lin.plus _ _ _ _ _ q236 _ q2236) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2199 :) :); have q2239 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl)
     (Classical.byContradiction q2238) q2082 (Tropic.Mag.twoMark q14 q46) :); have q2240 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q2055 _ q2239) _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q36 _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q2086 q2081 (Tropic.Mag.twoMark q14 q46)) _ q1397) :); have q2241 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q2054 _ q2240) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q2242 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q2241 :); have q2243 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q2242 q113 :); (Tropic.Mag.finish _ _ q2243 :) :); have q2245 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q2244 :);
     have q2246 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) q2245 2 :); have q2247 := (Tropic.Lin.plus _ _ _ _ _ q2246 (Tropic.Pack.spot (Nat.pow 45 16)) q342 :); have q2253 := (fun
     (q2085 : ¬Tropic.Promo q14 true q36 q45) => have q2248 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q2085 :); have q2249 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 31))) q2248 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :); have q2250 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 21))) q2115 _ q2249 :); have q2251 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q310 _ q2247) _ q2250 :); (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20))
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35))
     (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2) (Tropic.Pack.spot (Nat.pow 45 16))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))))) q2251 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q2154 :) :); have q2256 := (fun (q2084 : Tropic.Good q14 true true q40) => have q2254 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q2084 :); (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q2253) q2254 :) :); have q2258 := (fun (q2083 : ¬Tropic.Promo q14 true q40 q39) => Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _ (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _ (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2083))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2256 :); have q2259 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q2258) :); have q2261 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q2253) :); have q2263 := (fun (q2260 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ q2261 q2081 (Tropic.Step.prod_right q14 q21 q40 q45 rfl q2260) :);
     have q2264 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q2259 q2263) q242 :); have q2265 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2259 q2263 (Tropic.Mag.twoMark q14 q372) :); have q2266 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q2264))) _ q2265 :);
     have q2267 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.scaleLB q14 q52 q372 q11 _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl)) _ q745) _ q2266 :); have q2268 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q14 q52 q372 _ q371 _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (Tropic.Mag.negUnit _ _ _ q175)) _ (@Tropic.Mag.ofUnit q14 q52 q372 _ q2052))) _ q2267 :);
     have q2271 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) q2245 3 :); have q2277 := (fun (q2274 : ¬Tropic.Good q14 true false q40) =>
     have q2275 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 (Tropic.Step.sign_cover _ _ q2274) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q2253) q2275 :) :); have q2279 := (fun
     (q2273 : Tropic.Promo q14 false q36 q40) => Tropic.Step.promo_sign _ _ _ _ q2273 (Classical.byContradiction q2277) :); have q2280 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q2279 :);
     have q2281 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 25)) q2280 2 :); have q2285 := (fun (q2270 : ¬Tropic.Cmp q14 q57 q36 q51) => have q2272 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q2270 :); have q2282 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 40)) q2272 _ q2281 :); have q2283 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q540 _ q542) _
     (Tropic.Lin.plus _ _ _ _ _ q2271 _ q2282) :); (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 45 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 24)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot
     (Nat.pow 45 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 39))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 39)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) 2)))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 45 25)) 2)))) q2283 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2154 :) :); have q2286 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) (Classical.byContradiction q2285) q2081 (Tropic.Mag.twoMark q14 q46) :); have q2292 := (fun (q2269 : Tropic.Cmp q14 q57 q51 q27) => have q2287 := (Tropic.Mag.plus _ _ _ _ q2286 _
     (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q51 _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q2269 (@Tropic.Step.cmp_link q14 q57 q36 q51
     (Classical.byContradiction q2285) q2081) (Tropic.Mag.twoMark q14 q46)) _ q2212) :); have q2288 := (Tropic.Mag.plus _ _ _ _ q2287 _ (@Tropic.Mag.plus q14 q52 q46 _ (Tropic.Mag.plus _ _ _ _ q2225 _ q289) _
     (@Tropic.Mag.plus q14 q52 q46 _ q2055 _ q1397)) :); have q2289 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q2094 _ q2288) (@Tropic.checked q14 q52 _ 45 rfl rfl) :);
     have q2290 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q2289 :);
     have q2291 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q2290 q113 :); (Tropic.Mag.finish _ _ q2291 :) :);
     have q2293 := (Tropic.Mag.strong _ _ q372 _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q2292 q2089 :); have q2294 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (Classical.byContradiction q2211) q199 (Tropic.Mag.twoMark q14 q372) :); have q2295 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q2293 _ q2294) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q33 _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q2223 q2224
     (Tropic.Mag.twoMark q14 q372)) _ q759) :); have q2303 := (fun (q2297 : Tropic.Promo q14 true q51 q27) => have q2298 := (Tropic.Mag.plus _ _ _ _ q2286 _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q51 _
     (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (@Tropic.Step.promo_cmp q14 q51 q27 _ q2297) (@Tropic.Step.cmp_link q14 q57 q36 q51 (Classical.byContradiction q2285) q2081)
     (Tropic.Mag.twoMark q14 q46)) _ q2212) :); have q2299 := (Tropic.Mag.plus _ _ _ _ q2298 _ (@Tropic.Mag.plus q14 q52 q46 _ (Tropic.Mag.plus _ _ _ _ q2225 _ q289) _ (@Tropic.Mag.plus q14 q52 q46 _ q2055 _ q1397)) :);
     have q2300 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q2094 _ q2299) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q2301 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q2300 :); have q2302 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q2301 q113 :); (Tropic.Mag.finish _ _ q2302 :) :); have q2304 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q2303 :); have q2305 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q2304 2 :); have q2312 := (fun (q2310 : Tropic.Good q14 true false q51) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q2285) q2081 (Tropic.Step.sign_zero _ _ q2310 q606) :); have q2314 := (fun (q2296 : ¬Tropic.Promo q14 true q51 q40) => have q2306 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q2296 :); have q2307 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) q2306 2 :); have q2308 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 45 23)) q584 _ q2307 :); have q2309 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q572 _ q574) _ (Tropic.Lin.plus _ _ _ _ _ q2305 _ q2308) :); (Tropic.Lin.finish q14 q52 true q51 false (Tropic.Pack.spot
     (Nat.pow 45 40)) (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 24)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 39)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) 2)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 15)) 2)) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) 2)))) q2309 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q2312 :) :); have q2315 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q2314) :); have q2316 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q2285) q2081 :);
     have q2317 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 40 q51 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q2315 q2316 (Tropic.Mag.twoMark q14 q372) :); have q2318 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q2131 _ q2317) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q147) q173 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q2073) q2081 (Tropic.Mag.twoMark q14 q372))) :); have q2319 := (Tropic.Mag.plus _ _ _ _ q2268 _ (Tropic.Mag.plus _ _ _ _ q2295 _ q2318) :); have q2320 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q2264 _ q2319 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q2320 q395) :) :); have q2324 := (fun (q2077 : Tropic.Cmp q14 q57 q36 q28) => Tropic.Step.cmp_link _ _ _ _ q2077 q2081 (Classical.byContradiction q2322) :);
     have q2325 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q2324 :); have q2326 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) q2325 2 :);
     have q2327 := (Tropic.Lin.plus _ _ _ _ _ q2326 (Tropic.Pack.spot (Nat.pow 45 16)) q342 :); have q2333 := (fun (q2076 : ¬Tropic.Promo q14 true q36 q45) => have q2328 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q2076 :); have q2329 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q2328 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))
     (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :); have q2330 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q2115 _ q2329 :); have q2331 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q310 _ q2327) _ q2330 :); (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot
     (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2) (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))))) q2331 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2154 :) :); have q2336 := (fun (q2075 : Tropic.Good q14 true true q40) =>
     have q2334 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q2075 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q2333) q2334 :) :); have q2338 := (fun (q2074 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2074))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2336 :); have q2339 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q2338) :); have q2341 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q2333) :); have q2343 := (fun (q2340 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ q2341 q2081
     (Tropic.Step.prod_right q14 q21 q40 q45 rfl q2340) :); have q2344 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q2339 q2343) q242 :); have q2345 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q14 q52 q641 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl
     (@Tropic.Step.cmp_link q14 q57 q36 q45 q2341 q2081))) _ (@Tropic.Mag.ofUnit q14 q52 q641 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q2344))) :); have q2346 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q642 _ q643) _
     (Tropic.Mag.plus _ _ _ _ q649 _ q2345) :); have q2351 := (fun (q2349 : Tropic.Cmp q14 q57 q29 q28) => Tropic.Step.cmp_link _ _ _ _ q2349 q199 (Classical.byContradiction q2322) :); have q2352 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q2351 :); have q2356 := (fun (q2347 : ¬Tropic.Cmp q14 q57 q29 q27) => have q2348 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q2347 :);
     have q2353 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q2348 (Tropic.Pack.spot (Nat.pow 45 23)) q2352 :); have q2354 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q29 _
     (@Tropic.Lin.rzNeg q14 q52 _ q307)) _ q2353 :); (Tropic.Lin.finish q14 q52 false q29 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.spot
     (Nat.pow 45 23)))) q2354 0 q2035 q199 :) :); have q2357 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Classical.byContradiction q2356) q199
     (Tropic.Mag.twoMark q14 q641) :); have q2360 := (fun (q2358 : ¬Tropic.Promo q14 true q27 q36) => Tropic.Lin.finish q14 q52 true q27 true (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) (@Tropic.Lin.plus q14 q52 _ q27 _ (@Tropic.Lin.ofZero q14 q52 _ q27 _ (@Tropic.Lin.rzNeg q14 q52 _ q297)) _ (@Tropic.Lin.plus q14 q52 _ q27 _ q969 _
     (@Tropic.Lin.ofNotPromo q14 q52 q27 _ q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q2358))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q2073) :); have q2361 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q2360) :); have q2362 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q2361 q2089 (Tropic.Mag.twoMark q14 q641) :);
     have q2363 := (Tropic.Mag.plus _ _ _ _ q2362 _ (@Tropic.Mag.plus q14 q52 q641 _ (@Tropic.Mag.weak q14 q52 q641 q57 q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2339 q2343
     (Tropic.Mag.twoMark q14 q641)) _ (@Tropic.Mag.weak q14 q52 q641 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q2341 q2081 (Tropic.Mag.twoMark q14 q641))) :);
     have q2364 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q652 _ q2357) _ q2363 :); have q2365 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q2344 _ (Tropic.Mag.plus _ _ _ _ q2346 _ q2364) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q2366 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q2365 q676) q686 :); have q2371 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q36 q45 q2341 q2081))) _ (@Tropic.Mag.plus q14 q52 q372 _ q1004 _ q1005) :);
     have q2372 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q2344))) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _
     (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Classical.byContradiction q2356) q199 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q27 _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q2361 q2089 (Tropic.Mag.twoMark q14 q372))) :); have q2377 := (fun (q2370 : Tropic.Cmp q14 q57 q21 q11) =>
     have q2373 := (Tropic.Mag.plus _ _ _ _ q2372 _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2339 q2343
     (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q2370 q174
     (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q2341 q2081 (Tropic.Mag.twoMark q14 q372)))) :);
     have q2374 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q371 _ q2371) _ q2373 :); have q2375 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q2344 _ q2374 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q2375 q395) :) :);
     have q2378 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q2377 :); have q2382 := (fun (q2369 : ¬Tropic.Promo q14 false q21 q22) => have q2379 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) q2369 :); have q2380 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) q2378 (Tropic.Pack.spot (Nat.pow 45 0)) q2379 :);
     (Tropic.Lin.finish q14 q52 true q21 true (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0))
     (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.spot (Nat.pow 45 0))))
     (Tropic.Lin.plus _ _ _ _ _ q691 _ q2380) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q147) :) :); have q2383 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q2382) :);
     have q2386 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q2382) :); have q2388 := (fun (q2385 : Tropic.Promo q14 true q15 q22) => Tropic.Step.promo_sign _ _ _ _ q2385 (Tropic.Step.sign_cover _ _ q2386) :);
     have q2389 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) q2388 :); have q2390 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) q2389 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 4))) q121 :); have q2394 := (fun (q2384 : ¬Tropic.Promo q14 true q15 q21) => have q2391 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q2384 :);
     have q2392 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q15 _ q140) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) q2391 :); (Tropic.Lin.finish q14 q52 true q15 true (Tropic.Pack.spot (Nat.pow 45 1))
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))) (Tropic.Lin.plus _ _ _ _ _ q2392 _ q2390) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) (Tropic.Step.pos_one q14) :) :); have q2395 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q2394) :); have q2396 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q2395 q19 (Tropic.Mag.twoMark q14 (Scale.v G)) :);
     have q2397 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) q2383 q174 (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q2399 := (fun (q2368 : ¬Tropic.Cmp q14
     (Scale.v G) q15 q22) => have q2398 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q2368 (Tropic.Step.cmp_link _ q57 _ _ q2383 q174) _
     (Tropic.Mag.plus _ _ _ _ q2396 _ q2397) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q2398 :) :); have q2401 := (fun (q2367 : Tropic.Cmp q14 (Scale.v G) q11 q15) => @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q15 q22)
     (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q11) q2367) (Classical.byContradiction q2399) :); have q2402 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q2401 q19 _ q724 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q2366 q2402) :) :); have q2405 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q2404 :); have q2406 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q2405 3 :); have q2412 := (fun (q2072 : ¬Tropic.Promo q14 true q36 q40) =>
     have q2407 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q2072 :); have q2408 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) q2407 2 :);
     have q2409 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 40))) q730 _ q2408 :); have q2410 := (Tropic.Lin.plus _ _ _ _ _ q302 _ (Tropic.Lin.plus _ _ _ _ _ q2406 _ q2409) :);
     (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 24)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 39)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) 2)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 15)) 2)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) 3) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 40))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) 2)))) q2410 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q2154 :) :); have q2413 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q2412) :); have q2415 := (fun (q2071 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2071))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2413 :); have q2416 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q2415) :); have q2417 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q2412) :); have q2418 := (Tropic.Step.cmp_link _ q57 _ _ q2416 (Tropic.Step.cmp_link _ q57 _ _ q2417 q2081) :);
     have q2419 := (Tropic.Step.prod_nz _ q39 _ q43 (Tropic.Op.divRow q14 q39 q42) q2418 q242 :); have q2420 := (Tropic.Mag.plus _ _ _ _ q745 _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _
     (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q2419))) :);
     have q2421 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.ofUnit q14 q52 q372 _ q2052) _ (@Tropic.Mag.scaleLB q14 q52 q372 q11 _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl))) _ q2420 :); have q2438 := (fun
     (q2070 : Tropic.Cmp q14 q57 q29 q33) => have q2428 := (fun (q2426 : Tropic.Good q14 true true q33) => have q2427 := (Tropic.Step.sign_zero _ q33 (@Tropic.Op.maxX q14 q29 _) q2426 :);
     (Tropic.Step.cmp_link _ _ _ _ q2070 q199 q2427 :) :); have q2430 := (fun (q2422 : ¬Tropic.Promo q14 true q33 q32) => have q2423 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q2422 :);
     have q2424 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q2423 2 :); have q2425 := (Tropic.Lin.plus _ _ _ _ _ q2424 (Tropic.Pack.spot (Nat.pow 45 18)) q206 :);
     (Tropic.Lin.finish q14 q52 true q33 true (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot
     (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 18)))) (Tropic.Lin.plus _ _ _ _ _ q209 _ q2425) 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q2428 :) :); have q2431 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q2430) :); have q2432 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q2431 (Tropic.Step.cmp_link _ _ _ _ q2070 q199) (Tropic.Mag.twoMark q14 q372) :); have q2433 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q2432 _ q759) _
     (@Tropic.Mag.plus q14 q52 q372 _ q2131 _ (@Tropic.Mag.weak q14 q52 q372 q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q147) q173
     (Tropic.Mag.twoMark q14 q372))) :); have q2434 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _
     (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2416 (Tropic.Step.cmp_link _ q57 _ _ q2417 q2081) (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q36 _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q2417 q2081 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q33 _
     (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q2070 q199 (Tropic.Mag.twoMark q14 q372)))) _ q2433 :); have q2435 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q744 _ q2421) _ q2434 :);
     have q2436 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q2419 _ q2435
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q2436 q395) :) :); have q2439 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q52 16 q33 45 rfl rfl) q2438 :);
     have q2443 := (fun (q2069 : ¬Tropic.Cmp q14 q57 q29 q34) => have q2440 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q2069 :); have q2441 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 45 16)) q2439 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))) q2440 :); (Tropic.Lin.finish q14 q52 false q29 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q193 _ q2441) 1 (@Tropic.checked q14 q52 _ 45 rfl rfl) q199 :) :); have q2444 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Classical.byContradiction q2443) q199 (Tropic.Mag.twoMark q14 q46) :); have q2445 := (Tropic.Mag.plus _ _ _ _ q288 _ (Tropic.Mag.plus _ _ _ _ q289 _ q2444) :);
     have q2451 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ q2052) _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.prod_nz q14 q21 q40 q45 rfl q174 (Tropic.Step.cmp_link _ q57 _ _ q2417 q2081)))) :);
     have q2452 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (Tropic.Mag.negUnit _ _ _ q175)) _ q2451 :); have q2453 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _
     (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q2419))) _
     (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2416 (Tropic.Step.cmp_link _ q57 _ _ q2417 q2081)
     (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Classical.byContradiction q2443) q199
     (Tropic.Mag.twoMark q14 q372))) :); have q2462 := (fun (q2459 : Tropic.Good q14 true true q34) => have q2460 := (Tropic.Step.sign_zero _ q34 (@Tropic.Op.maxY q14 q29 _) q2459 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q2443) q199 q2460 :) :); have q2464 := (fun (q2455 : ¬Tropic.Cmp q14 q57 q34 q32) => have q2456 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q2455 :);
     have q2457 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q2456 2 :); have q2458 := (Tropic.Lin.plus _ _ _ _ _ q2457 (Tropic.Pack.spot (Nat.pow 45 16)) q186 :);
     (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot
     (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) 2) (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Lin.plus _ _ _ _ _ q183 _ q2458) 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q2462 :) :); have q2465 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q2443) q199 :); have q2466 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q2464) q2465 (Tropic.Mag.twoMark q14 q372) :); have q2471 := (fun (q2450 : Tropic.Promo q14 true q36 q45) => have q2454 := (Tropic.Mag.weak _ _ _ q57 _ _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q2450) q2081 (Tropic.Mag.twoMark q14 q372) :); have q2467 := (Tropic.Mag.plus _ _ _ _ q2131 _
     (Tropic.Mag.plus _ _ _ _ q2454 _ q2466) :); have q2468 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q371 _ q2452) _ (Tropic.Mag.plus _ _ _ _ q2453 _ q2467) :); have q2469 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q2419 _ q2468 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q2469 q395) :) :); have q2472 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q2471 :); have q2473 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 31))) q2472 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :); have q2474 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 21))) q2115 _ q2473 :); have q2477 := (fun (q2446 : ¬Tropic.Cmp q14 q57 q36 q28) => have q2447 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q2446 :);
     have q2448 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) q2447 2 :); have q2449 := (Tropic.Lin.plus _ _ _ _ _ q2448 (Tropic.Pack.spot (Nat.pow 45 16)) q342 :);
     have q2475 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q310 _ q2449) _ q2474 :); (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2) (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))))) q2475 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2154 :) :); have q2478 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q2477) q2081 :); have q2503 := (fun (q2484 : Tropic.Promo q14 true q36 q45) => have q2488 := (fun (q2486 : Tropic.Good q14 true true q40) =>
     have q2487 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q2486 :); (Tropic.Step.promo_sign _ _ _ _ q2484 q2487 :) :); have q2490 := (fun (q2485 : ¬Tropic.Promo q14 true q40 q39) =>
     Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _
     (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _
     (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2485))) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2488 :); have q2491 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q2490) :); have q2494 := (fun (q2492 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.promo_cmp _ _ _ _ q2484) q2081 (Tropic.Step.prod_right q14 q21 q40 q45 rfl q2492) :);
     have q2495 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42) (Tropic.Step.cmp_link _ q57 _ _ q2491 q2494) q242 :); have q2496 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ q2052) _
     (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.ofMul q14 q52 q21 _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl
     (@Tropic.Step.cmp_link q14 q57 q36 q45 (Tropic.Step.promo_cmp _ _ _ _ q2484) q2081))) :); have q2497 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (Tropic.Mag.negUnit _ _ _ q175)) _ q2496 :);
     have q2498 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q372 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q2495))) _ (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2491 q2494 (Tropic.Mag.twoMark q14 q372)) _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Classical.byContradiction q2443) q199 (Tropic.Mag.twoMark q14 q372))) :); have q2499 := (Tropic.Mag.plus _ _ _ _ q2498 _ (@Tropic.Mag.plus q14 q52 q372 _ q2131 _
     (@Tropic.Mag.plus q14 q52 q372 _ (@Tropic.Mag.weak q14 q52 q372 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q2484) q2081
     (Tropic.Mag.twoMark q14 q372)) _ q2466)) :); have q2500 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q371 _ q2497) _ q2499 :); have q2501 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q2495 _ q2500 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q2501 q395) :) :);
     have q2504 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q2503 :); have q2505 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q2504 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 35))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q399 q400) :); have q2506 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q2115 _ q2505 :); have q2509 := (fun
     (q2480 : ¬Tropic.Cmp q14 q57 q36 q28) => have q2481 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q2480 :); have q2482 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 23))) q2481 2 :); have q2483 := (Tropic.Lin.plus _ _ _ _ _ q2482 (Tropic.Pack.spot (Nat.pow 45 16)) q342 :); have q2507 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q310 _ q2483) _ q2506 :);
     (Tropic.Lin.finish q14 q52 true q36 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot
     (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) 2)
     (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 35)))))) q2507 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2154 :) :); have q2510 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl)
     (Classical.byContradiction q2509) q2081 (Tropic.Mag.twoMark q14 q46) :); have q2554 := (fun (q2552 : Tropic.Good q14 true true q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q2477) q2081
     (Tropic.Step.sign_zero _ _ q464 q2552) :); have q2562 := (fun (q2059 : ¬Tropic.Good q14 false false q47) => have q2066 := (Tropic.Mag.plus _ _ _ _ q284 _ (@Tropic.Mag.ofUnit q14 q52 q46 _ (@Tropic.Mag.negUnit q14 q52 _
     (@Tropic.Mag.ofMul q14 q52 q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) (Tropic.Op.divRow q14 q27 q42) q2059))) :);
     have q2067 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q46 _ (@Tropic.Mag.ofMul q14 q52 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q44 _ (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) _ _
     (@Tropic.spot_intro q14 q52 30 _ 45 rfl rfl) (@Tropic.Op.divRow q14 q29 q42) (@Tropic.Step.cmp_link q14 _ q15 _ (Classical.byContradiction q197) q19))) _ q2066 :); have q2068 := (Tropic.Mag.plus _ _ _ _ q2067 _
     (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 _ q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b q2059 q283) _ (Tropic.Mag.plus _ _ _ _ q176 _ q2053)) :);
     have q2536 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q445 2) _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) (Tropic.Op.divRow q14 q27 q42) q2059))) :); have q2537 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q438 2) _ q2536 :);
     have q2547 := (fun (q2061 : Tropic.Promo q14 true q28 q27) => have q2479 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q2061) q2478 (Tropic.Mag.twoMark q14 q46) :); have q2516 := (fun (q2065 : Tropic.Cmp q14 q57 q34 q37) => have q2511 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q2479 _ q2510) _
     (@Tropic.Mag.plus q14 q52 q46 _ q1397 _ (@Tropic.Mag.weak q14 q52 q46 q57 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q2065 q2465 (Tropic.Mag.twoMark q14 q46))) :);
     have q2512 := (Tropic.Mag.plus _ _ _ _ q2068 _ (Tropic.Mag.plus _ _ _ _ q2445 _ q2511) :); have q2513 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ q2512 (@Tropic.checked q14 q52 _ 45 rfl rfl) :);
     have q2514 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q2513 :);
     have q2515 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q2514 q113 :); (Tropic.Mag.finish _ _ q2515 :) :);
     have q2517 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) q2516 :); have q2518 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q2517 2 :); have q2524 := (fun
     (q2064 : ¬Tropic.Promo q14 true q34 q45) => have q2519 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q2064 :); have q2520 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 31))) q2519 2 :); have q2521 := (Tropic.Lin.plus _ _ _ _ _ q2518 _ (Tropic.Lin.plus _ _ _ _ _ q2520 _ q421) :); have q2522 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q253 _ q254) _ q2521 :);
     (Tropic.Lin.finish q14 q52 true q34 true (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot
     (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 34)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))) 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 31))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) 2)))) q2522 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2462 :) :); have q2527 := (fun
     (q2063 : Tropic.Good q14 true true q40) => have q2525 := (Tropic.Step.prod_sign q14 q21 q40 q45 rfl false true q357 q2063 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q2524) q2525 :) :); have q2529 := (fun
     (q2062 : ¬Tropic.Promo q14 true q40 q39) => Tropic.Lin.finish q14 q52 true q40 true (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 24))))) (@Tropic.Lin.plus q14 q52 _ q40 _ (@Tropic.Lin.ofZero q14 q52 _ q40 _ (@Tropic.Lin.radd q14 q52 q30 _ (Tropic.spot_intro q14 q52 15 q30 45 rfl rfl) q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q40 _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) rfl)) _ (@Tropic.Lin.plus q14 q52 _ q40 _ q150 _ (@Tropic.Lin.ofNotPromo q14 q52 q40 _ q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2062))) 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q2527 :); have q2530 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q2529) :); have q2532 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q2524) :); have q2534 := (fun
     (q2531 : Tropic.Good q14 false false q40) => Tropic.Step.cmp_link _ q57 _ _ q2532 q2465 (Tropic.Step.prod_right q14 q21 q40 q45 rfl q2531) :); have q2535 := (Tropic.Step.prod_nz q14 q39 q44 q43 (Tropic.Op.divRow q14 q39 q42)
     (Tropic.Step.cmp_link _ q57 _ _ q2530 q2534) q242 :); have q2538 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q437 _ q2052) _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (@Tropic.Mag.ofMul q14 q52 q21 _
     (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q40 _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q34 q45 q2532 q2465))) :);
     have q2539 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 _ q47 _ (Tropic.spot_intro q14 q52 36 q47 45 rfl rfl) q15 _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) b q2059 q444) _
     (@Tropic.Mag.ofUnit q14 q52 q437 _ (Tropic.Mag.negUnit _ _ _ q175))) _ q2538 :); have q2540 := (Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q2530 q2534
     (Tropic.Mag.twoMark q14 q437) :); have q2541 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q52 q437 _ (@Tropic.Mag.negUnit q14 q52 _ (@Tropic.Mag.ofMul q14 q52 q39 _ (Tropic.spot_intro q14 q52 24 q39 45 rfl rfl) q44 _
     (Tropic.spot_intro q14 q52 29 q44 45 rfl rfl) q43 _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) (Tropic.Op.divRow q14 q39 q42) q2535))) _ q2540 :); have q2542 := (Tropic.Mag.plus _ _ _ _ q2541 _ (@Tropic.Mag.plus q14 q52 q437 _
     (@Tropic.Mag.times q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) (Classical.byContradiction q2443) q199
     (Tropic.Mag.twoMark q14 q437)) 2) _ (@Tropic.Mag.weak q14 q52 q437 q57 q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q37 _ (Tropic.spot_intro q14 q52 21 q37 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q2050) q226
     (Tropic.Mag.twoMark q14 q437))) :); have q2543 := (Tropic.Mag.plus _ _ _ _ q2542 _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.plus q14 q52 q437 _ (@Tropic.Mag.weak q14 q52 q437 q57 q28 _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) q27 _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q2061) q2478 (Tropic.Mag.twoMark q14 q437)) _ (@Tropic.Mag.weak q14 q52 q437 q57 q36 _
     (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Classical.byContradiction q2509) q2081 (Tropic.Mag.twoMark q14 q437))) _ (@Tropic.Mag.plus q14 q52 q437 _
     (@Tropic.Mag.weak q14 q52 q437 q57 q34 _ (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q45 _ (Tropic.spot_intro q14 q52 31 q45 45 rfl rfl) q2532 q2465 (Tropic.Mag.twoMark q14 q437)) _ (@Tropic.Mag.weak q14 q52 q437 q57 q34 _
     (Tropic.spot_intro q14 q52 18 q34 45 rfl rfl) q32 _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q2464) q2465 (Tropic.Mag.twoMark q14 q437)))) :); have q2544 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q2537 _ q2539) _ q2543 :); have q2545 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@error G κ C V A qi1 X f m s h)) q2535 _ q2544 (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q246 q2545) :) :); have q2548 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q2547 :); have q2556 := (fun (q2060 : ¬Tropic.Cmp q14 q57 q28 q32) => have q2549 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q2060 :);
     have q2550 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q2549 (Tropic.Pack.spot (Nat.pow 45 18)) q460 :); have q2551 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 22))) q2548 _ q2550 :); (Tropic.Lin.finish q14 q52 true q28 true (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q236 _ q2551) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2554 :) :); have q2557 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q2556) q2478 (Tropic.Mag.twoMark q14 q46) :); have q2558 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q2055 _ q2557) _ (@Tropic.Mag.plus q14 q52 q46 _ q2510 _ q1397) :); have q2559 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q2054 _ q2558)
     (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q2560 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@And.right _ _ (@QS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q105) q2559 :); have q2561 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q2560 q113 :);
     (Tropic.Mag.finish _ _ q2561 :) :); have q2564 := (fun (q2058 : ¬Tropic.Good q14 false false q27) => Tropic.Step.prod_nz q14 q27 q44 q47 (Tropic.Op.divRow q14 q27 q42) q2058 q242 (Classical.byContradiction q2562) :);
     have q2565 := (Tropic.Step.of_zero q14 q27 true (Classical.byContradiction q2564) :); have q2566 := (fun (q2057 : Tropic.Promo q14 true q28 q27) => Tropic.Step.promo_sign _ _ _ _ q2057 q2565 :);
     have q2567 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q2566 :); have q2572 := (fun (q2056 : ¬Tropic.Cmp q14 q57 q28 q32) => have q2568 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) q2056 :); have q2569 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q2568 (Tropic.Pack.spot (Nat.pow 45 18)) q460 :);
     have q2570 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q2567 _ q2569 :); (Tropic.Lin.finish q14 q52 true q28 true (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))))) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Lin.plus _ _ _ _ _ q236 _ q2570) 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2554 :) :);
     have q2573 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 17 q32 45 rfl rfl) (Classical.byContradiction q2572) q2478 (Tropic.Mag.twoMark q14 q46) :);
     have q2574 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q2055 _ q2573) _ (@Tropic.Mag.plus q14 q52 q46 _ (@Tropic.Mag.weak q14 q52 q46 q57 q36 _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q28 _
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Classical.byContradiction q2477) q2081 (Tropic.Mag.twoMark q14 q46)) _ q1397) :); have q2575 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q2054 _ q2574) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); have q2576 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl)
     (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q105) q2575 :); have q2577 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q14 q52 11 q17 45 rfl rfl) q105 q19 _ q2576 q113 :); (Tropic.Mag.finish _ _ q2577 :) :); have q2581 := (fun (q971 : Tropic.Good q14 true false q36) => have q2013 := (Tropic.Step.prod_sign q14 q36 q35 q37
     (Tropic.Op.divRow q14 q36 q21) false false q971 (Classical.byContradiction q356) :); have q2579 := (Tropic.Step.sign_zero _ _ q2013 (Classical.byContradiction q2578) :); (Tropic.Step.prod_nz _ q36 _ q37
     (Tropic.Op.divRow q14 q36 q21) q2012 q1219 q2579 :) :); have q2583 := (fun (q970 : Tropic.Promo q14 true q27 q36) => Tropic.Step.promo_sign _ _ _ _ q970 (Tropic.Step.sign_cover _ _ q2581) :);
     have q2584 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 20 q36 45 rfl rfl) q2583 :); have q2585 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 23)) q969 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20))) q2584 :); have q2586 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q52 _ q27 _ (@Tropic.Lin.rzNeg q14 q52 _ q297)) _ q2585 :); (Tropic.Lin.finish q14 q52 true q27 true (Tropic.Pack.spot (Nat.pow 45 22))
     (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) q2586 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q968 :) :); have q2590 := (fun
     (q967 : Tropic.Promo q14 true q28 q27) => Tropic.Step.promo_sign _ _ _ _ q967 (Classical.byContradiction q2588) :); have q2591 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 22 q27 45 rfl rfl) q2590 :);
     have q2592 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q2591 2 :); have q2601 := (fun (q966 : ¬Tropic.Cmp q14 q57 q28 q40) => have q2594 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) q966 :); have q2595 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) q2594 2 :); have q2596 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 40))) q2593 _ q2595 :); have q2599 := (Tropic.Lin.plus _ _ _ _ _ q2598 _ (Tropic.Lin.plus _ _ _ _ _ q2592 _ q2596) :); (Tropic.Lin.finish q14 q52 true q28 true (Tropic.Pack.spot (Nat.pow 45 23))
     (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 22)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 24)) 2)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 39)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15))
     (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) 2)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 15)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 22))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 40))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) 2)))) q2599 0 (@Tropic.checked q14 q52 _ 45 rfl rfl) q2039 :) :);
     have q2602 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 25 q40 45 rfl rfl) (Classical.byContradiction q2601) q2042 (Tropic.Mag.twoMark q14 q372) :);
     have q2603 := (Tropic.Mag.plus _ _ _ _ q2602 _ (@Tropic.Mag.plus q14 q52 q372 _ q975 _ (@Tropic.Mag.weak q14 q52 q372 q57 q29 _ (Tropic.spot_intro q14 q52 14 q29 45 rfl rfl) q28 _ (Tropic.spot_intro q14 q52 23 q28 45 rfl rfl)
     (Classical.byContradiction q2037) q199 (Tropic.Mag.twoMark q14 q372))) :); have q2604 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 28 q43 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@error G κ C V A qi1 X f m s h)) q963 _ (Tropic.Mag.plus _ _ _ _ q965 _ q2603) (@Tropic.checked q14 q52 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q2604 q395) :) :);
     have q2607 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q52 12 q21 45 rfl rfl) q2606 :); have q2614 := (fun (q138 : ¬Tropic.Promo q14 true q25 q22) => have q2608 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) q138 :); have q2609 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) q2607 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) q2608 :);
     (Tropic.Lin.finish q14 q52 true q25 false (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))))) (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 45 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))))) (Tropic.Lin.plus _ _ _ _ _ q146 _ q2609) 0
     (@Tropic.checked q14 q52 _ 45 rfl rfl) q2612 :) :); have q2615 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q2614) :); have q2618 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q2616 _ q2617) _
     (@Tropic.Mag.plus q14 q52 _ _ (@Tropic.Mag.weak q14 q52 _ q57 q23 _ (Tropic.spot_intro q14 q52 2 q23 45 rfl rfl) q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) (Tropic.Step.cost_ub _ _ q115) q109 (Tropic.Mag.twoMark q14
     (Scale.v G))) _ (@Tropic.Mag.plus q14 q52 _ _ (@Tropic.Mag.weak q14 q52 _ q57 q11 _ (Tropic.spot_intro q14 q52 3 q11 45 rfl rfl) q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) (Classical.byContradiction q172)
     (Tropic.Step.cmp_link _ q57 _ _ q125 q19) (Tropic.Mag.twoMark q14 (Scale.v G))) _ (@Tropic.Mag.weak q14 q52 _ q57 q25 _ (Tropic.spot_intro q14 q52 4 q25 45 rfl rfl) q22 _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) q2615 q173
     (Tropic.Mag.twoMark q14 (Scale.v G))))) :); have q2620 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q52 0 q22 45 rfl rfl) _ _ (Tropic.spot_intro q14 q52 1 q15 45 rfl rfl) q137
     (Tropic.Step.cmp_link _ q57 _ _ q2615 q173) _ q2618 q2619 :); (Tropic.Mag.finish _ _ q2620 :)
   exact Classical.byContradiction q2621)

theorem change_pair (a b) :
    Small beach V.dim (d2 (X a) (X b) - d2 (reset X a) (reset X b)) := by
  unfold reset
  split_ifs <;> subst_vars
  · rw [d2_self,d2_self]; (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                           have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
                           have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (x15 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0))
                             (fun h => Tropic.Step.zero q3))) 0 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) 5 rfl rfl
                           have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (x15 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0))
                             (fun h => Tropic.Step.zero q3))) 1 (Tropic.Step.zero q3) 5 rfl rfl
                           have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                           have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) _ q7
                           let q11 := Tropic.Step.one q3
                           let q14 := Q 509999930
                           have q16 := fun (q13 : Tropic.Good q3 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q3 true true q14) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q14) (@And.left _ _ (@Q_large _))
                             (Tropic.Step.of_zero q3 q14 true q13)
                           have q17 := Tropic.Step.cmp_link q3 (Scale.v beach) q14 q11 (@And.right _ _ (@QS_cmp _)) q16
                           have q21 := fun (q1 : ¬Small beach (dim V) (0 - 0)) => have q12 := (fun (q10 : @Not (@Tropic.Cmp q3 (Scale.v beach) q11 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                             (@Scale.R.val G (0 - 0)) (Scale.R.val (dim V))))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q19 := (fun (q9 : @Tropic.Good q3 false false (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                             (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) q17 (@Tropic.Step.prod_left q3 _ _ _ (@Tropic.Op.divRow q3 _ _) q9) :);
                             (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q19 :)
                           exact Classical.byContradiction q21)
  · rw [d2_sym,d2_sym (fun _ => 0)]; exact h.change_base _
  · exact h.change_base _
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _
     have q2 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
     have q3 := @Scale.instSmallProdObj _ _ _ q2 instSmallRootSheet
     have q4 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
     have q5 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q4)
     have q6 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q3 q5)
     have q7 := @tape_nonempty A Reed
     let q8 := d2 (X a) (X b)
     let q9 := Scale.R.val q8 - Scale.R.val q8
     have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
     have q12 := Tropic.Op.subRow q11 (Scale.R.val q8) (Scale.R.val q8)
     have q13 := Tropic.spot_intro q11 ({ base := 5, env := Tropic.fork q11 0 (fun h => q9) fun h => Scale.R.val q8 }) 0 q9 5 rfl rfl
     have q14 := Tropic.spot_intro q11 ({ base := 5, env := Tropic.fork q11 0 (fun h => q9) fun h => Scale.R.val q8 }) 1 (Scale.R.val q8) 5 rfl rfl
     have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q14 q12)
     let q18 := Tropic.Step.one q11
     let q21 := Q 509999930
     have q23 := fun (q20 : Tropic.Good q11 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q11 true true q21) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q21) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q11 q21 true q20)
     have q24 := Tropic.Step.cmp_link q11 (Scale.v beach) q21 q18 (@And.right _ _ (@QS_cmp _)) q23
     have q28 := fun (q1 : ¬Small beach (dim V) (q8 - q8)) => have q19 := (fun (q17 : ¬Tropic.Cmp q11 (Scale.v beach) q18 (Scale.R.val (q8 - q8) / Scale.R.val (dim V))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q26 := (fun
       (q16 : Tropic.Good q11 false false q9) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q24 (@Tropic.Step.prod_left q11 q9 _ _ (@Tropic.Op.divRow q11 q9 _) q16) :);
       (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ (Tropic.Lin.ofZero _ _ false q9 _ q15) 0 (@Tropic.checked q11 _ _ 5 rfl rfl) q26 :)
     exact Classical.byContradiction q28)

set_option maxHeartbeats 4000000 in
theorem smooth (a b c d) (away : Away s a b c d) :
    Small locTier V.dim (gap (reset X a) (reset X b) (reset X c) (reset X d)) := by
  have g := h.flat a b c d away
  rw [show gap (reset X a) (reset X b) (reset X c) (reset X d) = gap (X a) (X b) (X c) (X d)
    - (d2 (X a) (X b) - d2 (reset X a) (reset X b))
    - (d2 (X b) (X c) - d2 (reset X b) (reset X c))
    - (d2 (X c) (X d) - d2 (reset X c) (reset X d))
    - (d2 (X d) (X a) - d2 (reset X d) (reset X a))
    + (d2 (X a) (X c) - d2 (reset X a) (reset X c))
    + (d2 (X b) (X d) - d2 (reset X b) (reset X d)) by unfold gap; ring]
  unfold locTier
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
   have q3 := @Scale.instSmallProdObj _ _ _ q2 instSmallRootSheet
   have q4 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
   have q5 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q4)
   have q6 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q3 q5)
   have q7 := @tape_nonempty A Reed
   let q8 := reset X a
   let q9 := reset X b
   let q10 := d2 (X a) (X b) - d2 q8 q9
   let q11 := reset X c
   let q12 := reset X d
   let q13 := gap (X a) (X b) (X c) (X d) - q10 - (d2 (X b) (X c) - d2 q9 q11) - (d2 (X c) (X d) - d2 q11 q12)
   let q14 := d2 (X d) (X a) - d2 q12 q8
   let q15 := q13 - q14 + (d2 (X a) (X c) - d2 q8 q11)
   let q16 := d2 (X b) (X d) - d2 q9 q12
   let q17 := q15 + q16
   have q19 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q20 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q19 }
   let q21 := Tropic.Step.two q20
   let q22 := Scale.R.val q16
   let q23 := Scale.R.val q15 + q22
   let q24 := Scale.R.val (d2 (X b) (X d)) - Scale.R.val (d2 q9 q12)
   let q25 := Scale.v (QS 509999900)
   let q26 := Tropic.Step.cost q20 q25
   let q27 := Tropic.Step.one q20
   let q28 := Scale.R.val (dim V)
   have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q30 := Scale.R.val (gap (X a) (X b) (X c) (X d))
   let q31 := Scale.R.val (d2 (X a) (X b)) - Scale.R.val (d2 q8 q9)
   let q32 := Scale.R.val (d2 (X b) (X c)) - Scale.R.val (d2 q9 q11)
   let q33 := Scale.R.val (d2 (X c) (X d)) - Scale.R.val (d2 q11 q12)
   let q34 := Scale.R.val q14
   let q35 := Scale.R.val q13 - q34
   let q36 := Scale.R.val (d2 (X d) (X a)) - Scale.R.val (d2 q12 q8)
   let q37 := Tropic.Step.cost q20 (Scale.v pebble)
   let q38 := Tropic.Op.inv q20 (Scale.R.val m)
   let q39 := q28 / Scale.R.val m
   let q40 : (Tropic.Basis q20) := { base := 27, env := Tropic.fork q20 17 (Tropic.fork q20 8 (Tropic.fork q20 3 (Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q26) fun h => q27) (Tropic.fork q20 2 (fun h => q25) fun h => q22 / q28))
                                       (Tropic.fork q20 5 (Tropic.fork q20 4 (fun h => q23) fun h => Tropic.Op.inv q20 q28) (Tropic.fork q20 6 (fun h => Scale.R.val q17 / q28) (Tropic.fork q20 7 (fun h => q24) fun h => Q 509999930))))
                                       (Tropic.fork q20 12 (Tropic.fork q20 10 (Tropic.fork q20 9 (fun h => Q 509999900) fun h => 2) (Tropic.fork q20 11 (fun h => Tropic.Op.sub q20 2 q25) fun h => q30 - Scale.R.val q10)) (Tropic.fork q20 14
                                       (Tropic.fork q20 13 (fun h => q31) fun h => q30) (Tropic.fork q20 15 (fun h => Scale.R.val (gap (X a) (X b) (X c) (X d) - q10) - Scale.R.val (d2 (X b) (X c) - d2 q9 q11)) (Tropic.fork q20 16 (fun h =>
                                       q32) fun h => Scale.R.val (gap (X a) (X b) (X c) (X d) - q10 - (d2 (X b) (X c) - d2 q9 q11)) - Scale.R.val (d2 (X c) (X d) - d2 q11 q12)))))) (Tropic.fork q20 26 (Tropic.fork q20 21 (Tropic.fork q20 19
     (Tropic.fork q20 18 (fun h => q33) fun h => q35) (Tropic.fork q20 20 (fun h => q36) fun h => Scale.R.val (d2 (X a) (X c)) - Scale.R.val (d2 q8 q11))) (Tropic.fork q20 23 (Tropic.fork q20 22 (fun h => Scale.R.val
     (q13 - q14) + Scale.R.val (d2 (X a) (X c) - d2 q8 q11)) fun h => Scale.R.val q10 / q28) (Tropic.fork q20 24 (fun h => Scale.R.val (d2 (X b) (X c) - d2 q9 q11) / q28) (Tropic.fork q20 25 (fun h => Scale.R.val (d2 (X c)
     (X d) - d2 q11 q12) / q28) fun h => q34 / q28)))) (Tropic.fork q20 30 (Tropic.fork q20 28 (Tropic.fork q20 27 (fun h => q37) fun h => q30 / Scale.R.val m) (Tropic.fork q20 29 (fun h => q28) fun h => q38)) (Tropic.fork q20 32
     (Tropic.fork q20 31 (fun h => q39) fun h => Scale.v pebble) (Tropic.fork q20 33 (fun h => Tropic.Step.cost q20 (Q 509999900)) (Tropic.fork q20 34 (fun h => Tropic.Op.sub q20 2 (Scale.v pebble)) fun h => Scale.R.val (d2 (X a)
     (X c) - d2 q8 q11) / q28))))) }
   have q41 := Tropic.spot_intro q20 q40 15 (Scale.R.val (gap (X a) (X b) (X c) (X d) - q10) - Scale.R.val (d2 (X b) (X c) - d2 q9 q11)) 27 rfl rfl
   have q42 := Tropic.spot_intro q20 q40 12 (q30 - Scale.R.val q10) 27 rfl rfl
   have q43 := Tropic.Lin.radd _ _ _ _ q41 _ _ (Tropic.spot_intro q20 q40 16 q32 27 rfl rfl) _ _ q42 (Tropic.Op.subRow q20 (q30 - Scale.R.val q10) q32)
   have q44 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q20 q40 _ _ (@Tropic.spot_intro q20 q40 17 _ 27 rfl rfl) q33 _ (@Tropic.spot_intro q20 q40 18 q33 27 rfl rfl) _ _ q41 (@Tropic.Op.subRow q20 _ q33))
   have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q43) _ q44
   have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 _ _ (@Tropic.Lin.radd q20 _ _ _ (@Tropic.spot_intro q20 _ 12 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q20 _ 13 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q20 _ 14 _ 27 rfl rfl)
     (@Tropic.Op.subRow q20 _ _))) _ q45
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q40 _ (@Tropic.Lin.radd q20 q40 q35 _ (@Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) q36 _ (@Tropic.spot_intro q20 q40 20 q36 27 rfl rfl) _ _
     (@Tropic.spot_intro q20 q40 17 _ 27 rfl rfl) (@Tropic.Op.subRow q20 _ q36))) _ (@Tropic.Lin.rzPlus q20 q40 _ (@Tropic.Lin.radd q20 q40 q35 _ (@Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) _ _
     (@Tropic.spot_intro q20 q40 21 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q20 q40 22 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.radd q20 q40 _ _ (@Tropic.spot_intro q20 q40 22 _ 27 rfl rfl) q24 _ (@Tropic.spot_intro q20 q40 7 q24 27 rfl rfl) q23 _
     (@Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) rfl))
   have q48 := Tropic.Lin.ofZero _ _ false q23 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q47)
   have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q20 q40 _ (@Tropic.Lin.radd q20 q40 _ _ q42 q31 _ (@Tropic.spot_intro q20 q40 13 q31 27 rfl rfl) q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl)
     (@Tropic.Op.subRow q20 q30 q31)) _ q43) _ (@Tropic.Lin.rzPlus q20 q40 _ (@Tropic.Lin.radd q20 q40 _ _ (@Tropic.spot_intro q20 q40 17 _ 27 rfl rfl) q33 _ (@Tropic.spot_intro q20 q40 18 q33 27 rfl rfl) _ _ q41
     (@Tropic.Op.subRow q20 _ q33)) _ (@Tropic.Lin.radd q20 q40 q35 _ (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) q36 _ (@Tropic.spot_intro q20 q40 20 q36 27 rfl rfl) _ _ (@Tropic.spot_intro q20 q40 17 _ 27 rfl rfl)
     (@Tropic.Op.subRow q20 _ q36)))
   have q57 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 509999930 rfl
   have q58 := @Iff.mp _ (¬Tropic.Cmp q20 (Q 509999900) (Q 509999930) q27) (@Iff.refl _) (Q_gap q57)
   let q59 := Scale.v beach
   have q60 := Tropic.Step.cmp_link q20 q59 (Q 509999930) q27 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q58)
   have q67 := fun (q65 : ¬Tropic.Cmp q20 (Scale.v pebble) q27 q39) => @Iff.mp _ (¬¬Grow (Scale.v pebble) 1 (Scale.R.val (dim V / m))) (Iff.refl (¬Small pebble m (dim V))) (@heavy _ _ _ _ _ qi1 _ _ _ _ h) (@Iff.mpr _ _ (@Iff.refl _) q65)
   have q70 := fun (q64 : Tropic.Good q20 false false q38) => have q68 := (Tropic.Step.prod_right _ q28 _ q39 (Tropic.Op.divRow q20 q28 (Scale.R.val m)) q64 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q60 q68 :)
   have q72 := Tropic.spot_intro q20 q40 5 (Tropic.Op.inv q20 q28) 27 rfl rfl
   have q76 := fun (q73 : Tropic.Good q20 false false q28) => have q74 := (Tropic.Step.prod_left q20 q28 q38 q39 (Tropic.Op.divRow q20 q28 (Scale.R.val m)) q73 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q60 q74 :)
   have q77 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q20 q40 29 q28 27 rfl rfl) _ _ q72 rfl q76
   let q78 := Tropic.Mag.join q20 q59 (Q 509999900)
   let q79 := Tropic.Mag.join q20 q78 (Q 5)
   have q80 := Tropic.Mag.ofUnit _ _ q79 _ (Tropic.Mag.negUnit _ _ _ q77)
   have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 _ _ (@Tropic.Mag.ofOne q20 q40 _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl))) _ q80
   have q82 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl)
   have q83 := Tropic.Mag.ofUnit _ _ q79 _ (Tropic.Mag.negUnit _ _ _ q82)
   have q85 := Tropic.spot_intro q20 q40 9 (Q 509999900) 27 rfl rfl
   have q86 := @Nat.le_of_ble_eq_true (Nat.succ 5) 509999900 rfl
   have q87 := @Iff.mp _ (¬Tropic.Cmp q20 (Q 5) (Q 509999900) q27) (@Iff.refl _) (Q_gap q86)
   have q88 := Tropic.Mag.ofUnit _ _ (Q 5) _ (Tropic.Mag.negUnit _ _ _ q82)
   have q91 := fun (q89 : Tropic.Good q20 false false q26) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q89)
   have q95 := Tropic.checked q20 q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 9))))) 27 rfl rfl
   have q97 := fun (q84 : Tropic.Cmp q20 q21 q26 q27) => have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) q84 q91 (Tropic.Mag.twoMark q20 (Q 5)) :);
     have q93 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q88 _ q92) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _ q85 _ _
     (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q87) q93 :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _ q85 q87 q60 _ q94 q95 :);
     (Tropic.Mag.finish _ _ q96 :)
   have q98 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 2 q25 27 rfl rfl) (Tropic.Step.cost_ub _ _ q97) q91 (Tropic.Mag.twoMark q20 q79)
   have q100 := Tropic.Lin.ofZero _ _ true q27 _ (@Tropic.Lin.rzPlus q20 q40 _ (@Tropic.Lin.rscale q20 q40 _ _ (@Tropic.spot_intro q20 q40 10 _ 27 rfl rfl) q27 _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) 1 2 (@Tropic.Op.castRow q20 2)) _
     (@Tropic.Lin.radd q20 q40 _ _ (@Tropic.spot_intro q20 q40 11 _ 27 rfl rfl) q25 _ (Tropic.spot_intro q20 q40 2 q25 27 rfl rfl) _ _ (@Tropic.spot_intro q20 q40 10 _ 27 rfl rfl) (@Tropic.Op.subRow q20 _ q25)))
   have q102 := Tropic.spot_intro q20 q40 11 (Tropic.Op.sub q20 2 q25) 27 rfl rfl
   have q103 := @Iff.mp _ (Tropic.Good q20 true true (Tropic.Op.sub q20 2 q25)) (Tropic.Op.leSub q20 2 q25) (Scale.two_le (QS 509999900))
   have q106 := fun (q99 : ¬Tropic.Promo q20 true q27 q25) => have q101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q40 2 q25 27 rfl rfl) q99 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 2))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q102 q103) :);
     (Tropic.Lin.finish q20 q40 true q27 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 10)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 27 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q104) 1 (@Tropic.checked q20 q40 _ 27 rfl rfl)
        (Tropic.Step.pos_one q20) :)
   have q107 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q106)
   have q108 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q20 q79)
   have q109 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 2 q25 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q21 _ _ q107 q60)
     (Tropic.Mag.rightMark _ _ _ _ q108)
   have q110 := Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.plus _ _ _ _ q98 _ q109)
   have q111 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ q110 (@Tropic.checked q20 q40 _ 27 rfl rfl)
   have q114 := Tropic.spot_intro q20 q40 32 (Scale.v pebble) 27 rfl rfl
   have q116 := Tropic.Mag.ofUnit _ _ q78 _ (Tropic.Mag.negUnit _ _ _ q82)
   have q117 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 2 q25 27 rfl rfl) (Tropic.Step.cost_ub _ _ q97) q91 (Tropic.Mag.twoMark q20 q78)
   have q118 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q20 q78)
   have q119 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 2 q25 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q21 _ _ q107 q60) q118
   have q120 := Tropic.Mag.plus _ _ _ _ q116 _ (Tropic.Mag.plus _ _ _ _ q117 _ q119)
   have q121 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ q120 (@Tropic.checked q20 q40 _ 27 rfl rfl)
   have q127 := fun (q125 : Tropic.Good q20 false false q37) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q125)
   have q136 := Tropic.spot_intro q20 q40 8 (Q 509999930) 27 rfl rfl
   have q137 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q20 q78)
   have q138 := Tropic.Mag.weak _ _ _ _ _ _ q136 _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q58) q137
   have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _ q136 q58 q60 _ q138 (@Tropic.checked q20 q40 _ 27 rfl rfl)
   have q144 := Tropic.Lin.ofZero _ _ true q27 _ (@Tropic.Lin.rzPlus q20 q40 _ (@Tropic.Lin.rscale q20 q40 _ _ (@Tropic.spot_intro q20 q40 10 _ 27 rfl rfl) q27 _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) 1 2 (@Tropic.Op.castRow q20 2)) _
     (@Tropic.Lin.radd q20 q40 _ _ (@Tropic.spot_intro q20 q40 34 _ 27 rfl rfl) _ _ q114 _ _ (@Tropic.spot_intro q20 q40 10 _ 27 rfl rfl) (@Tropic.Op.subRow q20 _ _)))
   have q145 := Tropic.spot_intro q20 q40 34 (Tropic.Op.sub q20 2 (Scale.v pebble)) 27 rfl rfl
   have q146 := @Iff.mp _ (Tropic.Good q20 true true (Tropic.Op.sub q20 2 (Scale.v pebble))) (Tropic.Op.leSub q20 2 (Scale.v pebble)) (Scale.two_le (QS 5))
   have q149 := fun (q143 : ¬Tropic.Promo q20 true q27 (Scale.v pebble)) => have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 32))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q114 q143) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 34))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q145 q146) :); (Tropic.Lin.finish q20 q40 true q27 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 27 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 34)) (Tropic.Pack.spot (Nat.pow 27 32)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 32))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 27 34))))) (Tropic.Lin.plus _ _ _ _ _ q144 _ q147) 1 (@Tropic.checked q20 q40 _ 27 rfl rfl)
                                                                                              (Tropic.Step.pos_one q20) :)
   have q150 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q149)
   have q151 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q20 q79)
   have q152 := Tropic.Mag.weak _ _ _ _ _ _ q114 _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q21 _ _ q150 q60) q151
   have q161 := Tropic.Mag.weak _ _ _ _ _ _ q136 _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q58) (Tropic.Mag.leftMark _ _ _ _ q108)
   have q162 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _ q136 q58 q60 _ q161 (@Tropic.checked q20 q40 _ 27 rfl rfl)
   have q163 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q79 _ q82) _ (@Tropic.Mag.plus q20 q40 q79 _ (@Tropic.Mag.marked q20 q40 q79 _ _ (@Tropic.spot_intro q20 q40 33 _ 27 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q108)) _
     (@Tropic.Mag.weak q20 q40 q79 q21 _ _ q85 _ _ (@Tropic.spot_intro q20 q40 33 _ 27 rfl rfl) (@Tropic.Step.cost_lb q20 _) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q20 q79)))
   have q164 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _ q85 q87 q60 _ q163 (@Tropic.checked q20 q40 _ 27 rfl rfl)
   have q173 := fun (q170 : Tropic.Good q20 false false (Tropic.Op.inv q20 q28)) => have q171 := (Tropic.Step.prod_left q20 q28 q38 q39 (Tropic.Op.divRow q20 q28 (Scale.R.val m)) (@Iff.mp _ _
     (@Tropic.Step.inv_good q20 q28 _ rfl _ _) q170) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q60 q171 :)
   have q231 := Tropic.Mag.rootMark q20 (Tropic.Mag.join q20 (Q 509999900) q59)
   have q232 := Tropic.Mag.weak _ _ _ _ _ _ q136 _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (And.right (QS_cmp 509999930)) (Tropic.Step.cmp_z _ _ _ _ q58) (Tropic.Mag.rightMark _ _ _ _ q231)
   have q233 := Tropic.checked q20 q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 8))))) 27 rfl rfl
   have q234 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _ q136 q58 q60 _ q232 q233
   have q244 := Tropic.Mag.twoMark q20 (Tropic.Mag.join q20 (Q 509999900) q59)
   have q361 := Tropic.spot_intro q20 q40 3 (q22 / q28) 27 rfl rfl
   have q362 := @Iff.mp _ (¬Tropic.Cmp q20 q59 q27 (q22 / q28)) (@Iff.refl _) (@change_pair _ _ _ _ _ qi1 _ _ _ _ h b d)
   have q363 := Tropic.checked q20 q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))) 27 rfl rfl
   have q366 := fun (q1 : ¬Small (QS 509999900) (dim V) q17) => have q56 := (fun (q55 : ¬Tropic.Cmp q20 q25 q27 (Scale.R.val q17 / q28)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q55) :); have q62 := (fun (q54 : Tropic.Good q20 false false q23) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q60 (@Tropic.Step.prod_left q20 q23 _ _ (@Tropic.Op.divRow q20 q23 q28) q54) :); have q112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _
     (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (Classical.byContradiction q56) q60 q111 :); have q113 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 q79 _ (@Tropic.Mag.ofMul q20 q40 q23 _
     (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (@Tropic.Op.divRow q20 q23 q28) (@Tropic.Step.cmp_link q20 q25 q27 _ (Classical.byContradiction q56) q60))) _ q112 :);
     have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _ (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (Classical.byContradiction q56) q60 q121 :); have q123 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q20 q40 q78 _ (@Tropic.Mag.ofMul q20 q40 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (@Tropic.Op.divRow q20 q23 q28)
     (@Tropic.Step.cmp_link q20 q25 q27 _ (Classical.byContradiction q56) q60))) _ q122 :); have q124 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q40 q78 _ (@Tropic.Mag.ofUnit q20 q40 q78 _ q82) _ (@Tropic.Mag.ofUnit q20 q40 q78 _
     (Tropic.Mag.negUnit _ _ _ q77))) _ q123 :); have q208 := (fun (q50 : Tropic.Cmp q20 q21 q23 q35) => have q166 := (fun (q53 : Tropic.Cmp q20 q21 q35 q30) => have q63 := (Tropic.Step.cmp_link _ _ _ _ q53
     (Tropic.Step.cmp_link _ _ _ _ q50 q62) :); have q71 := (Tropic.Step.prod_nz _ q30 _ (q30 / Scale.R.val m) (Tropic.Op.divRow q20 q30 (Scale.R.val m)) q63 q70 :); have q132 := (Tropic.Mag.ofUnit _ _ q78 _ (@Tropic.Mag.negUnit q20 q40 _
     (@Tropic.Mag.ofMul q20 q40 q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q38 _ (@Tropic.spot_intro q20 q40 30 q38 27 rfl rfl) _ _ (@Tropic.spot_intro q20 q40 28 _ 27 rfl rfl) (Tropic.Op.divRow q20 q30 (Scale.R.val m)) q71)) :);
     have q133 := (Tropic.Mag.plus _ _ _ _ q132 _ (@Tropic.Mag.plus q20 q40 q78 _ (@Tropic.Mag.weak q20 q40 q78 q21 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q35 _ (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) q50 q62
     (Tropic.Mag.twoMark q20 q78)) _ (@Tropic.Mag.weak q20 q40 q78 q21 q35 _ (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q50 q62)
     (Tropic.Mag.twoMark q20 q78))) :); have q141 := (fun (q115 : Tropic.Cmp q20 q21 q37 q27) => have q128 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 27 q37 27 rfl rfl) _ _
     (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) q115 q127 (Tropic.Mag.twoMark q20 q78) :); have q129 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q20 q40 27 q37 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q116 _ q128)
     (@Tropic.checked q20 q40 _ 27 rfl rfl) :); have q130 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 31 q39 27 rfl rfl) (Classical.byContradiction q67) q60 q129 :);
     have q131 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 q78 _ (@Tropic.Mag.ofMul q20 q40 q28 _ (Tropic.spot_intro q20 q40 29 q28 27 rfl rfl) q38 _ (@Tropic.spot_intro q20 q40 30 q38 27 rfl rfl) q39 _
     (Tropic.spot_intro q20 q40 31 q39 27 rfl rfl) (Tropic.Op.divRow q20 q28 (Scale.R.val m)) (@Tropic.Step.cmp_link q20 _ q27 q39 (Classical.byContradiction q67) q60))) _ q130 :); have q134 := (Tropic.Mag.plus _ _ _ _ q124 _
     (Tropic.Mag.plus _ _ _ _ q131 _ q133) :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q40 28 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) g) q71 _ q134
     (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q135 q139) :) :); have q142 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q20 q40 27 q37 27 rfl rfl) _ _ q114
     (Tropic.Step.cost_ub _ _ q141) q127 (Tropic.Mag.twoMark q20 q79) :); have q153 := (Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.plus _ _ _ _ q142 _ q152) :); have q154 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q20 q40 27 q37 27 rfl rfl) _ q153 (@Tropic.checked q20 q40 _ 27 rfl rfl) :); have q155 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 31 q39 27 rfl rfl)
     (Classical.byContradiction q67) q60 q154 :); have q156 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 q79 _ (@Tropic.Mag.ofMul q20 q40 q28 _ (Tropic.spot_intro q20 q40 29 q28 27 rfl rfl) q38 _
     (@Tropic.spot_intro q20 q40 30 q38 27 rfl rfl) q39 _ (@Tropic.spot_intro q20 q40 31 q39 27 rfl rfl) (Tropic.Op.divRow q20 q28 (Scale.R.val m)) (@Tropic.Step.cmp_link q20 _ q27 q39 (Classical.byContradiction q67) q60))) _ q155 :);
     have q157 := (Tropic.Mag.ofUnit _ _ q79 _ (@Tropic.Mag.negUnit q20 q40 _ (@Tropic.Mag.ofMul q20 q40 q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q38 _ (@Tropic.spot_intro q20 q40 30 q38 27 rfl rfl) _ _
     (@Tropic.spot_intro q20 q40 28 _ 27 rfl rfl) (Tropic.Op.divRow q20 q30 (Scale.R.val m)) q71)) :); have q158 := (Tropic.Mag.plus _ _ _ _ q157 _ (@Tropic.Mag.plus q20 q40 q79 _ (@Tropic.Mag.weak q20 q40 q79 q21 q23 _
     (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q35 _ (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) q50 q62 (Tropic.Mag.twoMark q20 q79)) _ (@Tropic.Mag.weak q20 q40 q79 q21 q35 _ (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) q30 _
     (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q50 q62) (Tropic.Mag.twoMark q20 q79))) :); have q159 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q81 _ q113) _
     (Tropic.Mag.plus _ _ _ _ q156 _ q158) :); have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q40 28 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) g) q71 _ q159
     (@Tropic.checked q20 q40 _ 27 rfl rfl) :); have q165 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q160 q162) q164 :); (Tropic.Mag.finish _ _ q165 :) :); have q167 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q166 :); have q179 := (fun (q168 : Tropic.Cmp q20 q21 q35 q31) => have q169 := (Tropic.Step.cmp_link _ _ _ _ q168 (Tropic.Step.cmp_link _ _ _ _ q50 q62) :);
     have q174 := (Tropic.Step.prod_nz _ q31 _ (Scale.R.val q10 / q28) (Tropic.Op.divRow q20 q31 q28) q169 q173 :); have q175 := (Tropic.Mag.ofUnit _ _ q78 _ (@Tropic.Mag.negUnit q20 q40 _ (@Tropic.Mag.ofMul q20 q40 q31 _
     (Tropic.spot_intro q20 q40 13 q31 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 23 _ 27 rfl rfl) (Tropic.Op.divRow q20 q31 q28) q174)) :); have q176 := (Tropic.Mag.plus _ _ _ _ q175 _ (@Tropic.Mag.plus q20 q40 q78 _
     (@Tropic.Mag.weak q20 q40 q78 q21 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q35 _ (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) q50 q62 (Tropic.Mag.twoMark q20 q78)) _ (@Tropic.Mag.weak q20 q40 q78 q21 q35 _
     (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) q31 _ (Tropic.spot_intro q20 q40 13 q31 27 rfl rfl) q168 (Tropic.Step.cmp_link _ _ _ _ q50 q62) (Tropic.Mag.twoMark q20 q78))) :); have q177 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q20 q40 23 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h a b)) q174 _ (Tropic.Mag.plus _ _ _ _ q123 _ q176)
     (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q177 q139) :) :); have q180 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q20 q40 13 q31 27 rfl rfl) q179 :);
     have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 14)) q167 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q180 :); have q182 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q35 _ q52) _ q181 :);
     have q188 := (fun (q183 : Tropic.Cmp q20 q21 q35 q32) => have q184 := (Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofMul q20 q40 q32 _ (Tropic.spot_intro q20 q40 16 q32 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 24 _ 27 rfl rfl)
     (@Tropic.Op.divRow q20 q32 q28) (@Tropic.Step.prod_nz q20 q32 _ _ (@Tropic.Op.divRow q20 q32 q28) (@Tropic.Step.cmp_link q20 q21 q35 q32 q183 (Tropic.Step.cmp_link _ _ _ _ q50 q62)) q173)) :); have q185 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q78 _ q184) _ (@Tropic.Mag.plus q20 q40 q78 _ (@Tropic.Mag.weak q20 q40 q78 q21 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q35 _ (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) q50 q62
     (Tropic.Mag.twoMark q20 q78)) _ (@Tropic.Mag.weak q20 q40 q78 q21 q35 _ (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) q32 _ (Tropic.spot_intro q20 q40 16 q32 27 rfl rfl) q183 (Tropic.Step.cmp_link _ _ _ _ q50 q62)
     (Tropic.Mag.twoMark q20 q78))) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q40 24 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@change_pair G κ C V A qi1 X f m s h b c)) (@Tropic.Step.prod_nz q20 q32 _ _ (@Tropic.Op.divRow q20 q32 q28) (@Tropic.Step.cmp_link q20 q21 q35 q32 q183 (Tropic.Step.cmp_link _ _ _ _ q50 q62)) q173) _
     (Tropic.Mag.plus _ _ _ _ q123 _ q185) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q186 q139) :) :); have q189 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q20 q40 16 q32 27 rfl rfl) q188 :); have q195 := (fun (q190 : Tropic.Cmp q20 q21 q35 q33) => have q191 := (Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofMul q20 q40 q33 _
     (Tropic.spot_intro q20 q40 18 q33 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 25 _ 27 rfl rfl) (@Tropic.Op.divRow q20 q33 q28) (@Tropic.Step.prod_nz q20 q33 _ _ (@Tropic.Op.divRow q20 q33 q28)
     (@Tropic.Step.cmp_link q20 q21 q35 q33 q190 (Tropic.Step.cmp_link _ _ _ _ q50 q62)) q173)) :); have q192 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q78 _ q191) _ (@Tropic.Mag.plus q20 q40 q78 _
     (@Tropic.Mag.weak q20 q40 q78 q21 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q35 _ (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) q50 q62 (Tropic.Mag.twoMark q20 q78)) _ (@Tropic.Mag.weak q20 q40 q78 q21 q35 _
     (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) q33 _ (Tropic.spot_intro q20 q40 18 q33 27 rfl rfl) q190 (Tropic.Step.cmp_link _ _ _ _ q50 q62) (Tropic.Mag.twoMark q20 q78))) :); have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q20 q40 25 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h c d)) (@Tropic.Step.prod_nz q20 q33 _ _ (@Tropic.Op.divRow q20 q33 q28)
     (@Tropic.Step.cmp_link q20 q21 q35 q33 q190 (Tropic.Step.cmp_link _ _ _ _ q50 q62)) q173) _ (Tropic.Mag.plus _ _ _ _ q123 _ q192) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q193 q139) :) :); have q196 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q20 q40 18 q33 27 rfl rfl) q195 :); have q201 := (fun (q51 : ¬Tropic.Cmp q20 q21 q35 q36) =>
     have q197 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q20 q40 20 q36 27 rfl rfl) q51 :); have q198 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) q196 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 20))) q197 :); have q199 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) q189 _ q198 :); (Tropic.Lin.finish q20 q40 false q35 false (Tropic.Pack.spot (Nat.pow 27 19))
     (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 19))
     (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))))) (Tropic.Lin.plus _ _ _ _ _ q182 _ q199) 0
     (@Tropic.checked q20 q40 _ 27 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q50 q62) :) :); have q202 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q201) (Tropic.Step.cmp_link _ _ _ _ q50 q62) :);
     have q203 := (Tropic.Step.prod_nz _ q36 _ (q34 / q28) (Tropic.Op.divRow q20 q36 q28) q202 q173 :); have q204 := (Tropic.Mag.ofUnit _ _ q78 _ (@Tropic.Mag.negUnit q20 q40 _ (@Tropic.Mag.ofMul q20 q40 q36 _
     (Tropic.spot_intro q20 q40 20 q36 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 26 _ 27 rfl rfl) (Tropic.Op.divRow q20 q36 q28) q203)) :); have q205 := (Tropic.Mag.plus _ _ _ _ q204 _ (@Tropic.Mag.plus q20 q40 q78 _
     (@Tropic.Mag.weak q20 q40 q78 q21 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q35 _ (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) q50 q62 (Tropic.Mag.twoMark q20 q78)) _ (@Tropic.Mag.weak q20 q40 q78 q21 q35 _
     (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) q36 _ (Tropic.spot_intro q20 q40 20 q36 27 rfl rfl) (Classical.byContradiction q201) (Tropic.Step.cmp_link _ _ _ _ q50 q62) (Tropic.Mag.twoMark q20 q78))) :);
     have q206 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q40 26 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h d a)) q203 _
     (Tropic.Mag.plus _ _ _ _ q123 _ q205) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q206 q139) :) :); have q307 := (fun (q49 : Tropic.Cmp q20 q21 q23 q30) => have q228 := (fun
     (q210 : Tropic.Cmp q20 q21 q30 q31) => have q215 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q20 q40 13 q31 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 23 _ 27 rfl rfl) (Tropic.Op.divRow q20 q31 q28)
     (@Tropic.Step.prod_nz q20 q31 _ _ (Tropic.Op.divRow q20 q31 q28) (@Tropic.Step.cmp_link q20 q21 q30 q31 q210 (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62)) q173) :); have q216 := (Tropic.Mag.ofUnit _ _ q59 _
     (Tropic.Mag.negUnit _ _ _ q215) :); have q217 := (Tropic.Mag.plus _ _ _ _ q216 _ (@Tropic.Mag.plus q20 q40 q59 _ (@Tropic.Mag.weak q20 q40 q59 q21 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q30 _
     (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q49 q62 (@Tropic.Mag.twoMark q20 q59)) _ (@Tropic.Mag.weak q20 q40 q59 q21 q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q31 _ (Tropic.spot_intro q20 q40 13 q31 27 rfl rfl) q210
     (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62) (@Tropic.Mag.twoMark q20 q59))) :); have q219 := (fun (q211 : Tropic.Cmp q20 q21 q26 q27) => have q212 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _
     (@Tropic.Mag.plus q20 q40 q59 _ (@Tropic.Mag.ofUnit q20 q40 q59 _ (Tropic.Mag.negUnit _ _ _ q82)) _ (@Tropic.Mag.weak q20 q40 q59 q21 q26 _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) q27 _
     (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) q211 q91 (@Tropic.Mag.twoMark q20 q59))) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); have q213 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _
     (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (Classical.byContradiction q56) q60 q212 :); have q214 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 q59 _ (@Tropic.Mag.ofMul q20 q40 q23 _
     (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (@Tropic.Op.divRow q20 q23 q28) (@Tropic.Step.cmp_link q20 q25 q27 _ (Classical.byContradiction q56) q60))) _ q213 :);
     have q218 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q40 23 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h a b))
     (@Tropic.Step.prod_nz q20 q31 _ _ (Tropic.Op.divRow q20 q31 q28) (@Tropic.Step.cmp_link q20 q21 q30 q31 q210 (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62)) q173) _ (Tropic.Mag.plus _ _ _ _ q214 _ q217)
     (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q218 :) :); have q220 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 2 q25 27 rfl rfl)
     (Tropic.Step.cost_ub _ _ q219) q91 (Tropic.Mag.twoMark q20 q78) :); have q221 := (Tropic.Mag.plus _ _ _ _ q116 _ (Tropic.Mag.plus _ _ _ _ q220 _ q119) :); have q222 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ q221 (@Tropic.checked q20 q40 _ 27 rfl rfl) :); have q223 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _ (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl)
     (Classical.byContradiction q56) q60 q222 :); have q224 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 q78 _ (@Tropic.Mag.ofMul q20 q40 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _ q72 _ _
     (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (@Tropic.Op.divRow q20 q23 q28) (@Tropic.Step.cmp_link q20 q25 q27 _ (Classical.byContradiction q56) q60))) _ q223 :); have q225 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 q78 _
     (Tropic.Mag.negUnit _ _ _ q215)) _ (@Tropic.Mag.plus q20 q40 q78 _ (@Tropic.Mag.weak q20 q40 q78 q21 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q49 q62
     (Tropic.Mag.twoMark q20 q78)) _ (@Tropic.Mag.weak q20 q40 q78 q21 q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q31 _ (Tropic.spot_intro q20 q40 13 q31 27 rfl rfl) q210 (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62)
     (Tropic.Mag.twoMark q20 q78))) :); have q226 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q40 23 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@change_pair G κ C V A qi1 X f m s h a b)) (@Tropic.Step.prod_nz q20 q31 _ _ (Tropic.Op.divRow q20 q31 q28) (@Tropic.Step.cmp_link q20 q21 q30 q31 q210 (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62)) q173) _
     (Tropic.Mag.plus _ _ _ _ q224 _ q225) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q226 q139) :) :); have q229 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q20 q40 13 q31 27 rfl rfl) q228 :); have q254 := (fun (q230 : Tropic.Cmp q20 q21 q30 q32) => have q239 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q20 q40 16 q32 27 rfl rfl) _ _ q72 _ _
     (@Tropic.spot_intro q20 q40 24 _ 27 rfl rfl) (Tropic.Op.divRow q20 q32 q28) (@Tropic.Step.prod_nz q20 q32 _ _ (Tropic.Op.divRow q20 q32 q28) (@Tropic.Step.cmp_link q20 q21 q30 q32 q230
     (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62)) q173) :); have q240 := (Tropic.Mag.ofUnit _ _ q59 _ (Tropic.Mag.negUnit _ _ _ q239) :); have q241 := (Tropic.Mag.plus _ _ _ _ q240 _ (@Tropic.Mag.plus q20 q40 q59 _
     (@Tropic.Mag.weak q20 q40 q59 q21 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q49 q62 (@Tropic.Mag.twoMark q20 q59)) _ (@Tropic.Mag.weak q20 q40 q59 q21 q30 _
     (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q32 _ (Tropic.spot_intro q20 q40 16 q32 27 rfl rfl) q230 (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62) (@Tropic.Mag.twoMark q20 q59))) :); have q243 := (fun
     (q235 : Tropic.Cmp q20 q21 q26 q27) => have q236 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ (@Tropic.Mag.plus q20 q40 q59 _ (@Tropic.Mag.ofUnit q20 q40 q59 _ (Tropic.Mag.negUnit _ _ _ q82)) _
     (@Tropic.Mag.weak q20 q40 q59 q21 q26 _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) q27 _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) q235 q91 (@Tropic.Mag.twoMark q20 q59))) (@Tropic.checked q20 q40 _ 27 rfl rfl) :);
     have q237 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _ (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (Classical.byContradiction q56) q60 q236 :); have q238 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q20 q40 q59 _ (@Tropic.Mag.ofMul q20 q40 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (@Tropic.Op.divRow q20 q23 q28)
     (@Tropic.Step.cmp_link q20 q25 q27 _ (Classical.byContradiction q56) q60))) _ q237 :); have q242 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q40 24 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h b c)) (@Tropic.Step.prod_nz q20 q32 _ _ (@Tropic.Op.divRow q20 q32 q28) (@Tropic.Step.cmp_link q20 q21 q30 q32 q230
     (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62)) q173) _ (Tropic.Mag.plus _ _ _ _ q238 _ q241) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q242 :) :); have q245 := (Tropic.Mag.weak _ _ _ q21 _ _
     (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 2 q25 27 rfl rfl) (Tropic.Step.cost_ub _ _ q243) q91 q244 :); have q246 := (Tropic.Mag.plus _ _ _ _ q245 _ (@Tropic.Mag.weak q20 q40 _ _ q25 _
     (Tropic.spot_intro q20 q40 2 q25 27 rfl rfl) q27 _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q21 _ _ q107 q60) (@Tropic.Mag.leftMark q20 _ _ q59 q231)) :);
     have q247 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 _ _ (Tropic.Mag.negUnit _ _ _ q82)) _ q246 :); have q248 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ q247
     (@Tropic.checked q20 q40 _ 27 rfl rfl) :); have q249 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _ (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (Classical.byContradiction q56) q60 q248 :);
     have q250 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 _ _ (@Tropic.Mag.ofMul q20 q40 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (@Tropic.Op.divRow q20 q23 q28)
     (@Tropic.Step.cmp_link q20 q25 q27 _ (Classical.byContradiction q56) q60))) _ q249 :); have q251 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 _ _ (Tropic.Mag.negUnit _ _ _ q239)) _ (@Tropic.Mag.plus q20 q40 _ _
     (@Tropic.Mag.weak q20 q40 _ q21 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q49 q62 q244) _ (@Tropic.Mag.weak q20 q40 _ q21 q30 _
     (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q32 _ (Tropic.spot_intro q20 q40 16 q32 27 rfl rfl) q230 (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62) q244)) :); have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q20 q40 24 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h b c)) (@Tropic.Step.prod_nz q20 q32 _ _ (@Tropic.Op.divRow q20 q32 q28)
     (@Tropic.Step.cmp_link q20 q21 q30 q32 q230 (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62)) q173) _ (Tropic.Mag.plus _ _ _ _ q250 _ q251) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q234 q252) :) :); have q255 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q20 q40 16 q32 27 rfl rfl) q254 :); have q256 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 13))) q229 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) q255 :); have q257 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q40 _ q30 _ q52) _ q256 :); have q277 := (fun (q258 : Tropic.Cmp q20 q21 q30 q33) =>
     have q263 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q20 q40 18 q33 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 25 _ 27 rfl rfl) (Tropic.Op.divRow q20 q33 q28) (@Tropic.Step.prod_nz q20 q33 _ _
     (Tropic.Op.divRow q20 q33 q28) (@Tropic.Step.cmp_link q20 q21 q30 q33 q258 (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62)) q173) :); have q264 := (Tropic.Mag.ofUnit _ _ q59 _ (Tropic.Mag.negUnit _ _ _ q263) :);
     have q265 := (Tropic.Mag.plus _ _ _ _ q264 _ (@Tropic.Mag.plus q20 q40 q59 _ (@Tropic.Mag.weak q20 q40 q59 q21 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q49 q62
     (@Tropic.Mag.twoMark q20 q59)) _ (@Tropic.Mag.weak q20 q40 q59 q21 q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q33 _ (Tropic.spot_intro q20 q40 18 q33 27 rfl rfl) q258 (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62)
     (@Tropic.Mag.twoMark q20 q59))) :); have q267 := (fun (q259 : Tropic.Cmp q20 q21 q26 q27) => have q260 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ (@Tropic.Mag.plus q20 q40 q59 _
     (@Tropic.Mag.ofUnit q20 q40 q59 _ (Tropic.Mag.negUnit _ _ _ q82)) _ (@Tropic.Mag.weak q20 q40 q59 q21 q26 _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) q27 _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) q259 q91
     (@Tropic.Mag.twoMark q20 q59))) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); have q261 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _ (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl)
     (Classical.byContradiction q56) q60 q260 :); have q262 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 q59 _ (@Tropic.Mag.ofMul q20 q40 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _ q72 _ _
     (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (@Tropic.Op.divRow q20 q23 q28) (@Tropic.Step.cmp_link q20 q25 q27 _ (Classical.byContradiction q56) q60))) _ q261 :); have q266 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q20 q40 25 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h c d)) (@Tropic.Step.prod_nz q20 q33 _ _ (@Tropic.Op.divRow q20 q33 q28)
     (@Tropic.Step.cmp_link q20 q21 q30 q33 q258 (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62)) q173) _ (Tropic.Mag.plus _ _ _ _ q262 _ q265) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q266 :) :);
     have q268 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 2 q25 27 rfl rfl) (Tropic.Step.cost_ub _ _ q267) q91 q244 :); have q269 := (Tropic.Mag.plus _ _ _ _ q268 _
     (@Tropic.Mag.weak q20 q40 _ _ q25 _ (Tropic.spot_intro q20 q40 2 q25 27 rfl rfl) q27 _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q21 _ _ q107 q60)
     (@Tropic.Mag.leftMark q20 _ _ q59 q231)) :); have q270 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 _ _ (Tropic.Mag.negUnit _ _ _ q82)) _ q269 :); have q271 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ q270 (@Tropic.checked q20 q40 _ 27 rfl rfl) :); have q272 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _ (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl)
     (Classical.byContradiction q56) q60 q271 :); have q273 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 _ _ (@Tropic.Mag.ofMul q20 q40 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _ q72 _ _
     (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (@Tropic.Op.divRow q20 q23 q28) (@Tropic.Step.cmp_link q20 q25 q27 _ (Classical.byContradiction q56) q60))) _ q272 :); have q274 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 _ _
     (Tropic.Mag.negUnit _ _ _ q263)) _ (@Tropic.Mag.plus q20 q40 _ _ (@Tropic.Mag.weak q20 q40 _ q21 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q49 q62 q244) _
     (@Tropic.Mag.weak q20 q40 _ q21 q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q33 _ (Tropic.spot_intro q20 q40 18 q33 27 rfl rfl) q258 (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62) q244)) :);
     have q275 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q40 25 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h c d))
     (@Tropic.Step.prod_nz q20 q33 _ _ (@Tropic.Op.divRow q20 q33 q28) (@Tropic.Step.cmp_link q20 q21 q30 q33 q258 (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62)) q173) _ (Tropic.Mag.plus _ _ _ _ q273 _ q274)
     (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q234 q275) :) :); have q278 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q20 q40 18 q33 27 rfl rfl) q277 :);
     have q298 := (fun (q279 : Tropic.Cmp q20 q21 q30 q36) => have q284 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q20 q40 20 q36 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 26 _ 27 rfl rfl) (Tropic.Op.divRow q20 q36 q28)
     (@Tropic.Step.prod_nz q20 q36 _ _ (Tropic.Op.divRow q20 q36 q28) (@Tropic.Step.cmp_link q20 q21 q30 q36 q279 (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62)) q173) :); have q285 := (Tropic.Mag.ofUnit _ _ q59 _
     (Tropic.Mag.negUnit _ _ _ q284) :); have q286 := (Tropic.Mag.plus _ _ _ _ q285 _ (@Tropic.Mag.plus q20 q40 q59 _ (@Tropic.Mag.weak q20 q40 q59 q21 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q30 _
     (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q49 q62 (@Tropic.Mag.twoMark q20 q59)) _ (@Tropic.Mag.weak q20 q40 q59 q21 q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q36 _ (Tropic.spot_intro q20 q40 20 q36 27 rfl rfl) q279
     (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62) (@Tropic.Mag.twoMark q20 q59))) :); have q288 := (fun (q280 : Tropic.Cmp q20 q21 q26 q27) => have q281 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _
     (@Tropic.Mag.plus q20 q40 q59 _ (@Tropic.Mag.ofUnit q20 q40 q59 _ (Tropic.Mag.negUnit _ _ _ q82)) _ (@Tropic.Mag.weak q20 q40 q59 q21 q26 _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) q27 _
     (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) q280 q91 (@Tropic.Mag.twoMark q20 q59))) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); have q282 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _
     (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (Classical.byContradiction q56) q60 q281 :); have q283 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 q59 _ (@Tropic.Mag.ofMul q20 q40 q23 _
     (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (@Tropic.Op.divRow q20 q23 q28) (@Tropic.Step.cmp_link q20 q25 q27 _ (Classical.byContradiction q56) q60))) _ q282 :);
     have q287 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q40 26 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h d a))
     (@Tropic.Step.prod_nz q20 q36 _ _ (Tropic.Op.divRow q20 q36 q28) (@Tropic.Step.cmp_link q20 q21 q30 q36 q279 (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62)) q173) _ (Tropic.Mag.plus _ _ _ _ q283 _ q286)
     (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q287 :) :); have q289 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 2 q25 27 rfl rfl)
     (Tropic.Step.cost_ub _ _ q288) q91 q244 :); have q290 := (Tropic.Mag.plus _ _ _ _ q289 _ (@Tropic.Mag.weak q20 q40 _ _ q25 _ (Tropic.spot_intro q20 q40 2 q25 27 rfl rfl) q27 _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@And.left _ _
     (@QS_cmp _)) (Tropic.Step.cmp_link _ q21 _ _ q107 q60) (@Tropic.Mag.leftMark q20 _ _ q59 q231)) :); have q291 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 _ _ (Tropic.Mag.negUnit _ _ _ q82)) _ q290 :);
     have q292 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q20 q40 0 q26 27 rfl rfl) _ q291 (@Tropic.checked q20 q40 _ 27 rfl rfl) :); have q293 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) _ _
     (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (Classical.byContradiction q56) q60 q292 :); have q294 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 _ _ (@Tropic.Mag.ofMul q20 q40 q23 _
     (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 6 _ 27 rfl rfl) (@Tropic.Op.divRow q20 q23 q28) (@Tropic.Step.cmp_link q20 q25 q27 _ (Classical.byContradiction q56) q60))) _ q293 :);
     have q295 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q40 _ _ (Tropic.Mag.negUnit _ _ _ q284)) _ (@Tropic.Mag.plus q20 q40 _ _ (@Tropic.Mag.weak q20 q40 _ q21 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q30 _
     (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q49 q62 q244) _ (@Tropic.Mag.weak q20 q40 _ q21 q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q36 _ (Tropic.spot_intro q20 q40 20 q36 27 rfl rfl) q279
     (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62) q244)) :); have q296 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q40 26 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@change_pair G κ C V A qi1 X f m s h d a)) (@Tropic.Step.prod_nz q20 q36 _ _ (Tropic.Op.divRow q20 q36 q28) (@Tropic.Step.cmp_link q20 q21 q30 q36 q279 (@Tropic.Step.cmp_link q20 q21 q23 q30 q49 q62)) q173) _
     (Tropic.Mag.plus _ _ _ _ q294 _ q295) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q234 q296) :) :); have q299 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q20 q40 20 q36 27 rfl rfl) q298 :); have q304 := (fun (q209 : ¬Tropic.Cmp q20 q21 q30 q35) => have q300 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) q209 :);
     have q301 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) q299 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) q300 :); have q302 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 18))) q278 _ q301 :); (Tropic.Lin.finish q20 q40 false q30 true (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15))
     (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19)))))) (Tropic.Lin.plus _ _ _ _ _ q257 _ q302) 0 (@Tropic.checked q20 q40 _ 27 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q49 q62) :) :);
     have q305 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q304) (Tropic.Step.cmp_link _ _ _ _ q49 q62) :); have q306 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) _ _
     (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q208 q305 _ (@Tropic.Mag.plus q20 q40 q21 _ (@Tropic.Mag.weak q20 q40 q21 q21 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q49 q62
     (@Tropic.Mag.rootMark q20 q21)) _ (@Tropic.Mag.weak q20 q40 q21 q21 q30 _ (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q35 _ (Tropic.spot_intro q20 q40 19 q35 27 rfl rfl) (Classical.byContradiction q304)
     (Tropic.Step.cmp_link _ _ _ _ q49 q62) (@Tropic.Mag.rootMark q20 q21))) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q306 :) :); have q308 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q20 q40 14 q30 27 rfl rfl) q307 :); have q309 := (Tropic.Lin.plus _ _ _ _ _ q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) q308 :); have q316 := (fun (q310 : Tropic.Cmp q20 q21 q23 q31) =>
     have q311 := (Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofMul q20 q40 q31 _ (Tropic.spot_intro q20 q40 13 q31 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 23 _ 27 rfl rfl) (Tropic.Op.divRow q20 q31 q28)
     (@Tropic.Step.prod_nz q20 q31 _ _ (Tropic.Op.divRow q20 q31 q28) (@Tropic.Step.cmp_link q20 q21 q23 q31 q310 q62) q173)) :); have q312 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _
     (Tropic.spot_intro q20 q40 13 q31 27 rfl rfl) q310 q62 (Tropic.Mag.twoMark q20 q78) :); have q313 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q78 _ q311) _ q312 :); have q314 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q20 q40 23 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h a b)) (@Tropic.Step.prod_nz q20 q31 _ _ (Tropic.Op.divRow q20 q31 q28)
     (@Tropic.Step.cmp_link q20 q21 q23 q31 q310 q62) q173) _ (Tropic.Mag.plus _ _ _ _ q123 _ q313) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q314 q139) :) :);
     have q317 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q20 q40 13 q31 27 rfl rfl) q316 :); have q324 := (fun (q318 : Tropic.Cmp q20 q21 q23 q32) => have q319 := (Tropic.Mag.negUnit _ _ _
     (@Tropic.Mag.ofMul q20 q40 q32 _ (Tropic.spot_intro q20 q40 16 q32 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 24 _ 27 rfl rfl) (Tropic.Op.divRow q20 q32 q28) (@Tropic.Step.prod_nz q20 q32 _ _ (Tropic.Op.divRow q20 q32 q28)
     (@Tropic.Step.cmp_link q20 q21 q23 q32 q318 q62) q173)) :); have q320 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 16 q32 27 rfl rfl) q318 q62
     (Tropic.Mag.twoMark q20 q78) :); have q321 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q78 _ q319) _ q320 :); have q322 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q40 24 _ 27 rfl rfl) _ _
     (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h b c)) (@Tropic.Step.prod_nz q20 q32 _ _ (Tropic.Op.divRow q20 q32 q28)
     (@Tropic.Step.cmp_link q20 q21 q23 q32 q318 q62) q173) _ (Tropic.Mag.plus _ _ _ _ q123 _ q321) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q322 q139) :) :);
     have q325 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q20 q40 16 q32 27 rfl rfl) q324 :); have q326 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 13)) q317 (Tropic.Pack.spot (Nat.pow 27 16)) q325 :);
     have q333 := (fun (q327 : Tropic.Cmp q20 q21 q23 q33) => have q328 := (Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofMul q20 q40 q33 _ (Tropic.spot_intro q20 q40 18 q33 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 25 _ 27 rfl rfl)
     (Tropic.Op.divRow q20 q33 q28) (@Tropic.Step.prod_nz q20 q33 _ _ (Tropic.Op.divRow q20 q33 q28) (@Tropic.Step.cmp_link q20 q21 q23 q33 q327 q62) q173)) :); have q329 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 18 q33 27 rfl rfl) q327 q62 (Tropic.Mag.twoMark q20 q78) :); have q330 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q78 _ q328) _ q329 :);
     have q331 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q40 25 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h c d))
     (@Tropic.Step.prod_nz q20 q33 _ _ (Tropic.Op.divRow q20 q33 q28) (@Tropic.Step.cmp_link q20 q21 q23 q33 q327 q62) q173) _ (Tropic.Mag.plus _ _ _ _ q123 _ q330) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q331 q139) :) :); have q334 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q20 q40 18 q33 27 rfl rfl) q333 :); have q341 := (fun (q335 : Tropic.Cmp q20 q21 q23 q36) =>
     have q336 := (Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofMul q20 q40 q36 _ (Tropic.spot_intro q20 q40 20 q36 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 26 _ 27 rfl rfl) (Tropic.Op.divRow q20 q36 q28)
     (@Tropic.Step.prod_nz q20 q36 _ _ (Tropic.Op.divRow q20 q36 q28) (@Tropic.Step.cmp_link q20 q21 q23 q36 q335 q62) q173)) :); have q337 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _
     (Tropic.spot_intro q20 q40 20 q36 27 rfl rfl) q335 q62 (Tropic.Mag.twoMark q20 q78) :); have q338 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q78 _ q336) _ q337 :); have q339 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q20 q40 26 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h d a)) (@Tropic.Step.prod_nz q20 q36 _ _ (Tropic.Op.divRow q20 q36 q28)
     (@Tropic.Step.cmp_link q20 q21 q23 q36 q335 q62) q173) _ (Tropic.Mag.plus _ _ _ _ q123 _ q338) (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q339 q139) :) :);
     have q342 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q20 q40 20 q36 27 rfl rfl) q341 :); have q343 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 18)) q334 (Tropic.Pack.spot (Nat.pow 27 20)) q342 :);
     have q349 := (fun (q344 : Tropic.Cmp q20 q21 q23 (Scale.R.val (d2 (X a) (X c)) - Scale.R.val (d2 q8 q11))) => have q345 := (Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofMul q20 q40 _ _
     (@Tropic.spot_intro q20 q40 21 _ 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 35 _ 27 rfl rfl) (@Tropic.Op.divRow q20 _ q28) (@Tropic.Step.prod_nz q20 _ _ _ (@Tropic.Op.divRow q20 _ q28)
     (@Tropic.Step.cmp_link q20 q21 q23 _ q344 q62) q173)) :); have q346 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q78 _ q345) _ (@Tropic.Mag.weak q20 q40 q78 q21 q23 _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _
     (@Tropic.spot_intro q20 q40 21 _ 27 rfl rfl) q344 q62 (Tropic.Mag.twoMark q20 q78)) :); have q347 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q40 35 _ 27 rfl rfl) _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h a c)) (@Tropic.Step.prod_nz q20 _ _ _ (@Tropic.Op.divRow q20 _ q28) (@Tropic.Step.cmp_link q20 q21 q23 _ q344 q62) q173) _ (Tropic.Mag.plus _ _ _ _ q123 _ q346)
     (@Tropic.checked q20 q40 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q347 q139) :) :); have q350 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q20 q40 21 _ 27 rfl rfl) q349 :);
     have q355 := (fun (q18 : ¬Tropic.Cmp q20 q21 q23 q24) => have q351 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q20 q40 7 q24 27 rfl rfl) q18 :); have q352 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 21))) q350 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q351 :); have q353 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q309 _ q326) _ (Tropic.Lin.plus _ _ _ _ _ q343 _ q352) :);
     (Tropic.Lin.finish q20 q40 false q23 true (Tropic.Pack.spot (Nat.pow 27 4)) (@Tropic.spot_intro q20 _ 4 q23 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot
     (Nat.pow 27 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.Pack.spot (Nat.pow 27 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.Pack.spot (Nat.pow 27 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))))) q353 0 (@Tropic.checked q20 q40 _ 27 rfl rfl) q62 :) :); have q356 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q355) q62 :);
     have q357 := (Tropic.Step.prod_nz _ q24 _ (q22 / q28) (Tropic.Op.divRow q20 q24 q28) q356 q173 :); have q358 := (Tropic.Mag.ofUnit _ _ q78 _ (@Tropic.Mag.negUnit q20 q40 _ (@Tropic.Mag.ofMul q20 q40 q24 _
     (Tropic.spot_intro q20 q40 7 q24 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q20 q40 3 _ 27 rfl rfl) (Tropic.Op.divRow q20 q24 q28) q357)) :); have q359 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q40 4 q23 27 rfl rfl) _ _
     (Tropic.spot_intro q20 q40 7 q24 27 rfl rfl) (Classical.byContradiction q355) q62 (Tropic.Mag.twoMark q20 q78) :); have q360 := (Tropic.Mag.plus _ _ _ _ q123 _ (Tropic.Mag.plus _ _ _ _ q358 _ q359) :);
     have q364 := (Tropic.Mag.forceOut _ _ _ _ _ _ q361 _ _ (Tropic.spot_intro q20 q40 1 q27 27 rfl rfl) q362 q357 _ q360 q363 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q364 q139) :)
   exact Classical.byContradiction q366)

theorem growth (a) :
    (d2 (reset X a) (reset X ∅) / V.dim).val ^ 2
      ≼ₐ[locPrice.v] ((HFinset.card a:ℝˢ)+1)^3 := by
  unfold locPrice; (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    let q2 := Scale.v (QS 100)
                    have q3 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                    have q4 := @Scale.instSmallProdObj _ _ _ q3 instSmallRootSheet
                    have q5 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                    have q6 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q5)
                    have q7 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q4 q6)
                    have q8 := @tape_nonempty A Reed
                    let q9 := d2 (reset X a) (reset X ∅)
                    let q10 := Scale.R.val (q9 / dim V) ^ 2
                    let q11 : (Hy ℝ) := hnatCast (HFinset.card a) + 1
                    let q12 := q11 ^ 3
                    have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q15 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q14 }
                    let q17 := Tropic.Step.one q15
                    let q18 := Scale.R.val q9
                    let q19 := Scale.R.val (dim V)
                    let q20 := Tropic.Op.inv q15 q19
                    let q21 := d2 (X a) (X ∅)
                    let q22 := Scale.R.val q21
                    let q23 := q22 - q18
                    let q24 := Tropic.Step.cost q15 (Scale.v pebble)
                    let q25 := q22 / q19
                    let q26 := Scale.R.val (q21 / dim V) ^ 2
                    have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q28 := Tropic.Op.sub q15 2 (Scale.v pebble)
                    let q29 : (Tropic.Basis q15) := { base := 37, env := Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q12) fun h => q10) (Tropic.fork q15 2 (fun h => q17) fun h => q18))
                                                        (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q20) fun h => q18 / q19) (Tropic.fork q15 6 (fun h => q11) (Tropic.fork q15 7 (fun h => q23) fun h => Scale.R.val (q21 - q9) / q19))))
                                                        (Tropic.fork q15 12 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => hnatCast (HFinset.card a)) fun h => q22) (Tropic.fork q15 11 (fun h => q24) fun h => q25)) (Tropic.fork q15 14
                      (Tropic.fork q15 13 (fun h => q26) fun h => Scale.v pebble) (Tropic.fork q15 15 (fun h => Q 100) (Tropic.fork q15 16 (fun h => 2) fun h => q28)))) }
                    have q30 := Tropic.spot_intro q15 q29 9 (hnatCast (HFinset.card a)) 37 rfl rfl
                    have q31 := Tropic.Lin.radd _ _ _ _ q30 _ _ (Tropic.spot_intro q15 q29 2 q17 37 rfl rfl) _ _ (Tropic.spot_intro q15 q29 6 q11 37 rfl rfl) (@Eq.refl (Hy ℝ) q11)
                    have q32 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzNeg _ _ _ q31)
                    have q33 := Tropic.Lin.ofGood _ _ true q17 false _ _ q30 (trop_hnatCast (HFinset.card a))
                    have q37 := fun (q16 : ¬Tropic.Promo q15 true q17 q11) => have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q29 6 q11 37 rfl rfl) q16 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                      (Nat.pow 37 9)) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) q34 :); (Tropic.Lin.finish q15 q29 true q17 true (Tropic.Pack.spot (Nat.pow 37 2)) (@Tropic.spot_intro q15 _ 2 q17 37 rfl rfl) (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 2)))
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.swap
                                                                                                          (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q35) 0 (@Tropic.checked q15 q29 _ 37 rfl rfl)
                                                                                                          (Tropic.Step.pos_one q15) :)
                    have q38 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q37)
                    have q39 := @Nat.le_of_ble_eq_true (Nat.succ 100) 509999930 rfl
                    have q40 := @Iff.mp _ (¬Tropic.Cmp q15 (Q 100) (Q 509999930) q17) (@Iff.refl _) (Q_gap q39)
                    have q41 := Tropic.Step.cmp_link q15 (Scale.v beach) (Q 509999930) q17 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q40)
                    let q42 := Tropic.Step.two q15
                    have q44 := fun (q13 : Tropic.Good q15 false false q12) => Tropic.Step.cmp_link _ q42 _ _ q38 q41 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q15 q11 q12 2 rfl) q13)
                    have q45 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q15 q29 2 q17 37 rfl rfl)
                    have q51 := Tropic.Mag.ofUnit _ _ q2 _ q45
                    have q52 := Tropic.Mag.ofUnit _ _ q2 _ (@Tropic.Mag.negUnit q15 q29 _ (@Tropic.Mag.ofPow q15 q29 q11 _ (Tropic.spot_intro q15 q29 6 q11 37 rfl rfl) q12 _ (@Tropic.spot_intro q15 q29 0 q12 37 rfl rfl) 3 rfl
                      (@Tropic.Step.cmp_link q15 q42 q17 q11 q38 q41)))
                    have q56 := Tropic.Lin.ofZero _ _ false q18 _ (@Tropic.Lin.rzNeg q15 q29 _ (@Tropic.Lin.radd q15 q29 q23 _ (Tropic.spot_intro q15 q29 7 q23 37 rfl rfl) q18 _ (Tropic.spot_intro q15 q29 3 q18 37 rfl rfl) q22 _
                      (@Tropic.spot_intro q15 q29 10 q22 37 rfl rfl) (@Tropic.Op.subRow q15 q22 q18)))
                    let q66 := Tropic.Mag.join q15 q2 (Q 5)
                    have q75 := Tropic.Mag.ofUnit _ _ q66 _ (Tropic.Mag.negUnit _ _ _ q45)
                    have q76 := Tropic.spot_intro q15 q29 14 (Scale.v pebble) 37 rfl rfl
                    have q79 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q45)
                    have q82 := fun (q80 : Tropic.Good q15 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q80)
                    have q93 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzPlus q15 q29 _ (@Tropic.Lin.rscale q15 q29 _ _ (@Tropic.spot_intro q15 q29 16 _ 37 rfl rfl) q17 _ (Tropic.spot_intro q15 q29 2 q17 37 rfl rfl) 1 2
                      (@Tropic.Op.castRow q15 2)) _ (@Tropic.Lin.radd q15 q29 q28 _ (@Tropic.spot_intro q15 q29 17 q28 37 rfl rfl) _ _ q76 _ _ (@Tropic.spot_intro q15 q29 16 _ 37 rfl rfl) (@Tropic.Op.subRow q15 _ _)))
                    have q94 := @Iff.mp _ (Tropic.Good q15 true true q28) (Tropic.Op.leSub q15 2 (Scale.v pebble)) (Scale.two_le (QS 5))
                    have q95 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q15 q29 17 q28 37 rfl rfl) q94
                    have q98 := fun (q92 : ¬Tropic.Promo q15 true q17 (Scale.v pebble)) => have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q76 q92)
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) q95 :); (Tropic.Lin.finish q15 q29 true q17 true (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.spot_intro q15 q29 2 q17 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 2)) 2)))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 37 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17)))))
                                                                                       (Tropic.Lin.plus _ _ _ _ _ q93 _ q96) 1 (@Tropic.checked q15 q29 _ 37 rfl rfl) (Tropic.Step.pos_one q15) :)
                    have q99 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q98)
                    have q100 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q15 q66)
                    have q101 := Tropic.Mag.weak _ _ _ _ _ _ q76 _ _ (Tropic.spot_intro q15 q29 2 q17 37 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q42 _ _ q99 q41) q100
                    have q108 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 100 rfl)
                    have q109 := @Iff.mp _ (¬Tropic.Cmp q15 (Q 5) (Q 100) q17) (@Iff.refl _) q108
                    have q110 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q15 q66)
                    have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q29 15 (Q 100) 37 rfl rfl) _ _ (Tropic.spot_intro q15 q29 2 q17 37 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q109) q110
                    have q112 := Tropic.checked q15 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))))) 37 rfl rfl
                    have q113 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q29 2 q17 37 rfl rfl) _ _ (Tropic.spot_intro q15 q29 15 (Q 100) 37 rfl rfl) q109 q41 _ q111 q112
                    have q128 := Tropic.checked q15 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5)))) 2))
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 5)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                      (Nat.pow 37 6)) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7))
                      (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 37 8)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) 3))))) 37 rfl rfl
                    have q130 := fun (q1 : ¬Grow q2 q10 q12) => have q48 := (fun (q46 : Tropic.Good q15 false false (q18 / q19)) => Tropic.Step.cmp_z q15 q2 q10 q12 q1 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q15 _ q10 1 rfl) q46) :);
                      have q49 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q15 q29 3 q18 37 rfl rfl) _ _ (Tropic.spot_intro q15 q29 4 q20 37 rfl rfl) _ _ (@Tropic.spot_intro q15 q29 5 _ 37 rfl rfl) (Tropic.Op.divRow q15 q18 q19) q48 :);
                      have q50 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q49) 2 :); have q53 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q29 q2 _ (@Tropic.Mag.ofPow q15 q29 _ _
                      (@Tropic.spot_intro q15 q29 5 _ 37 rfl rfl) q10 _ (@Tropic.spot_intro q15 q29 1 q10 37 rfl rfl) 2 rfl q48)) _ q52 :); have q54 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q51 _ q50) _ q53 :); have q60 := (fun
                      (q58 : Tropic.Good q15 false false q18) => Tropic.Step.cmp_z q15 q2 q10 q12 q1 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q15 _ q10 1 rfl) (@Tropic.Step.prod_left q15 q18 q20 _ (Tropic.Op.divRow q15 q18 q19) q58)) :);
                      have q63 := (fun (q61 : Tropic.Good q15 false false q20) => Tropic.Step.cmp_z q15 q2 q10 q12 q1 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q15 _ q10 1 rfl) (@Tropic.Step.prod_right q15 q18 q20 _
                      (Tropic.Op.divRow q15 q18 q19) q61)) :); have q115 := (fun (q57 : Tropic.Cmp q15 q42 q18 q22) => have q64 := (Tropic.Step.prod_nz q15 q22 q20 q25 (Tropic.Op.divRow q15 q22 q19)
                      (Tropic.Step.cmp_link _ _ _ _ q57 q60) q63 :); have q65 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q15 q29 10 q22 37 rfl rfl) _ _ (Tropic.spot_intro q15 q29 4 q20 37 rfl rfl) _ _
                      (Tropic.spot_intro q15 q29 12 q25 37 rfl rfl) (Tropic.Op.divRow q15 q22 q19) q64 :); have q67 := (Tropic.Mag.ofUnit _ _ q66 _ (Tropic.Mag.negUnit _ _ _ q65) :); have q68 := (Tropic.Mag.plus _ _ _ _
                      (@Tropic.Mag.ofUnit q15 q29 _ _ (@Tropic.Mag.ofPow q15 q29 _ _ (@Tropic.spot_intro q15 q29 5 _ 37 rfl rfl) q10 _ (Tropic.spot_intro q15 q29 1 q10 37 rfl rfl) 2 rfl q48)) _ (Tropic.Mag.times _ _ _ _ q67 2) :);
                      have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 q29 _ _ (@Tropic.Mag.ofUnit q15 q29 _ _ q49) 2) _ q68 :); have q70 := (Tropic.Mag.ofUnit _ _ q66 _ (@Tropic.Mag.negUnit q15 q29 _
                      (@Tropic.Mag.ofPow q15 q29 q25 _ (Tropic.spot_intro q15 q29 12 q25 37 rfl rfl) q26 _ (@Tropic.spot_intro q15 q29 13 q26 37 rfl rfl) 2 rfl q64)) :); have q74 := (fun (q71 : Tropic.Good q15 false false q26) =>
                      have q72 := (@Iff.mp (Tropic.Good q15 false false q26) (Tropic.Good q15 false false q25) (Tropic.Step.pow_zero_link q15 q25 q26 1 rfl) q71 :); (Tropic.Step.prod_nz q15 q22 q20 q25 (Tropic.Op.divRow q15 q22 q19)
                      (Tropic.Step.cmp_link _ _ _ _ q57 q60) q63 q72 :) :); have q78 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q29 q2 _ (@Tropic.Mag.ofPow q15 q29 _ _ (@Tropic.spot_intro q15 q29 5 _ 37 rfl rfl) q10 _
                      (Tropic.spot_intro q15 q29 1 q10 37 rfl rfl) 2 rfl q48)) _ (@Tropic.Mag.times q15 q29 q2 _ (@Tropic.Mag.ofUnit q15 q29 q2 _ (Tropic.Mag.negUnit _ _ _ q65)) 2) :); have q90 := (fun (q77 : Tropic.Cmp q15 q42 q24 q17) =>
                      have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q29 11 q24 37 rfl rfl) _ _ (Tropic.spot_intro q15 q29 2 q17 37 rfl rfl) q77 q82 (Tropic.Mag.twoMark q15 q2) :);
                      have q84 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q15 q29 11 q24 37 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q79 _ q83) (@Tropic.checked q15 q29 _ 37 rfl rfl) :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q15 q29 13 q26 37 rfl rfl) _ _ (Tropic.spot_intro q15 q29 0 q12 37 rfl rfl) (@growth_old _ _ _ _ _ qi1 _ _ _ _ h a) q74 q84 :); have q86 := (Tropic.Mag.plus _ _ _ _ q85 _
                      (@Tropic.Mag.times q15 q29 q2 _ (@Tropic.Mag.weak q15 q29 q2 q42 q18 _ (Tropic.spot_intro q15 q29 3 q18 37 rfl rfl) q22 _ (Tropic.spot_intro q15 q29 10 q22 37 rfl rfl) q57 q60 (Tropic.Mag.twoMark q15 q2)) 2) :);
                      have q87 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q29 q2 _ (@Tropic.Mag.negUnit q15 q29 _ (@Tropic.Mag.ofPow q15 q29 q25 _ (Tropic.spot_intro q15 q29 12 q25 37 rfl rfl) q26 _
                      (Tropic.spot_intro q15 q29 13 q26 37 rfl rfl) 2 rfl q64))) _ q86 :); have q88 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q50 _ q78) _ q87 :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q15 q29 0 q12 37 rfl rfl) _ _ (Tropic.spot_intro q15 q29 1 q10 37 rfl rfl) q1 q44 _ q88 (@Tropic.checked q15 q29 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :);
                      have q91 := (Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q15 q29 11 q24 37 rfl rfl) _ _ q76 (Tropic.Step.cost_ub _ _ q90) q82 (Tropic.Mag.twoMark q15 q66) :); have q102 := (Tropic.Mag.plus _ _ _ _ q75 _
                      (Tropic.Mag.plus _ _ _ _ q91 _ q101) :); have q103 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q15 q29 11 q24 37 rfl rfl) _ q102 (@Tropic.checked q15 q29 _ 37 rfl rfl) :);
                      have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q29 13 q26 37 rfl rfl) _ _ (Tropic.spot_intro q15 q29 0 q12 37 rfl rfl) (@growth_old _ _ _ _ _ qi1 _ _ _ _ h a) q74 q103 :);
                      have q105 := (Tropic.Mag.plus _ _ _ _ q104 _ (@Tropic.Mag.times q15 q29 q66 _ (@Tropic.Mag.weak q15 q29 q66 q42 q18 _ (Tropic.spot_intro q15 q29 3 q18 37 rfl rfl) q22 _
                      (Tropic.spot_intro q15 q29 10 q22 37 rfl rfl) q57 q60 (Tropic.Mag.twoMark q15 q66)) 2) :); have q106 := (Tropic.Mag.plus _ _ _ _ q69 _ (Tropic.Mag.plus _ _ _ _ q70 _ q105) :);
                      have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q29 0 q12 37 rfl rfl) _ _ (Tropic.spot_intro q15 q29 1 q10 37 rfl rfl) q1 q44 _ q106 (@Tropic.checked q15 q29 _ 37 rfl rfl) :);
                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q107 q113) :) :); have q116 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q15 q29 10 q22 37 rfl rfl) q115 :); have q120 := (fun
                      (q55 : ¬Tropic.Cmp q15 q42 q18 q23) => have q117 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q29 7 q23 37 rfl rfl) q55 :); have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 37 10))) q116 (Tropic.Pack.spot (Nat.pow 37 7)) q117 :); (Tropic.Lin.finish q15 q29 false q18 true (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.spot_intro q15 q29 3 q18 37 rfl rfl)
                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.plus
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.spot (Nat.pow 37 7)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q118) 0 (@Tropic.checked q15 q29 _ 37 rfl rfl) q60 :) :);
                      have q121 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q120) q60 :); have q122 := (Tropic.Step.prod_nz _ q23 _ (Scale.R.val (q21 - q9) / q19) (Tropic.Op.divRow q15 q23 q19) q121 q63 :);
                      have q123 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q15 q29 7 q23 37 rfl rfl) _ _ (Tropic.spot_intro q15 q29 4 q20 37 rfl rfl) _ _ (@Tropic.spot_intro q15 q29 8 _ 37 rfl rfl)
                      (Tropic.Op.divRow q15 q23 q19) q122 :); have q124 := (Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q123) :); have q125 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.strong q15 q29 q2 _ _ _
                      (@Tropic.spot_intro q15 q29 8 _ 37 rfl rfl) q17 _ (Tropic.spot_intro q15 q29 2 q17 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h a _)) q122) 2 :); have q126 := (Tropic.Mag.plus _ _ _ _
                      (Tropic.Mag.times _ _ _ _ q124 2) _ q125 :); have q127 := (Tropic.Mag.plus _ _ _ _ q126 _ (@Tropic.Mag.plus q15 q29 q2 _ (@Tropic.Mag.times q15 q29 q2 _ (@Tropic.Mag.weak q15 q29 q2 q42 q18 _
                      (Tropic.spot_intro q15 q29 3 q18 37 rfl rfl) q23 _ (Tropic.spot_intro q15 q29 7 q23 37 rfl rfl) (Classical.byContradiction q120) q60 (Tropic.Mag.twoMark q15 q2)) 2) _ (@Tropic.Mag.times q15 q29 q2 _
                      (@Tropic.Mag.weak q15 q29 q2 q42 q17 _ (Tropic.spot_intro q15 q29 2 q17 37 rfl rfl) q11 _ (Tropic.spot_intro q15 q29 6 q11 37 rfl rfl) q38 q41 (Tropic.Mag.twoMark q15 q2)) 3)) :);
                      have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q29 0 q12 37 rfl rfl) _ _ (Tropic.spot_intro q15 q29 1 q10 37 rfl rfl) q1 q44 _ (Tropic.Mag.plus _ _ _ _ q54 _ q127) q128 :);
                      (Tropic.Mag.finish _ _ q129 :)
                    exact Classical.byContradiction q130)

set_option maxHeartbeats 4000000 in
theorem tail (a) {b} (step : LocStep T b) (small : T.Mod (HFinset.card a)) :
    Small T V.dim (ex (reset X a) (reset X ∅) (G.res b)) := by
  have l : Legal X := h.surf.legal
  obtain ⟨i,lo,hi⟩ := step
  have q : pebble ≤ QS i := by
    have := Q_gap (show 5 < i by omega); (set_option backward.isDefEq.respectTransparency false in
                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                          let q5 := Q 5
                                          let q6 := Tropic.Step.zero q4
                                          have q8 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
                                          have q9 := Tropic.Step.cmp_link q4 (Scale.v pebble) q5 (Tropic.Step.one q4) (@And.right _ _ (@QS_cmp _)) q8
                                          have q10 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v pebble) fun h => Q i) }) 0 (Tropic.Step.one q4) 5 rfl rfl
                                          have q11 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v pebble) fun h => Q i) }) 1 (Scale.v pebble) 5 rfl rfl
                                          have q13 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v (QS i)) q5)
                                          have q15 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v pebble) fun h => Q i) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 5 1))))) 5 rfl rfl
                                          have q19 := fun (q17 : Tropic.Good q4 false false (Q i)) => @Iff.mp (0 < Q i) (¬Tropic.Good q4 true true (Q i)) (Tropic.Op.ltNot q4 q6 (Q i)) (And.left (Q_large i)) (Tropic.Step.of_zero q4
                                            (Q i) true q17)
                                          have q20 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) _ _ q10 (@And.right _ _ (@QS_cmp i)) q19 (@Tropic.Mag.leftMark q4 _ _ q5 q13)
                                          have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) q9 _ q20 (@Tropic.checked q4 _ _ 5 rfl rfl)
                                          have q23 := fun (q1 : ¬pebble ≤ QS i) => have q12 := (Tropic.Step.cmp_z q4 (Scale.v (QS i)) (Scale.v pebble) (Tropic.Step.one q4) q1 :); have q14 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q10
                                            (And.left (QS_cmp 5)) q12 (Tropic.Mag.rightMark _ _ _ _ q13) :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q14 q15 :);
                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q21) :)
                                          exact Classical.byContradiction q23)
  have q' : QS i < wave := by
    have := Q_gap (show i < 509999960 by omega); (set_option backward.isDefEq.respectTransparency false in
                                                  have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                  let qq5 := Q 5
                                                  let qq6 := Tropic.Step.zero qq4
                                                  have qq8 := fun (qq2 : Tropic.Good qq4 false false qq5) => @Iff.mp (0 < qq5) (¬Tropic.Good qq4 true true qq5) (Tropic.Op.ltNot qq4 qq6 qq5) (@And.left _ _ (@Q_large _))
                                                    (Tropic.Step.of_zero qq4 qq5 true qq2)
                                                  let qq9 := Tropic.Step.one qq4
                                                  have qq10 := Tropic.Step.cmp_link qq4 (Scale.v pebble) qq5 qq9 (@And.right _ _ (@QS_cmp _)) qq8
                                                  have qq11 := @Nat.le_of_ble_eq_true (Nat.succ 5) 509999960 rfl
                                                  have qq12 := @Iff.mp _ (¬Tropic.Cmp qq4 qq5 (Q 509999960) qq9) (@Iff.refl _) (Q_gap qq11)
                                                  let qq13 := Q i
                                                  let qq14 := Tropic.Step.cost qq4 (Scale.v (QS i))
                                                  let qq15 := Tropic.Step.cost qq4 (Scale.v wave)
                                                  have qq16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let qq17 : (Tropic.Basis qq4) := { base := 11, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq14) fun h => qq9) (Tropic.fork qq4 2 (fun h => Scale.v (QS i))
                                                                                       (Tropic.fork qq4 3 (fun h => qq15) fun h => Scale.v wave))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 509999960) fun h => qq13)
                                                    (Tropic.fork qq4 7 (fun h => 2) (Tropic.fork qq4 8 (fun h => Tropic.Op.sub qq4 2 (Scale.v (QS i))) fun h => Tropic.Op.sub qq4 2 (Scale.v wave)))) }
                                                  have qq18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq4 qq17 1 qq9 11 rfl rfl)
                                                  have qq19 := Tropic.Mag.ofUnit _ _ qq13 _ (Tropic.Mag.negUnit _ _ _ qq18)
                                                  have qq20 := Tropic.spot_intro qq4 qq17 4 (Scale.v wave) 11 rfl rfl
                                                  have qq24 := Tropic.Lin.ofZero _ _ true qq9 _ (@Tropic.Lin.rzPlus qq4 qq17 _ (@Tropic.Lin.rscale qq4 qq17 _ _ (@Tropic.spot_intro qq4 qq17 7 _ 11 rfl rfl) qq9 _
                                                    (Tropic.spot_intro qq4 qq17 1 qq9 11 rfl rfl) 1 2 (@Tropic.Op.castRow qq4 2)) _ (@Tropic.Lin.radd qq4 qq17 _ _ (@Tropic.spot_intro qq4 qq17 9 _ 11 rfl rfl) _ _ qq20 _ _
                                                    (@Tropic.spot_intro qq4 qq17 7 _ 11 rfl rfl) (@Tropic.Op.subRow qq4 _ _)))
                                                  have qq25 := Tropic.spot_intro qq4 qq17 9 (Tropic.Op.sub qq4 2 (Scale.v wave)) 11 rfl rfl
                                                  have qq26 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 2 (Scale.v wave))) (Tropic.Op.leSub qq4 2 (Scale.v wave)) (Scale.two_le (QS 509999960))
                                                  have qq29 := fun (qq23 : ¬Tropic.Promo qq4 true qq9 (Scale.v wave)) => have qq27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                    (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq20 qq23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ qq25 qq26) :);
                                                    (Tropic.Lin.finish qq4 qq17 true qq9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro qq4 qq17 1 qq9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ qq24 _ qq27) 1 (@Tropic.checked qq4 qq17 _ 11 rfl rfl) (Tropic.Step.pos_one qq4) :)
                                                  have qq30 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq29)
                                                  let qq31 := Tropic.Step.two qq4
                                                  have qq32 := Tropic.spot_intro qq4 qq17 2 (Scale.v (QS i)) 11 rfl rfl
                                                  have qq36 := fun (qq34 : Tropic.Good qq4 false false qq13) => @Iff.mp (0 < qq13) (¬Tropic.Good qq4 true true qq13) (Tropic.Op.ltNot qq4 qq6 qq13) (And.left (Q_large i))
                                                    (Tropic.Step.of_zero qq4 qq13 true qq34)
                                                  have qq37 := Tropic.Mag.ofUnit _ _ qq31 _ (Tropic.Mag.negUnit _ _ _ qq18)
                                                  have qq40 := fun (qq38 : Tropic.Good qq4 false false qq14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq38)
                                                  have qq44 := @Iff.mp _ (¬Tropic.Cmp qq4 qq31 qq13 qq9) (Iff.refl (¬Grow 2 qq13 1)) (And.right (Q_large i))
                                                  have qq45 := Tropic.checked qq4 qq17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) 11 rfl rfl
                                                  have qq47 := fun (qq33 : Tropic.Cmp qq4 qq31 qq14 qq9) => have qq41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq17 0 qq14 11 rfl rfl) _ _
                                                    (Tropic.spot_intro qq4 qq17 1 qq9 11 rfl rfl) qq33 qq40 (Tropic.Mag.rootMark qq4 qq31) :); have qq42 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq4 qq17 0 qq14 11 rfl rfl) _
                                                    (Tropic.Mag.plus _ _ _ _ qq37 _ qq41) (@Tropic.checked qq4 qq17 _ 11 rfl rfl) :); have qq43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq17 6 qq13 11 rfl rfl) _ _
                                                    (Tropic.spot_intro qq4 qq17 1 qq9 11 rfl rfl) (@And.right _ _ (@QS_cmp i)) qq36 qq42 :); have qq46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq17 1 qq9 11 rfl rfl) _ _
                                                    (Tropic.spot_intro qq4 qq17 6 qq13 11 rfl rfl) qq44 qq10 _ qq43 qq45 :); (Tropic.Mag.finish _ _ qq46 :)
                                                  have qq48 := Tropic.Mag.weak _ _ _ qq31 _ _ (Tropic.spot_intro qq4 qq17 0 qq14 11 rfl rfl) _ _ qq32 (Tropic.Step.cost_ub _ _ qq47) qq40 (Tropic.Mag.twoMark qq4 qq13)
                                                  have qq50 := Tropic.Lin.ofZero _ _ true qq9 _ (@Tropic.Lin.rzPlus qq4 qq17 _ (@Tropic.Lin.rscale qq4 qq17 _ _ (@Tropic.spot_intro qq4 qq17 7 _ 11 rfl rfl) qq9 _
                                                    (Tropic.spot_intro qq4 qq17 1 qq9 11 rfl rfl) 1 2 (@Tropic.Op.castRow qq4 2)) _ (@Tropic.Lin.radd qq4 qq17 _ _ (@Tropic.spot_intro qq4 qq17 8 _ 11 rfl rfl) _ _ qq32 _ _
                                                    (@Tropic.spot_intro qq4 qq17 7 _ 11 rfl rfl) (@Tropic.Op.subRow qq4 _ _)))
                                                  have qq51 := Tropic.spot_intro qq4 qq17 8 (Tropic.Op.sub qq4 2 (Scale.v (QS i))) 11 rfl rfl
                                                  have qq52 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 2 (Scale.v (QS i)))) (Tropic.Op.leSub qq4 2 (Scale.v (QS i))) (Scale.two_le (QS i))
                                                  have qq55 := fun (qq49 : ¬Tropic.Promo qq4 true qq9 (Scale.v (QS i))) => have qq53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                    (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq32 qq49) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ qq51 qq52) :);
                                                    (Tropic.Lin.finish qq4 qq17 true qq9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro qq4 qq17 1 qq9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ qq50 _ qq53) 1 (@Tropic.checked qq4 qq17 _ 11 rfl rfl) (Tropic.Step.pos_one qq4) :)
                                                  have qq56 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq55)
                                                  have qq57 := Tropic.Mag.weak _ _ _ _ _ _ qq32 _ _ (Tropic.spot_intro qq4 qq17 1 qq9 11 rfl rfl) (@And.left _ _ (@QS_cmp i)) (Tropic.Step.cmp_link _ qq31 _ _ qq56 qq10)
                                                    (Tropic.Mag.rootMark qq4 qq13)
                                                  have qq58 := Tropic.Mag.plus _ _ _ _ qq19 _ (Tropic.Mag.plus _ _ _ _ qq48 _ qq57)
                                                  have qq59 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq4 qq17 0 qq14 11 rfl rfl) _ qq58 (@Tropic.checked qq4 qq17 _ 11 rfl rfl)
                                                  have qq62 := Tropic.spot_intro qq4 qq17 5 (Q 509999960) 11 rfl rfl
                                                  have qq65 := fun (qq63 : Tropic.Good qq4 false false qq15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq63)
                                                  have qq70 := fun (qq61 : Tropic.Cmp qq4 qq31 qq15 qq9) => have qq66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq17 3 qq15 11 rfl rfl) _ _
                                                    (Tropic.spot_intro qq4 qq17 1 qq9 11 rfl rfl) qq61 qq65 (Tropic.Mag.twoMark qq4 qq13) :); have qq67 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq4 qq17 3 qq15 11 rfl rfl) _
                                                    (Tropic.Mag.plus _ _ _ _ qq19 _ qq66) (@Tropic.checked qq4 qq17 _ 11 rfl rfl) :); have qq68 := (Tropic.Mag.weak _ _ _ _ _ _ qq62 _ _ (Tropic.spot_intro qq4 qq17 1 qq9 11 rfl rfl)
                                                    (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq12) qq67 :); have qq69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq17 1 qq9 11 rfl rfl) _ _ qq62 (@Iff.mp _ _
                                                    (@Iff.refl _) this) qq10 _ qq68 (@Tropic.checked qq4 qq17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ qq69 :)
                                                  have qq71 := Tropic.Mag.weak _ _ _ qq31 _ _ (Tropic.spot_intro qq4 qq17 3 qq15 11 rfl rfl) _ _ qq20 (Tropic.Step.cost_ub _ _ qq70) qq65 (Tropic.Mag.twoMark qq4 qq13)
                                                  have qq75 := @Iff.mp _ (¬Tropic.Cmp qq4 qq13 (Q 509999960) qq9) (@Iff.refl _) this
                                                  have qq76 := Tropic.checked qq4 qq17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
                                                  have qq78 := fun (qq1 : ¬QS i < wave) => have qq22 := (fun (qq21 : ¬Tropic.Cmp qq4 (Scale.v (QS i)) (Scale.v wave) qq9) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq21) :);
                                                    have qq60 := (Tropic.Mag.weak _ _ _ _ _ _ qq20 _ _ (Tropic.spot_intro qq4 qq17 1 qq9 11 rfl rfl) (Classical.byContradiction qq22) (Tropic.Step.cmp_link _ qq31 _ _ qq30 qq10) qq59 :);
                                                    have qq72 := (Tropic.Mag.plus _ _ _ _ qq19 _ (Tropic.Mag.plus _ _ _ _ qq60 _ qq71) :); have qq73 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq4 _ 3 _ 11 rfl rfl) _ qq72
                                                    (@Tropic.checked qq4 qq17 _ 11 rfl rfl) :); have qq74 := (Tropic.Mag.weak _ _ _ _ _ _ qq62 _ _ (Tropic.spot_intro qq4 qq17 1 qq9 11 rfl rfl) (And.right (QS_cmp 509999960))
                                                    (Tropic.Step.cmp_z _ _ _ _ qq12) qq73 :); have qq77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq17 1 qq9 11 rfl rfl) _ _ qq62 qq75 qq10 _ qq74 qq76 :);
                                                    (Tropic.Mag.finish _ _ qq77 :)
                                                  exact Classical.byContradiction qq78)
  have n : 0 ≤ G.res (Q (i+2)) := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     let qq2 := Q (i + 2)
     let qq3 := Scale.res G qq2
     have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
     let qq7 := Tropic.Step.one qq6
     have qq8 := @Nat.le_of_ble_eq_true (Nat.succ 509999960) 510000000 rfl
     let qq9 := Q 509999960
     have qq10 := @Iff.mp _ (¬Tropic.Cmp qq6 qq9 (Q 510000000) qq7) (@Iff.refl _) (Q_gap qq8)
     have qq11 := Tropic.Step.cmp_link qq6 (Scale.v ledgerD) (Q 510000000) qq7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq10)
     let qq12 := qq2 - Scale.R.val qq3
     let qq13 := Tropic.Step.cost qq6 (Scale.v ledgerD)
     have qq14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq15 : (Tropic.Basis qq6) := { base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq12) (Tropic.fork qq6 1 (fun h => qq7) fun h => qq2)) (Tropic.fork qq6 3 (fun h => qq13) (Tropic.fork qq6 4
                                          (fun h => Scale.v ledgerD) fun h => Tropic.Step.cost qq6 (Q 510000000)))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => Q 510000000) (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq2) fun h =>
       qq9)) (Tropic.fork qq6 10 (Tropic.fork qq6 9 (fun h => Tropic.Step.cost qq6 qq9) fun h => 2) (Tropic.fork qq6 11 (fun h => Tropic.Op.sub qq6 2 (Scale.v ledgerD)) fun h => Scale.R.val qq3))) }
     have qq16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq6 qq15 1 qq7 11 rfl rfl)
     have qq17 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 qq9 (Scale.v G)) qq2) _ (Tropic.Mag.negUnit _ _ _ qq16)
     have qq18 := Tropic.spot_intro qq6 qq15 6 (Q 510000000) 11 rfl rfl
     let qq20 := Tropic.Step.two qq6
     have qq21 := Tropic.Mag.ofUnit _ _ qq9 _ (Tropic.Mag.negUnit _ _ _ qq16)
     have qq26 := Tropic.Mag.ofUnit _ _ qq9 _ qq16
     have qq28 := fun (qq19 : Tropic.Cmp qq6 qq20 (Tropic.Step.cost qq6 (Q 510000000)) qq7) => have qq22 := (Tropic.Mag.plus _ _ _ _ qq21 _ (@Tropic.Mag.weak qq6 qq15 qq9 qq20 _ _ (@Tropic.spot_intro qq6 qq15 5 _ 11 rfl rfl) qq7 _
       (Tropic.spot_intro qq6 qq15 1 qq7 11 rfl rfl) qq19 (@Tropic.Step.cmp_link qq6 qq20 _ _ (@Tropic.Step.cost_lb qq6 _) (Tropic.Step.cmp_z _ _ _ _ qq10)) (@Tropic.Mag.twoMark qq6 qq9)) :); have qq23 := (Tropic.Mag.forceMark _ _ _ _ _
       (@Tropic.spot_intro qq6 qq15 5 _ 11 rfl rfl) _ qq22 (@Tropic.checked qq6 qq15 _ 11 rfl rfl) :); have qq24 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq15 5 _ 11 rfl rfl) qq23 :);
       have qq25 := (Tropic.Mag.plus _ _ _ _ qq24 _ (@Tropic.Mag.weak qq6 qq15 qq9 qq20 _ _ qq18 _ _ (@Tropic.spot_intro qq6 qq15 5 _ 11 rfl rfl) (@Tropic.Step.cost_lb qq6 _) (Tropic.Step.cmp_z _ _ _ _ qq10)
       (@Tropic.Mag.twoMark qq6 qq9)) :); have qq27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq15 1 qq7 11 rfl rfl) _ _ qq18 qq10 qq11 _ (Tropic.Mag.plus _ _ _ _ qq26 _ qq25) (@Tropic.checked qq6 qq15 _ 11 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq27 :)
     have qq29 := Tropic.spot_intro qq6 qq15 5 (Tropic.Step.cost qq6 (Q 510000000)) 11 rfl rfl
     have qq30 := Tropic.Step.cmp_link _ qq20 _ _ (Tropic.Step.cost_lb qq6 (Q 510000000)) (Tropic.Step.cmp_z _ _ _ _ qq10)
     have qq31 := Tropic.Mag.twoMark qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 qq9 (Scale.v G)) qq2)
     have qq32 := Tropic.Mag.weak _ _ _ qq20 _ _ qq29 _ _ qq18 (Tropic.Step.cost_ub _ _ qq28) qq30 qq31
     have qq33 := Tropic.spot_intro qq6 qq15 4 (Scale.v ledgerD) 11 rfl rfl
     have qq34 := @Surf.coarse _ _ _ _ _ qqi1 _ _ _ _ (@surf _ _ _ _ _ qqi1 _ _ _ _ h)
     have qq36 := Tropic.Lin.ofZero _ _ true qq7 _ (@Tropic.Lin.rzPlus qq6 qq15 _ (@Tropic.Lin.rscale qq6 qq15 _ _ (@Tropic.spot_intro qq6 qq15 10 _ 11 rfl rfl) qq7 _ (Tropic.spot_intro qq6 qq15 1 qq7 11 rfl rfl) 1 2
       (@Tropic.Op.castRow qq6 2)) _ (@Tropic.Lin.radd qq6 qq15 _ _ (@Tropic.spot_intro qq6 qq15 11 _ 11 rfl rfl) _ _ qq33 _ _ (@Tropic.spot_intro qq6 qq15 10 _ 11 rfl rfl) (@Tropic.Op.subRow qq6 _ _)))
     have qq37 := Tropic.spot_intro qq6 qq15 11 (Tropic.Op.sub qq6 2 (Scale.v ledgerD)) 11 rfl rfl
     have qq38 := @Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 2 (Scale.v ledgerD))) (Tropic.Op.leSub qq6 2 (Scale.v ledgerD)) (Scale.two_le (QS 510000000))
     have qq41 := fun (qq35 : ¬Tropic.Promo qq6 true qq7 (Scale.v ledgerD)) => have qq39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq33 qq35) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq37 qq38) :); (Tropic.Lin.finish qq6 qq15 true qq7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro qq6 qq15 1 qq7 11 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 11 11))))) (Tropic.Lin.plus _ _ _ _ _ qq36 _ qq39) 1 (@Tropic.checked qq6 qq15 _ 11 rfl rfl)
                                                                                                (Tropic.Step.pos_one qq6) :)
     have qq42 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq41)
     have qq43 := Tropic.Mag.weak _ _ _ _ _ _ qq33 _ _ (Tropic.spot_intro qq6 qq15 1 qq7 11 rfl rfl) qq34 (Tropic.Step.cmp_link _ qq20 _ _ qq42 qq11) (@Tropic.Mag.rightMark qq6 _ qq9 _ (@Tropic.Mag.leftMark qq6 _ _ qq2
       (@Tropic.Mag.rootMark qq6 _)))
     have qq47 := fun (qq45 : Tropic.Good qq6 false false qq13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq45)
     have qq55 := fun (qq44 : Tropic.Cmp qq6 qq20 qq13 qq7) => have qq48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq15 3 qq13 11 rfl rfl) _ _ (Tropic.spot_intro qq6 qq15 1 qq7 11 rfl rfl) qq44 qq47
       (Tropic.Mag.twoMark qq6 qq9) :); have qq49 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq6 qq15 3 qq13 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq21 _ qq48) (@Tropic.checked qq6 qq15 _ 11 rfl rfl) :);
       have qq50 := (Tropic.Mag.weak _ _ _ _ _ _ qq18 _ _ (Tropic.spot_intro qq6 qq15 1 qq7 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq10) qq49 :); have qq51 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak qq6 qq15 qq9 qq20 _ _ qq29 _ _ qq18 (Tropic.Step.cost_ub _ _ qq28) qq30 (@Tropic.Mag.twoMark qq6 qq9)) _ qq50 :); have qq52 := (Tropic.Mag.forceMark _ _ _ _ _ qq29 _ (Tropic.Mag.plus _ _ _ _ qq21 _ qq51)
       (@Tropic.checked qq6 qq15 _ 11 rfl rfl) :); have qq53 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq29 qq52) _ (@Tropic.Mag.weak qq6 qq15 qq9 qq20 _ _ qq18 _ _ qq29 (Tropic.Step.cost_lb qq6 (Q 510000000))
       (Tropic.Step.cmp_z _ _ _ _ qq10) (Tropic.Mag.twoMark qq6 qq9)) :); have qq54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq15 1 qq7 11 rfl rfl) _ _ qq18 qq10 qq11 _ (Tropic.Mag.plus _ _ _ _ qq26 _ qq53)
       (@Tropic.checked qq6 qq15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ qq54 :)
     have qq56 := Tropic.Mag.weak _ _ _ qq20 _ _ (Tropic.spot_intro qq6 qq15 3 qq13 11 rfl rfl) _ _ qq33 (Tropic.Step.cost_ub _ _ qq55) qq47 qq31
     have qq57 := Tropic.Mag.plus _ _ _ _ qq17 _ (Tropic.Mag.plus _ _ _ _ qq43 _ qq56)
     have qq58 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq6 qq15 3 qq13 11 rfl rfl) _ qq57 (@Tropic.checked qq6 qq15 _ 11 rfl rfl)
     have qq59 := Tropic.Mag.weak _ _ _ _ _ _ qq18 _ _ (Tropic.spot_intro qq6 qq15 1 qq7 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq10) qq58
     have qq60 := Tropic.Mag.plus _ _ _ _ qq17 _ (Tropic.Mag.plus _ _ _ _ qq32 _ qq59)
     have qq61 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq6 _ 5 _ 11 rfl rfl) _ qq60 (@Tropic.checked qq6 qq15 _ 11 rfl rfl)
     have qq62 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq29 qq61) _ (@Tropic.Mag.weak qq6 qq15 _ qq20 _ _ qq18 _ _ qq29 (Tropic.Step.cost_lb qq6 (Q 510000000)) (Tropic.Step.cmp_z _ _ _ _ qq10) qq31)
     have qq63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ _ _ (@Tropic.Mag.ofOne qq6 _ _ (@Tropic.spot_intro qq6 _ 1 qq7 11 rfl rfl))) _ qq62
     have qq64 := Tropic.checked qq6 qq15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))))) 11 rfl rfl
     have qq65 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq15 1 qq7 11 rfl rfl) _ _ qq18 qq10 qq11 _ qq63 qq64
     let qq67 := Tropic.Step.zero qq6
     have qq69 := fun (qq66 : Tropic.Good qq6 false false qq2) => @Iff.mp (0 < qq2) (¬Tropic.Good qq6 true true qq2) (Tropic.Op.ltNot qq6 qq67 qq2) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq6 qq2 true qq66)
     have qq70 := Tropic.Mag.weak _ _ _ qq20 _ _ (Tropic.spot_intro qq6 qq15 2 qq2 11 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq15 7 _ 11 rfl rfl) (Tropic.Step.cost_lb qq6 qq2) qq69 qq31
     have qq71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq6 qq15 _ qq2 _ (@Tropic.spot_intro qq6 qq15 7 _ 11 rfl rfl) (@Tropic.Mag.rightMark qq6 _ _ qq2 (@Tropic.Mag.rootMark qq6 _))) _ qq70
     have qq72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq15 _ _ qq16) _ qq71
     have qq75 := fun (qq74 : ¬i + 2 < 509999960) => (by omega : False)
     have qq76 := @Iff.mp _ (¬Tropic.Cmp qq6 qq2 qq9 qq7) (@Iff.refl _) (Q_gap (Decidable.byContradiction qq75))
     have qq77 := Tropic.spot_intro qq6 qq15 9 (Tropic.Step.cost qq6 qq9) 11 rfl rfl
     have qq78 := Tropic.Mag.rootMark qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 qq9 (Scale.v G)) qq2)
     have qq79 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq78)
     have qq82 := fun (qq80 : Tropic.Good qq6 false false qq9) => @Iff.mp (0 < qq9) (¬Tropic.Good qq6 true true qq9) (Tropic.Op.ltNot qq6 qq67 qq9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq6 qq9 true qq80)
     have qq83 := Tropic.Mag.weak _ _ _ qq20 _ _ (Tropic.spot_intro qq6 qq15 8 qq9 11 rfl rfl) _ _ qq77 (Tropic.Step.cost_lb qq6 qq9) qq82 qq31
     have qq84 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq77 qq79) _ qq83
     have qq85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq15 _ _ qq16) _ qq84
     have qq86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq15 1 qq7 11 rfl rfl) _ _ (Tropic.spot_intro qq6 qq15 8 qq9 11 rfl rfl) qq76 qq11 _ qq85 (@Tropic.checked qq6 qq15 _ 11 rfl rfl)
     have qq88 := fun (qq4 : ¬Tropic.Cmp qq6 (Scale.v G) qq2 qq7) => have qq73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq15 1 qq7 11 rfl rfl) _ _ (Tropic.spot_intro qq6 qq15 2 qq2 11 rfl rfl) qq4 qq11 _ qq72
       (@Tropic.checked qq6 qq15 _ 11 rfl rfl) :); have qq87 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq65 qq73) qq86 :); (Tropic.Mag.finish _ _ qq87 :)
     have qq89 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq2) (Classical.byContradiction qq88)
     have qq90 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) qq7 qq12) (@Iff.refl _) qq89
     have qq92 := Tropic.spot_intro qq6 qq15 12 (Scale.R.val qq3) 11 rfl rfl
     have qq102 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro qq6 qq15 1 qq7 11 rfl rfl) _ _ (Tropic.spot_intro qq6 qq15 2 qq2 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) qq11
     have qq104 := Tropic.checked qq6 qq15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
     have qq106 := fun (qq1 : ¬0 ≤ qq3) => have qq94 := (fun (qq93 : Tropic.Good qq6 true false (Scale.R.val qq3)) => qq1 (@Iff.mpr _ _ (@RTrop.le G _ qq3) qq93) :); have qq95 := (Tropic.Lin.ofGood _ _ true qq2 true _ _ qq92
       (Tropic.Step.sign_cover _ _ qq94) :); have qq100 := (fun (qq91 : ¬Tropic.Promo qq6 true qq2 qq12) => have qq96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq15 0 qq12 11 rfl rfl) qq91 :);
       have qq97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))) qq95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) qq96 :); have qq98 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero qq6 qq15 _ qq2 _ (@Tropic.Lin.radd qq6 qq15 qq12 _ (@Tropic.spot_intro qq6 qq15 0 qq12 11 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq15 12 _ 11 rfl rfl) qq2 _ (Tropic.spot_intro qq6 qq15 2 qq2 11 rfl rfl)
       (@Tropic.Op.subRow qq6 qq2 _))) _ qq97 :); (Tropic.Lin.finish qq6 qq15 true qq2 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro qq6 qq15 2 qq2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 0))))) qq98 0 (@Tropic.checked qq6 qq15 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq6 qq67 qq2) (@And.left _ _ (@Q_large _))) :) :); have qq101 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq100) :);
       have qq103 := (Tropic.Mag.weak _ _ _ qq20 _ _ (Tropic.spot_intro qq6 qq15 2 qq2 11 rfl rfl) _ _ (Tropic.spot_intro qq6 qq15 0 qq12 11 rfl rfl) qq101 qq69 (Tropic.Mag.twoMark qq6 (Scale.v G)) :);
       have qq105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq15 0 qq12 11 rfl rfl) _ _ (Tropic.spot_intro qq6 qq15 1 qq7 11 rfl rfl) qq90 (Tropic.Step.cmp_link _ qq20 _ _ qq101 qq69) _
       (Tropic.Mag.plus _ _ _ _ qq102 _ qq103) qq104 :); (Tropic.Mag.finish _ _ qq105 :)
     exact Classical.byContradiction qq106)
  have z : 0 ≤ ex (reset X a) (reset X ∅) (G.res (Q (i+2))) := ex_nn (lx := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_reset I) (legal_auto V I)) (legal_auto A I)) (l I)) (legal_auto a I))
    (ly := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_reset I) (legal_auto V I)) (legal_auto A I)) (l I)) (legal_auto ∅ I)) _
  rw [reset_empty] at z ⊢
  unfold reset at z ⊢
  split at z
  · rename_i w; rw [if_pos w]
    have d := ex_down (lx := by exact fun I => plot_fun fun J r x a => legal_auto 0 J) (ly := by exact fun I => plot_fun fun J r x a => legal_auto 0 J) (X:=fun _ : Sea A => (0:V.Flag)) (Y:=fun _ => 0) n
    rw [ex_zero,d2_self] at d
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     have qq2 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
     have qq3 := @instHFiniteProdObj _ _ qq2 (instHFiniteHFin extent)
     have qq4 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qqi1)
     have qq5 := @instHFiniteOfTestable _ (@instTestableOfAir _ qq4)
     have qq6 := @instHFiniteArr _ _ qq5 (@instHFiniteFixedOfFinite _ Bool.instFinite)
     have qq7 := @instHFiniteArr _ _ qq3 qq6
     have qq8 := @tape_nonempty A Reed
     let qq9 := ex (κ := κ) (C := C) (V := V) (I := Sea A) (fun (x : NSA.Obj.El (Sea A)) => OfNat.ofNat (nat_lit 0)) (fun (x : NSA.Obj.El (Sea A)) => OfNat.ofNat (nat_lit 0)) (Scale.res G (Q (i + OfNat.ofNat (nat_lit 2))))
     have qq11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq11 }
     let qq13 := Tropic.Step.one qq12
     let qq14 := Scale.R.val qq9
     let qq15 := qq14 / Scale.R.val (dim V)
     have qq17 := Tropic.Op.ltNot qq12 (Tropic.Step.zero qq12) (Q i)
     have qq19 := fun (qq16 : Tropic.Good qq12 false false (Q i)) => @Iff.mp (0 < Q i) (¬Tropic.Good qq12 true true (Q i)) qq17 (And.left (Q_large i)) (Tropic.Step.of_zero qq12 (Q i) true qq16)
     have qq20 := Tropic.Step.cmp_link qq12 (Scale.v (QS i)) (Q i) qq13 (@And.right _ _ (@QS_cmp i)) qq19
     have qq21 := @Iff.mp _ (Tropic.Good qq12 true false qq14) (@RTrop.le G 0 qq9) z
     have qq22 := @Iff.mp _ (Tropic.Good qq12 true true qq14) (@RTrop.le G _ _) d
     have qq23 := Tropic.Step.prod_left qq12 qq14 (Tropic.Op.inv qq12 (Scale.R.val (dim V))) qq15 (Tropic.Op.divRow qq12 qq14 (Scale.R.val (dim V))) (Tropic.Step.sign_zero _ _ qq21 qq22)
     have qq24 := fun (qq10 : Tropic.Cmp qq12 (Scale.v (QS i)) qq13 qq15) => Tropic.Step.cmp_link _ _ _ _ qq10 qq20 qq23
     have qq25 := Iff.refl (¬Grow (Scale.v (QS i)) 1 (Scale.R.val (qq9 / dim V)))
     have qq26 := @Iff.mpr _ (¬Tropic.Cmp qq12 (Scale.v (QS i)) qq13 qq15) qq25 qq24
     have qq27 := fun (qq1 : ¬Small (QS i) (dim V) qq9) => qq1 qq26
     exact Classical.byContradiction qq27)
  rename_i w; rw [if_neg w]
  have d := ex_tri (lx := by exact fun I => Plot.app (l I) (legal_auto a I)) (ly := by exact fun I => Plot.app (l I) (legal_auto ∅ I)) (lz := by exact fun I => plot_fun fun J r x a => legal_auto 0 J) (X a) (X ∅) (fun _ => 0) (G.res (Q
    (i+2))) 0
  rw [add_zero,ex_zero] at d
  have e := ex_down (lx := by exact fun I => Plot.app (l I) (legal_auto a I)) (ly := by exact fun I => Plot.app (l I) (legal_auto ∅ I)) (X:=X a) (Y:=X ∅) (half_le_self n)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1
   have qq2 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
   have qq3 := @instHFiniteProdObj _ _ qq2 (instHFiniteHFin extent)
   have qq4 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qqi1)
   have qq5 := @instHFiniteOfTestable _ (@instTestableOfAir _ qq4)
   have qq6 := @instHFiniteArr _ _ qq5 (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have qq7 := @instHFiniteArr _ _ qq3 qq6
   have qq8 := @tape_nonempty A Reed
   let qq9 := Scale.res G (Q (i + 2))
   let qq10 := ex (X a) (fun x => 0) qq9
   have qq12 := fun (qq11 : ¬i ≤ 509999990) => (by omega : False)
   have qq13 := @Surf.tail _ _ _ _ _ qqi1 _ _ _ _ (@surf _ _ _ _ _ qqi1 _ _ _ _ h) _ _ (Decidable.byContradiction qq12) small
   have qq14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq15 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq14 }
   let qq16 := Scale.v (QS i)
   let qq17 := Tropic.Step.one qq15
   let qq18 := X ∅
   have qq19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq20 := Scale.R.val (ex (X a) qq18 (qq9 / 2)) / Scale.R.val m
   have qq21 := @Iff.mp _ (¬Tropic.Cmp qq15 qq16 qq17 qq20) (@Iff.refl _) qq13
   let qq23 := Scale.R.val qq10
   have qq24 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
   have qq25 := @Scale.instSmallProdObj _ _ _ qq24 instSmallRootSheet
   have qq26 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
   have qq27 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qqi1) (@instAirOfSmallRoot _ qq26)
   have qq28 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq25 qq27)
   have qq29 := @instHFiniteOfTestable _ qq28
   let qq30 := Scale.R.val (ex (X a) qq18 (qq9 / 2))
   let qq31 := Scale.v pebble
   let qq32 := Tropic.Step.cost qq15 qq31
   let qq33 := Scale.R.val (dim V)
   let qq34 := Tropic.Op.inv qq15 qq33
   let qq35 := qq23 / qq33
   let qq36 := Tropic.Op.inv qq15 (Scale.R.val m)
   let qq37 := qq33 / Scale.R.val m
   let qq38 := ex (X a) qq18 qq9
   let qq39 := Scale.R.val qq38
   let qq40 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) qq39
   let qq41 := Scale.R.val (d2 qq18 fun x => 0)
   let qq42 := 2 * qq38
   let qq43 := 2 * d2 qq18 fun x => 0
   let qq44 := Tropic.Op.sub qq15 qq23 (Scale.R.val qq42 + Scale.R.val qq43)
   let qq45 := Tropic.Op.sub qq15 qq39 qq30
   let qq46 := Scale.v wave
   let qq47 := Tropic.Step.cost qq15 qq46
   let qq48 := Tropic.Op.sub qq15 2 qq31
   let qq49 := @Tropic.Basis.mk qq15 27 (@Tropic.fork qq15 10 (Tropic.fork qq15 4 (Tropic.fork qq15 1 (Tropic.fork qq15 0 (fun h => qq32) fun h => qq17) (Tropic.fork qq15 2 (fun h => qq31) (Tropic.fork qq15 3 (fun h => qq20) fun h =>
     qq33))) (Tropic.fork qq15 7 (Tropic.fork qq15 5 (fun h => qq34) (Tropic.fork qq15 6 (fun h => qq23) fun h => qq35)) (Tropic.fork qq15 8 (fun h => qq36) (Tropic.fork qq15 9 (fun h => qq37) fun h => qq30)))) (@Tropic.fork qq15 16
     (@Tropic.fork qq15 13 (@Tropic.fork qq15 11 (fun h => qq40) (@Tropic.fork qq15 12 (fun h => qq39) (fun (x81 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) qq41)))
     (Tropic.fork qq15 14 (fun h => qq41) (Tropic.fork qq15 15 (fun h => Scale.R.val qq42 + Scale.R.val qq43) fun h => qq44))) (Tropic.fork qq15 19 (Tropic.fork qq15 17 (fun h => qq45) (Tropic.fork qq15 18 (fun h => qq41 / qq33) fun h =>
     qq46)) (Tropic.fork qq15 20 (fun h => qq47) (Tropic.fork qq15 21 (fun h => 2) fun h => qq48)))))
   have qq50 := Tropic.Op.scaleMul qq15 2 qq39 qq40 1 2 rfl (Tropic.Op.castRow qq15 2)
   have qq51 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq15 qq49 11 qq40 27 rfl rfl) _ _ (Tropic.spot_intro qq15 qq49 12 qq39 27 rfl rfl) _ _ qq50
   have qq52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq51) _ (@Tropic.Lin.rzNeg qq15 qq49 _ (@Tropic.Lin.rscale qq15 qq49 _ _ (@Tropic.spot_intro qq15 qq49 13 _ 27 rfl rfl) qq41 _
     (@Tropic.spot_intro qq15 qq49 14 qq41 27 rfl rfl) 1 2 (@Tropic.Op.scaleMul qq15 _ qq41 _ 1 2 rfl (Tropic.Op.castRow qq15 2))))
   have qq53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq15 qq49 qq44 _ (@Tropic.spot_intro qq15 qq49 16 qq44 27 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq49 15 _ 27 rfl rfl) qq23 _ (@Tropic.spot_intro qq15 qq49 6 qq23 27 rfl rfl)
     (@Tropic.Op.subRow qq15 qq23 _)) _ (@Tropic.Lin.rzTimes qq15 qq49 _ (@Tropic.Lin.radd qq15 qq49 qq45 _ (@Tropic.spot_intro qq15 qq49 17 qq45 27 rfl rfl) qq30 _ (@Tropic.spot_intro qq15 qq49 10 qq30 27 rfl rfl) qq39 _
     (Tropic.spot_intro qq15 qq49 12 qq39 27 rfl rfl) (@Tropic.Op.subRow qq15 qq39 qq30)) 2)
   have qq54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq15 qq49 qq40 _ (Tropic.spot_intro qq15 qq49 11 qq40 27 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq49 13 _ 27 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq49 15 _ 27 rfl rfl) rfl) _ qq53
   have qq55 := Tropic.Lin.ofZero _ _ true qq23 _ (Tropic.Lin.rzPlus _ _ _ qq52 _ qq54)
   let qq61 := Q 5
   let qq62 := Tropic.Step.zero qq15
   have qq64 := fun (qq60 : Tropic.Good qq15 false false qq61) => @Iff.mp (0 < qq61) (¬Tropic.Good qq15 true true qq61) (Tropic.Op.ltNot qq15 qq62 qq61) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq15 qq61 true qq60)
   have qq65 := Tropic.Step.cmp_link qq15 qq31 qq61 qq17 (@And.right _ _ (@QS_cmp _)) qq64
   let qq69 := Tropic.Step.two qq15
   have qq72 := Iff.mp (@RTrop.lt G 0 (dim V)) (@pos _ _ _ _ _ qqi1 _ _ _ _ h)
   have qq74 := fun (qq71 : Tropic.Good qq15 false false qq34) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq33) (¬Tropic.Good qq15 true true qq33) (Tropic.Op.ltNot qq15 qq62 qq33) qq72 (@Iff.mp _ _
     (@Tropic.Step.inv_good qq15 qq33 qq34 rfl _ _) (@Tropic.Step.of_zero qq15 qq34 _ qq71))
   let qq78 := Tropic.Mag.join qq15 qq46 qq16
   have qq79 := Tropic.Mag.rightMark qq15 qq78 qq46 qq16 (Tropic.Mag.rootMark qq15 qq78)
   have qq86 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq15 qq49 1 qq17 27 rfl rfl)
   have qq87 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq15 qq78)
   have qq88 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro qq15 qq49 20 qq47 27 rfl rfl) qq87
   have qq89 := @Iff.mp _ (¬Tropic.Cmp qq15 qq16 qq46 qq17) (@Iff.refl _) q'
   have qq90 := Tropic.Mag.weak qq15 qq49 qq78 qq69 qq46 (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.spot_intro qq15 qq49 19 qq46 27 rfl rfl) qq47 (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.spot_intro qq15 qq49 20 qq47 27 rfl rfl)
     (Tropic.Step.cost_lb qq15 qq46) (Tropic.Step.cmp_z _ _ _ _ qq89) (Tropic.Mag.twoMark qq15 qq78)
   have qq91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq78 _ qq86) _ (Tropic.Mag.plus _ _ _ _ qq88 _ qq90)
   have qq92 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq15 qq49 1 qq17 27 rfl rfl) _ _ (Tropic.spot_intro qq15 qq49 19 qq46 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q') qq65 _ qq91 (@Tropic.checked qq15 qq49 _ 27 rfl rfl)
   have qq97 := @Iff.mp (Scale.R.val (ex (X a) (fun x => 0) qq9) ≤ Scale.R.val (qq42 + qq43)) (Tropic.Good qq15 true true qq44) (@Tropic.Op.leSub qq15 qq23 _) (@Iff.mp _ _ (@RTrop.le G _ _) d)
   have qq98 := Tropic.Lin.ofGood _ _ _ qq23 _ _ _ (Tropic.spot_intro qq15 qq49 16 qq44 27 rfl rfl) qq97
   have qq101 := @Iff.mp _ (Tropic.Good qq15 true true qq45) (Tropic.Op.leSub qq15 qq39 qq30) (@Iff.mp _ _ (@RTrop.le G qq38 _) e)
   have qq102 := Tropic.Lin.ofGood _ _ _ qq23 _ _ _ (Tropic.spot_intro qq15 qq49 17 qq45 27 rfl rfl) qq101
   have qq103 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) qq102 2
   have qq107 := @Iff.mp _ (Tropic.Good qq15 true false qq23) (@RTrop.le G 0 qq10) z
   have qq117 := fun (qq115 : ¬Tropic.Cmp qq15 qq31 qq17 qq37) => @Iff.mp _ (¬¬Grow qq31 1 (Scale.R.val (dim V / m))) (Iff.refl (¬Small pebble m (dim V))) (@heavy _ _ _ _ _ qqi1 _ _ _ _ h) (@Iff.mpr _ _ (@Iff.refl _) qq115)
   have qq120 := fun (qq114 : Tropic.Good qq15 false false qq36) => have qq118 := (Tropic.Step.prod_right _ qq33 _ qq37 (Tropic.Op.divRow qq15 qq33 (Scale.R.val m)) qq114 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq117) qq65 qq118 :)
   have qq123 := Tropic.Step.inv_good qq15 qq33 qq34 rfl true true
   have qq124 := Tropic.Step.inv_good qq15 qq33 qq34 rfl false false
   have qq127 := fun (qq122 : Tropic.Good qq15 false false qq33) => have qq125 := (Tropic.Step.of_zero _ _ true (Iff.mpr qq124 qq122) :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq33) (¬Tropic.Good qq15 true true qq33) (Tropic.Op.ltNot qq15 qq62 qq33) qq72 (Iff.mp qq123 qq125) :)
   have qq128 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq15 qq49 4 qq33 27 rfl rfl) _ _ (Tropic.spot_intro qq15 qq49 5 qq34 27 rfl rfl) rfl qq127
   have qq129 := Tropic.Mag.ofUnit _ _ qq16 _ (Tropic.Mag.negUnit _ _ _ qq128)
   have qq130 := Tropic.Mag.ofUnit _ _ qq16 _ qq86
   have qq132 := Tropic.Mag.ofUnit _ _ qq16 _ (Tropic.Mag.negUnit _ _ _ qq86)
   have qq136 := fun (qq134 : Tropic.Good qq15 false false qq32) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq134)
   have qq148 := Tropic.Lin.ofZero _ _ true qq17 _ (@Tropic.Lin.rzPlus qq15 qq49 _ (@Tropic.Lin.rscale qq15 qq49 _ _ (@Tropic.spot_intro qq15 qq49 21 _ 27 rfl rfl) qq17 _ (Tropic.spot_intro qq15 qq49 1 qq17 27 rfl rfl) 1 2
     (Tropic.Op.castRow qq15 2)) _ (@Tropic.Lin.radd qq15 qq49 qq48 _ (@Tropic.spot_intro qq15 qq49 22 qq48 27 rfl rfl) qq31 _ (Tropic.spot_intro qq15 qq49 2 qq31 27 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq49 21 _ 27 rfl rfl)
     (@Tropic.Op.subRow qq15 _ qq31)))
   have qq150 := @Iff.mp _ (Tropic.Good qq15 true true qq48) (Tropic.Op.leSub qq15 2 qq31) (Scale.two_le (QS 5))
   have qq151 := Tropic.Lin.ofGood _ _ _ qq17 _ _ _ (Tropic.spot_intro qq15 qq49 22 qq48 27 rfl rfl) qq150
   have qq154 := fun (qq147 : ¬Tropic.Promo qq15 true qq17 qq31) => have qq149 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq15 qq49 2 qq31 27 rfl rfl) qq147 :); have qq152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 2))) qq149 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))) qq151 :);
     (Tropic.Lin.finish qq15 qq49 true qq17 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro qq15 qq49 1 qq17 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 27 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 27 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))))) (Tropic.Lin.plus _ _ _ _ _ qq148 _ qq152) 1
        (@Tropic.checked qq15 qq49 _ 27 rfl rfl) (Tropic.Step.pos_one qq15) :)
   have qq155 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq154)
   have qq156 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq15 qq49 2 qq31 27 rfl rfl) _ _ (Tropic.spot_intro qq15 qq49 1 qq17 27 rfl rfl) q (Tropic.Step.cmp_link _ qq69 _ _ qq155 qq65) (Tropic.Mag.rootMark qq15 qq16)
   have qq163 := fun (qq1 : ¬Small (QS i) (dim V) qq10) => have qq59 := (fun (qq58 : ¬Tropic.Cmp qq15 qq16 qq17 qq35) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq58) :); have qq68 := (fun (qq57 : Tropic.Good qq15 false false qq23) =>
     have qq66 := (Tropic.Step.prod_left qq15 qq23 qq34 qq35 (Tropic.Op.divRow qq15 qq23 qq33) qq57 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq59) qq65 qq66 :) :); have qq76 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq59) qq65 :); have qq77 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq15 qq49 6 qq23 27 rfl rfl) _ _ (Tropic.spot_intro qq15 qq49 5 qq34 27 rfl rfl) _ _ (Tropic.spot_intro qq15 qq49 7 qq35 27 rfl rfl)
     (Tropic.Op.divRow qq15 qq23 qq33) qq76 :); have qq80 := (Tropic.Mag.weak qq15 qq49 qq78 qq16 qq17 (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro qq15 qq49 1 qq17 27 rfl rfl) qq35 (Tropic.Pack.spot (Nat.pow 27 7))
     (Tropic.spot_intro qq15 qq49 7 qq35 27 rfl rfl) (Classical.byContradiction qq59) qq65 qq79 :); have qq81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq78 _ qq77) _ qq80 :); have qq94 := (fun
     (qq56 : Tropic.Promo qq15 true qq23 qq41) => have qq70 := (Tropic.Step.cmp_link _ qq69 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq56) qq68 :); have qq75 := (Tropic.Step.prod_nz _ qq41 _ (qq41 / qq33)
     (Tropic.Op.divRow qq15 qq41 qq33) qq70 qq74 :); have qq82 := (Tropic.Mag.ofUnit _ _ qq78 _ (@Tropic.Mag.negUnit qq15 qq49 _ (@Tropic.Mag.ofMul qq15 qq49 qq41 _ (Tropic.spot_intro qq15 qq49 14 qq41 27 rfl rfl) qq34 _
     (Tropic.spot_intro qq15 qq49 5 qq34 27 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq49 18 _ 27 rfl rfl) (Tropic.Op.divRow qq15 qq41 qq33) qq75)) :); have qq83 := (Tropic.Mag.weak _ _ _ qq69 _ _
     (Tropic.spot_intro qq15 qq49 6 qq23 27 rfl rfl) _ _ (Tropic.spot_intro qq15 qq49 14 qq41 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq56) qq68 (Tropic.Mag.twoMark qq15 qq78) :); have qq84 := (Tropic.Mag.plus _ _ _ _ qq81 _
     (Tropic.Mag.plus _ _ _ _ qq82 _ qq83) :); have qq85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq15 qq49 18 _ 27 rfl rfl) _ _ (Tropic.spot_intro qq15 qq49 1 qq17 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@error G κ C V A qqi1 X f m s h)) qq75 _ qq84 (@Tropic.checked qq15 qq49 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq85 qq92) :) :); have qq95 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq15 qq49 14 qq41 27 rfl rfl) qq94 :); have qq96 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) qq95 2 :); have qq110 := (fun (qq106 : Tropic.Good qq15 true true qq23) =>
     have qq108 := (Tropic.Step.prod_left qq15 qq23 qq34 qq35 (Tropic.Op.divRow qq15 qq23 qq33) (Tropic.Step.sign_zero _ _ qq107 qq106) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq59) qq65 qq108 :) :); have qq112 := (fun
     (qq22 : ¬Tropic.Promo qq15 true qq23 qq30) => have qq99 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq15 qq49 10 qq30 27 rfl rfl) qq22 :); have qq100 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 10))) qq99 2 :); have qq104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) qq98 _ (Tropic.Lin.plus _ _ _ _ _ qq100 _ qq103) :); have qq105 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ qq55 _ qq96) _ qq104 :); (Tropic.Lin.finish qq15 qq49 true qq23 true (Tropic.Pack.spot (Nat.pow 27 6)) (@Tropic.spot_intro qq15 _ 6 qq23 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 12)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 14)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
     (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) 2))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 10))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) 2)))) qq105 0 (@Tropic.checked qq15 qq49 _ 27 rfl rfl) qq110 :) :); have qq113 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction qq112) :); have qq121 := (Tropic.Step.prod_nz qq15 qq30 qq36 qq20 (Tropic.Op.divRow qq15 qq30 (Scale.R.val m)) (Tropic.Step.cmp_link _ qq69 _ _ qq113 qq68) qq120 :); have qq131 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ qq130 _ qq129) _ (@Tropic.Mag.plus qq15 qq49 qq16 _ (@Tropic.Mag.ofUnit qq15 qq49 qq16 _ qq77) _ (@Tropic.Mag.weak qq15 qq49 qq16 qq16 qq17 _ (Tropic.spot_intro qq15 qq49 1 qq17 27 rfl rfl) qq35 _
     (Tropic.spot_intro qq15 qq49 7 qq35 27 rfl rfl) (Classical.byContradiction qq59) qq65 (@Tropic.Mag.rootMark qq15 qq16))) :); have qq141 := (Tropic.Mag.ofUnit _ _ qq16 _ (@Tropic.Mag.negUnit qq15 qq49 _
     (@Tropic.Mag.ofMul qq15 qq49 qq30 _ (Tropic.spot_intro qq15 qq49 10 qq30 27 rfl rfl) qq36 _ (@Tropic.spot_intro qq15 qq49 8 qq36 27 rfl rfl) qq20 _ (Tropic.spot_intro qq15 qq49 3 qq20 27 rfl rfl) (Tropic.Op.divRow qq15 qq30
     (Scale.R.val m)) qq121)) :); have qq142 := (Tropic.Mag.weak _ _ _ qq69 _ _ (Tropic.spot_intro qq15 qq49 6 qq23 27 rfl rfl) _ _ (Tropic.spot_intro qq15 qq49 10 qq30 27 rfl rfl) qq113 qq68 (Tropic.Mag.twoMark qq15 qq16) :);
     have qq145 := (fun (qq133 : Tropic.Cmp qq15 qq69 qq32 qq17) => have qq137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq15 qq49 0 qq32 27 rfl rfl) _ _ (Tropic.spot_intro qq15 qq49 1 qq17 27 rfl rfl) qq133 qq136
     (Tropic.Mag.twoMark qq15 qq16) :); have qq138 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq15 qq49 0 qq32 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq132 _ qq137) (@Tropic.checked qq15 qq49 _ 27 rfl rfl) :);
     have qq139 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq15 qq49 1 qq17 27 rfl rfl) _ _ (Tropic.spot_intro qq15 qq49 9 qq37 27 rfl rfl) (Classical.byContradiction qq117) qq65 qq138 :); have qq140 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit qq15 qq49 qq16 _ (@Tropic.Mag.ofMul qq15 qq49 qq33 _ (Tropic.spot_intro qq15 qq49 4 qq33 27 rfl rfl) qq36 _ (@Tropic.spot_intro qq15 qq49 8 qq36 27 rfl rfl) qq37 _ (Tropic.spot_intro qq15 qq49 9 qq37 27 rfl rfl)
     (Tropic.Op.divRow qq15 qq33 (Scale.R.val m)) (@Tropic.Step.cmp_link qq15 qq31 qq17 qq37 (Classical.byContradiction qq117) qq65))) _ qq139 :); have qq143 := (Tropic.Mag.plus _ _ _ _ qq140 _ (Tropic.Mag.plus _ _ _ _ qq141 _ qq142) :);
     have qq144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq15 qq49 3 qq20 27 rfl rfl) _ _ (Tropic.spot_intro qq15 qq49 1 qq17 27 rfl rfl) qq21 qq121 _ (Tropic.Mag.plus _ _ _ _ qq131 _ qq143)
     (@Tropic.checked qq15 qq49 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ qq144 :) :); have qq146 := (Tropic.Mag.weak _ _ _ qq69 _ _ (Tropic.spot_intro qq15 qq49 0 qq32 27 rfl rfl) _ _ (Tropic.spot_intro qq15 qq49 2 qq31 27 rfl rfl)
     (Tropic.Step.cost_ub _ _ qq145) qq136 (Tropic.Mag.twoMark qq15 qq16) :); have qq157 := (Tropic.Mag.plus _ _ _ _ qq132 _ (Tropic.Mag.plus _ _ _ _ qq146 _ qq156) :); have qq158 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro qq15 qq49 0 qq32 27 rfl rfl) _ qq157 (@Tropic.checked qq15 qq49 _ 27 rfl rfl) :); have qq159 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq15 qq49 1 qq17 27 rfl rfl) _ _
     (Tropic.spot_intro qq15 qq49 9 qq37 27 rfl rfl) (Classical.byContradiction qq117) qq65 qq158 :); have qq160 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq15 qq49 qq16 _ (@Tropic.Mag.ofMul qq15 qq49 qq33 _
     (Tropic.spot_intro qq15 qq49 4 qq33 27 rfl rfl) qq36 _ (@Tropic.spot_intro qq15 qq49 8 qq36 27 rfl rfl) qq37 _ (@Tropic.spot_intro qq15 qq49 9 qq37 27 rfl rfl) (Tropic.Op.divRow qq15 qq33 (Scale.R.val m))
     (@Tropic.Step.cmp_link qq15 qq31 qq17 qq37 (Classical.byContradiction qq117) qq65))) _ qq159 :); have qq161 := (Tropic.Mag.plus _ _ _ _ qq160 _ (Tropic.Mag.plus _ _ _ _ qq141 _ qq142) :); have qq162 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) qq21 qq121 _ (Tropic.Mag.plus _ _ _ _ qq131 _ qq161) (@Tropic.checked qq15 qq49 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ qq162 :)
   exact Classical.byContradiction qq163)

theorem gate (a g) (u : g ∈ f) (w : Pure g a) :
    Small locTier V.dim (cost (reset X a) (align g)) := by
  unfold reset; split
  · simp [cost]; (set_option backward.isDefEq.respectTransparency false in
                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                  have q4 := Tropic.Op.divRow q3 (Tropic.Step.zero q3) (Scale.R.val (dim V))
                  have q5 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (dim V))) _ _ q4 (Tropic.Op.zeroRow q3)
                  have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 3 (@Tropic.fork q3 0 (fun (x21 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (dim V)))
                    (fun h => Tropic.Op.inv q3 (Scale.R.val (dim V))))) 0 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (dim V))) 3 rfl rfl
                  have q7 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 3 (@Tropic.fork q3 0 (fun (x21 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (dim V)))
                    (fun h => Tropic.Op.inv q3 (Scale.R.val (dim V))))) 1 (Tropic.Op.inv q3 (Scale.R.val (dim V))) 3 rfl rfl
                  have q8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ q5)
                  have q9 := Tropic.Lin.ofZero _ _ false (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (dim V))) _ q8
                  let q11 := Tropic.Step.one q3
                  let q14 := Q 509999900
                  have q16 := fun (q13 : Tropic.Good q3 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q3 true true q14) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q14 true q13)
                  have q17 := Tropic.Step.cmp_link q3 (Scale.v locTier) q14 q11 (@And.right _ _ (@QS_cmp _)) q16
                  have q20 := fun (q1 : ¬Small locTier (dim V) 0) => have q12 := (fun (q10 : @Not (@Tropic.Cmp q3 (Scale.v locTier) q11 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
                    (Scale.R.val (dim V))))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) q17 :);
                    (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 3 rfl rfl) _ q9 0 (@Tropic.checked q3 _ _ 3 rfl rfl) q18 :)
                  exact Classical.byContradiction q20)
  unfold locTier; (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 _
                   have q2 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                   have q3 := @Scale.instSmallProdObj _ _ _ q2 instSmallRootSheet
                   have q4 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                   have q5 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q4)
                   have q6 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q3 q5)
                   have q7 := @tape_nonempty A Reed
                   have q8 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 509999930 rfl
                   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                   let q11 := Tropic.Step.one q10
                   have q12 := @Iff.mp _ (¬Tropic.Cmp q10 (Q 509999900) (Q 509999930) q11) (@Iff.refl _) (Q_gap q8)
                   have q13 := Tropic.Step.cmp_link q10 (Scale.v beach) (Q 509999930) q11 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
                   let q14 := Scale.v (QS 509999900)
                   let q15 := Tropic.Step.cost q10 q14
                   let q16 := Tropic.Step.cost q10 (Scale.v pebble)
                   let q17 := Scale.R.val (cost (X a) (align g))
                   let q18 := Scale.R.val (dim V)
                   let q19 := Tropic.Op.inv q10 (Scale.R.val m)
                   let q20 := q18 / Scale.R.val m
                   have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   let q22 : (Tropic.Basis q10) := { base := 19, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q15) fun h => q11) (Tropic.fork q10 2 (fun h => q14) fun h => q16))
                                                       (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v pebble) fun h => Q 509999930) (Tropic.fork q10 6 (fun h => q17 / Scale.R.val m) (Tropic.fork q10 7 (fun h => q18) fun h =>
                                                       Tropic.Op.inv q10 q18)))) (Tropic.fork q10 12 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q17) fun h => q17 / q18) (Tropic.fork q10 11 (fun h => q19) fun h => q20))
                     (Tropic.fork q10 14 (Tropic.fork q10 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q10 (Q 509999900)) (Tropic.fork q10 15 (fun h => 2) (Tropic.fork q10 16 (fun h => Tropic.Op.sub q10 2 q14) fun h =>
                     Tropic.Op.sub q10 2 (Scale.v pebble))))) }
                   have q23 := Tropic.spot_intro q10 q22 5 (Q 509999930) 19 rfl rfl
                   let q24 := Tropic.Mag.join q10 (Q 509999900) (Scale.v beach)
                   let q25 := Tropic.Mag.join q10 q24 (Q 5)
                   have q26 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q10 q25)
                   have q27 := Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) (And.right (QS_cmp 509999930)) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rightMark _ _ _ _ q26)
                   have q28 := Tropic.checked q10 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) 19 rfl rfl
                   have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) _ _ q23 q12 q13 _ q27 q28
                   have q30 := Tropic.spot_intro q10 q22 6 (q17 / Scale.R.val m) 19 rfl rfl
                   have q39 := fun (q37 : ¬Tropic.Cmp q10 (Scale.v pebble) q11 q20) => @Iff.mp _ (¬¬Grow (Scale.v pebble) 1 (Scale.R.val (dim V / m))) (Iff.refl (¬Small pebble m (dim V))) (@heavy _ _ _ _ _ qi1 _ _ _ _ h) (@Iff.mpr _ _
                     (@Iff.refl _) q37)
                   have q42 := fun (q36 : Tropic.Good q10 false false q19) => have q40 := (Tropic.Step.prod_right _ q18 _ q20 (Tropic.Op.divRow q10 q18 (Scale.R.val m)) q36 :);
                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q13 q40 :)
                   have q44 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl)
                   have q45 := Tropic.spot_intro q10 q22 8 (Tropic.Op.inv q10 q18) 19 rfl rfl
                   have q49 := fun (q46 : Tropic.Good q10 false false q18) => have q47 := (Tropic.Step.prod_left q10 q18 q19 q20 (Tropic.Op.divRow q10 q18 (Scale.R.val m)) q46 :);
                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q13 q47 :)
                   have q50 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q22 7 q18 19 rfl rfl) _ _ q45 rfl q49
                   have q51 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q50)
                   have q54 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q44)
                   let q56 := Tropic.Step.two q10
                   have q57 := Tropic.spot_intro q10 q22 13 (Q 509999900) 19 rfl rfl
                   have q58 := @Nat.le_of_ble_eq_true (Nat.succ 5) 509999900 rfl
                   have q59 := @Iff.mp _ (¬Tropic.Cmp q10 (Q 5) (Q 509999900) q11) (@Iff.refl _) (Q_gap q58)
                   have q60 := Tropic.Mag.ofUnit _ _ (Q 5) _ (Tropic.Mag.negUnit _ _ _ q44)
                   have q63 := fun (q61 : Tropic.Good q10 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q61)
                   have q67 := Tropic.checked q10 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) 19 rfl rfl
                   have q69 := fun (q55 : Tropic.Cmp q10 q56 q15 q11) => have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q22 0 q15 19 rfl rfl) _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) q55 q63 (Tropic.Mag.twoMark q10
                     (Q 5)) :); have q65 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q22 0 q15 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q60 _ q64) (@Tropic.checked q10 q22 _ 19 rfl rfl) :);
                     have q66 := (Tropic.Mag.weak _ _ _ _ _ _ q57 _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q59) q65 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
                     (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) _ _ q57 q59 q13 _ q66 q67 :); (Tropic.Mag.finish _ _ q68 :)
                   have q70 := Tropic.Mag.weak _ _ _ q56 _ _ (Tropic.spot_intro q10 q22 0 q15 19 rfl rfl) _ _ (Tropic.spot_intro q10 q22 2 q14 19 rfl rfl) (Tropic.Step.cost_ub _ _ q69) q63 (Tropic.Mag.twoMark q10 q25)
                   have q72 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q10 q22 _ (@Tropic.Lin.rscale q10 q22 _ _ (@Tropic.spot_intro q10 q22 15 _ 19 rfl rfl) q11 _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) 1 2
                     (@Tropic.Op.castRow q10 2)) _ (@Tropic.Lin.radd q10 q22 _ _ (@Tropic.spot_intro q10 q22 16 _ 19 rfl rfl) q14 _ (Tropic.spot_intro q10 q22 2 q14 19 rfl rfl) _ _ (@Tropic.spot_intro q10 q22 15 _ 19 rfl rfl)
                     (@Tropic.Op.subRow q10 _ q14)))
                   have q74 := Tropic.spot_intro q10 q22 16 (Tropic.Op.sub q10 2 q14) 19 rfl rfl
                   have q75 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 2 q14)) (Tropic.Op.leSub q10 2 q14) (Scale.two_le (QS 509999900))
                   have q78 := fun (q71 : ¬Tropic.Promo q10 true q11 q14) => have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q22 2 q14 19 rfl rfl) q71 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 19 2))) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q74 q75) :);
                     (Tropic.Lin.finish q10 q22 true q11 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 19 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot (Nat.pow 19 2)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))))
                        (Tropic.Lin.plus _ _ _ _ _ q72 _ q76) 1 (@Tropic.checked q10 q22 _ 19 rfl rfl) (Tropic.Step.pos_one q10) :)
                   have q79 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q78)
                   have q80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q22 2 q14 19 rfl rfl) _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q56 _ _ q79 q13)
                     (Tropic.Mag.leftMark _ _ _ _ q26)
                   have q81 := Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q70 _ q80)
                   have q82 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q22 0 q15 19 rfl rfl) _ q81 (@Tropic.checked q10 q22 _ 19 rfl rfl)
                   have q85 := Tropic.spot_intro q10 q22 4 (Scale.v pebble) 19 rfl rfl
                   have q87 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q10 q24)
                   have q88 := Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) (And.right (QS_cmp 509999930)) (Tropic.Step.cmp_z _ _ _ _ q12) q87
                   have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) _ _ q23 q12 q13 _ q88 q28
                   have q92 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q44)
                   have q93 := Tropic.Mag.weak _ _ _ q56 _ _ (Tropic.spot_intro q10 q22 0 q15 19 rfl rfl) _ _ (Tropic.spot_intro q10 q22 2 q14 19 rfl rfl) (Tropic.Step.cost_ub _ _ q69) q63 (Tropic.Mag.twoMark q10 q24)
                   have q94 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q10 q24)
                   have q95 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q22 2 q14 19 rfl rfl) _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q56 _ _ q79 q13) q94
                   have q96 := Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.plus _ _ _ _ q93 _ q95)
                   have q97 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q22 0 q15 19 rfl rfl) _ q96 (@Tropic.checked q10 q22 _ 19 rfl rfl)
                   have q102 := fun (q100 : Tropic.Good q10 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q100)
                   have q113 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q10 q22 _ (@Tropic.Lin.rscale q10 q22 _ _ (@Tropic.spot_intro q10 q22 15 _ 19 rfl rfl) q11 _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) 1 2
                     (@Tropic.Op.castRow q10 2)) _ (@Tropic.Lin.radd q10 q22 _ _ (@Tropic.spot_intro q10 q22 17 _ 19 rfl rfl) _ _ q85 _ _ (@Tropic.spot_intro q10 q22 15 _ 19 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
                   have q114 := Tropic.spot_intro q10 q22 17 (Tropic.Op.sub q10 2 (Scale.v pebble)) 19 rfl rfl
                   have q115 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 2 (Scale.v pebble))) (Tropic.Op.leSub q10 2 (Scale.v pebble)) (Scale.two_le (QS 5))
                   have q118 := fun (q112 : ¬Tropic.Promo q10 true q11 (Scale.v pebble)) => have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q85 q112)
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q114 q115) :);
                     (Tropic.Lin.finish q10 q22 true q11 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 19 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 4)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17)))))
                        (Tropic.Lin.plus _ _ _ _ _ q113 _ q116) 1 (@Tropic.checked q10 q22 _ 19 rfl rfl) (Tropic.Step.pos_one q10) :)
                   have q119 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q118)
                   have q120 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q10 q25)
                   have q121 := Tropic.Mag.weak _ _ _ _ _ _ q85 _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q56 _ _ q119 q13) q120
                   have q128 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q44) _ (@Tropic.Mag.plus q10 q22 q25 _ (@Tropic.Mag.marked q10 q22 q25 _ _ (@Tropic.spot_intro q10 q22 14 _ 19 rfl rfl)
                     (Tropic.Mag.leftMark _ _ _ _ q26)) _ (@Tropic.Mag.weak q10 q22 q25 q56 _ _ q57 _ _ (@Tropic.spot_intro q10 q22 14 _ 19 rfl rfl) (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Mag.twoMark q10 q25)))
                   have q129 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) _ _ q57 q59 q13 _ q128 (@Tropic.checked q10 q22 _ 19 rfl rfl)
                   have q131 := fun (q1 : ¬Small (QS 509999900) (dim V) (cost (X a) (align g))) => have q33 := (fun (q32 : ¬Tropic.Cmp q10 q14 q11 (q17 / q18)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q35 := (fun
                     (q31 : Tropic.Good q10 false false q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q13 (@Tropic.Step.prod_left q10 q17 _ _ (@Tropic.Op.divRow q10 q17 q18) q31) :);
                     have q43 := (Tropic.Step.prod_nz q10 q17 q19 (q17 / Scale.R.val m) (Tropic.Op.divRow q10 q17 (Scale.R.val m)) q35 q42 :); have q52 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.ofUnit q10 q22 q25 _
                     (@Tropic.Mag.ofMul q10 q22 q17 _ (@Tropic.spot_intro q10 q22 9 q17 19 rfl rfl) _ _ q45 _ _ (@Tropic.spot_intro q10 q22 10 _ 19 rfl rfl) (@Tropic.Op.divRow q10 q17 q18) (@Tropic.Step.cmp_link q10 q14 q11 _
                     (Classical.byContradiction q33) q13))) :); have q53 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q44) _ q52 :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) _ _
                     (@Tropic.spot_intro q10 q22 10 _ 19 rfl rfl) (Classical.byContradiction q33) q13 q82 :); have q84 := (Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.ofUnit q10 q22 q25 _ (@Tropic.Mag.ofMul q10 q22 q18 _
                     (Tropic.spot_intro q10 q22 7 q18 19 rfl rfl) q19 _ (@Tropic.spot_intro q10 q22 11 q19 19 rfl rfl) q20 _ (@Tropic.spot_intro q10 q22 12 q20 19 rfl rfl) (Tropic.Op.divRow q10 q18 (Scale.R.val m))
                     (@Tropic.Step.cmp_link q10 _ q11 q20 (Classical.byContradiction q39) q13))) :); have q90 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q22 q24 _ (Tropic.Mag.negUnit _ _ _ q50)) _ (@Tropic.Mag.ofUnit q10 q22 q24 _
                     (@Tropic.Mag.ofMul q10 q22 q17 _ (@Tropic.spot_intro q10 q22 9 q17 19 rfl rfl) _ _ q45 _ _ (@Tropic.spot_intro q10 q22 10 _ 19 rfl rfl) (@Tropic.Op.divRow q10 q17 q18) (@Tropic.Step.cmp_link q10 q14 q11 _
                     (Classical.byContradiction q33) q13))) :); have q91 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q44) _ q90 :); have q98 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) _ _
                     (@Tropic.spot_intro q10 q22 10 _ 19 rfl rfl) (Classical.byContradiction q33) q13 q97 :); have q99 := (Tropic.Mag.plus _ _ _ _ q98 _ (@Tropic.Mag.ofUnit q10 q22 q24 _ (@Tropic.Mag.ofMul q10 q22 q18 _
                     (Tropic.spot_intro q10 q22 7 q18 19 rfl rfl) q19 _ (@Tropic.spot_intro q10 q22 11 q19 19 rfl rfl) q20 _ (Tropic.spot_intro q10 q22 12 q20 19 rfl rfl) (Tropic.Op.divRow q10 q18 (Scale.R.val m))
                     (@Tropic.Step.cmp_link q10 _ q11 q20 (Classical.byContradiction q39) q13))) :); have q106 := (Tropic.Mag.ofUnit _ _ q24 _ (@Tropic.Mag.negUnit q10 q22 _ (@Tropic.Mag.ofMul q10 q22 q17 _
                     (@Tropic.spot_intro q10 q22 9 q17 19 rfl rfl) q19 _ (@Tropic.spot_intro q10 q22 11 q19 19 rfl rfl) _ _ q30 (Tropic.Op.divRow q10 q17 (Scale.R.val m)) q43)) :); have q110 := (fun (q86 : Tropic.Cmp q10 q56 q16 q11) =>
                     have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q22 3 q16 19 rfl rfl) _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) q86 q102 (Tropic.Mag.twoMark q10 q24) :);
                     have q104 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q22 3 q16 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q92 _ q103) (@Tropic.checked q10 q22 _ 19 rfl rfl) :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q10 q22 12 q20 19 rfl rfl) (Classical.byContradiction q39) q13 q104 :); have q107 := (Tropic.Mag.plus _ _ _ _ q99 _
                     (Tropic.Mag.plus _ _ _ _ q105 _ q106) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Surf.gate G κ C V A qi1 _ f X m
                     (@surf G κ C V A qi1 f X m s h) a g u w)) q43 _ (Tropic.Mag.plus _ _ _ _ q91 _ q107) (@Tropic.checked q10 q22 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q89 q108) :) :);
                     have q111 := (Tropic.Mag.weak _ _ _ q56 _ _ (Tropic.spot_intro q10 q22 3 q16 19 rfl rfl) _ _ q85 (Tropic.Step.cost_ub _ _ q110) q102 (Tropic.Mag.twoMark q10 q25) :); have q122 := (Tropic.Mag.plus _ _ _ _ q54 _
                     (Tropic.Mag.plus _ _ _ _ q111 _ q121) :); have q123 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q22 3 q16 19 rfl rfl) _ q122 (@Tropic.checked q10 q22 _ 19 rfl rfl) :);
                     have q124 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q10 q22 12 q20 19 rfl rfl) (Classical.byContradiction q39) q13 q123 :);
                     have q125 := (Tropic.Mag.ofUnit _ _ q25 _ (@Tropic.Mag.negUnit q10 q22 _ (@Tropic.Mag.ofMul q10 q22 q17 _ (@Tropic.spot_intro q10 q22 9 q17 19 rfl rfl) q19 _ (@Tropic.spot_intro q10 q22 11 q19 19 rfl rfl) _ _ q30
                     (Tropic.Op.divRow q10 q17 (Scale.R.val m)) q43)) :); have q126 := (Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.plus _ _ _ _ q124 _ q125) :); have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _
                     (Tropic.spot_intro q10 q22 1 q11 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Surf.gate G κ C V A qi1 _ f X m (@surf G κ C V A qi1 f X m s h) a g u w)) q43 _ (Tropic.Mag.plus _ _ _ _ q53 _ q126)
                     (@Tropic.checked q10 q22 _ 19 rfl rfl) :); have q130 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q127) q129 :); (Tropic.Mag.finish _ _ q130 :)
                   exact Classical.byContradiction q131)

theorem perm (a p) :
    Small locTier V.dim (d2 (reset X a) (fun x => reset X (himage p a) (align (sew p) x))) := by
  have e : himage p a = ∅ ↔ a = ∅ := by (suffices q0 : ∀ {A : Type} (p : A ≃ A) (a : Finset A), Finset.map (Equiv.toEmbedding p) a = ∅ ↔ a = ∅ from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                              (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2 q4 q3 :);
                                              have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q5 :); have q25 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) ≃ q2 (q7.run i))
                                              (q9 : Rep q7.stage p q8) => have q23 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → Finset (q2 (q7.run (q10.run i)))) (q12 : Rep q10.stage a q11) =>
                                              have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                                              (Rep.reidx q3 q7) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm A) _ p _ (fun i => q8 (q10.run i)) q13 (Rep.reidx q9 q10) :);
                                              have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset A) _ a _ q11 q14 q12 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@himage._proof_1 A p a) _ q15 :);
                                              have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 A) _ q13 :); have q18 := (Transfer.tr_iff _ _ _ _ (Transfer.tr_eq _ _ (himage p a) _ _ _ q16 q17)
                                              (Transfer.tr_eq _ _ _ _ _ _ q12 q17) :); have q21 := (fun (q19 : ShelfModel.Sample) => @q0 (q2 (q7.run (q10.run q19))) (q8 (q10.run q19)) (q11 q19) :); (Transfer.doneBase q10.stage _
                                              (Transfer.finish _ _ q18 q21) :) :); (Transfer.discharge _ _ (HFinset A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _
                                              (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ A q2 q3 q7))) q23 :) :); (Transfer.discharge _ _ (HPerm A) _ _ q6 q25 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q26 :)
                                            exact Transfer.doneClose _ _ q28); rename_i qc0; clear A qc0 X f s h perm a p; intro A p a); simp
  unfold reset; by_cases w : a = ∅
  · rw [if_pos w,if_pos (e.mpr w),d2_self]; (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                             have q4 := Tropic.Op.divRow q3 (Tropic.Step.zero q3) (Scale.R.val (dim V))
                                             have q5 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (dim V))) _ _ q4 (Tropic.Op.zeroRow q3)
                                             have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 3 (@Tropic.fork q3 0 (fun (x20 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
                                               (Scale.R.val (dim V))) (fun h => Tropic.Op.inv q3 (Scale.R.val (dim V))))) 0 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val
                                               (dim V))) 3 rfl rfl
                                             have q7 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 3 (@Tropic.fork q3 0 (fun (x20 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
                                               (Scale.R.val (dim V))) (fun h => Tropic.Op.inv q3 (Scale.R.val (dim V))))) 1 (Tropic.Op.inv q3 (Scale.R.val (dim V))) 3 rfl rfl
                                             have q8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ q5)
                                             have q9 := Tropic.Lin.ofZero _ _ false (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (dim V))) _ q8
                                             let q11 := Tropic.Step.one q3
                                             let q14 := Q 509999900
                                             have q16 := fun (q13 : Tropic.Good q3 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q3 true true q14) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q14) (@And.left _ _ (@Q_large _))
                                               (Tropic.Step.of_zero q3 q14 true q13)
                                             have q17 := Tropic.Step.cmp_link q3 (Scale.v locTier) q14 q11 (@And.right _ _ (@QS_cmp _)) q16
                                             have q20 := fun (q1 : ¬Small locTier (dim V) 0) => have q12 := (fun (q10 : @Not (@Tropic.Cmp q3 (Scale.v locTier) q11 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                               (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (dim V))))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) q17 :);
                                               (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 3 rfl rfl) _ q9 0 (@Tropic.checked q3 _ _ 3 rfl rfl) q18 :)
                                             exact Classical.byContradiction q20)
  rw [if_neg w,if_neg (e.not.mpr w)]
  unfold locTier; (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1
                   have q2 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                   have q3 := @Scale.instSmallProdObj _ _ _ q2 instSmallRootSheet
                   have q4 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                   have q5 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q4)
                   have q6 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q3 q5)
                   have q7 := @tape_nonempty A Reed
                   let q8 := d2 (X a) fun x => X (himage p a) (HEquiv.eval (align (sew p)) x)
                   have q9 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 509999930 rfl
                   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                   let q12 := Tropic.Step.one q11
                   have q13 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 509999900) (Q 509999930) q12) (@Iff.refl _) (Q_gap q9)
                   have q14 := Tropic.Step.cmp_link q11 (Scale.v beach) (Q 509999930) q12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13)
                   let q15 := Scale.v (QS 509999900)
                   let q16 := Tropic.Step.cost q11 q15
                   let q17 := Tropic.Step.cost q11 (Scale.v pebble)
                   let q18 := Scale.R.val q8
                   let q19 := Scale.R.val (dim V)
                   let q20 := Tropic.Op.inv q11 (Scale.R.val m)
                   let q21 := q19 / Scale.R.val m
                   have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   let q23 : (Tropic.Basis q11) := { base := 19, env := Tropic.fork q11 8 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q16) fun h => q12) (Tropic.fork q11 2 (fun h => q15) fun h => q17))
                                                       (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.v pebble) fun h => Q 509999930) (Tropic.fork q11 6 (fun h => q18 / Scale.R.val m) (Tropic.fork q11 7 (fun h => q19) fun h =>
                                                       Tropic.Op.inv q11 q19)))) (Tropic.fork q11 12 (Tropic.fork q11 10 (Tropic.fork q11 9 (fun h => q18) fun h => q18 / q19) (Tropic.fork q11 11 (fun h => q20) fun h => q21))
                     (Tropic.fork q11 14 (Tropic.fork q11 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q11 (Q 509999900)) (Tropic.fork q11 15 (fun h => 2) (Tropic.fork q11 16 (fun h => Tropic.Op.sub q11 2 q15) fun h =>
                     Tropic.Op.sub q11 2 (Scale.v pebble))))) }
                   have q24 := Tropic.spot_intro q11 q23 5 (Q 509999930) 19 rfl rfl
                   let q25 := Tropic.Mag.join q11 (Q 509999900) (Scale.v beach)
                   let q26 := Tropic.Mag.join q11 q25 (Q 5)
                   have q27 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q26)
                   have q28 := Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) (And.right (QS_cmp 509999930)) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q27)
                   have q29 := Tropic.checked q11 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) 19 rfl rfl
                   have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) _ _ q24 q13 q14 _ q28 q29
                   have q39 := fun (q37 : ¬Tropic.Cmp q11 (Scale.v pebble) q12 q21) => @Iff.mp _ (¬¬Grow (Scale.v pebble) 1 (Scale.R.val (dim V / m))) (Iff.refl (¬Small pebble m (dim V))) (@heavy _ _ _ _ _ qi1 _ _ _ _ h) (@Iff.mpr _ _
                     (@Iff.refl _) q37)
                   have q42 := fun (q36 : Tropic.Good q11 false false q20) => have q40 := (Tropic.Step.prod_right _ q19 _ q21 (Tropic.Op.divRow q11 q19 (Scale.R.val m)) q36 :);
                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q14 q40 :)
                   have q44 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl)
                   have q45 := Tropic.spot_intro q11 q23 8 (Tropic.Op.inv q11 q19) 19 rfl rfl
                   have q49 := fun (q46 : Tropic.Good q11 false false q19) => have q47 := (Tropic.Step.prod_left q11 q19 q20 q21 (Tropic.Op.divRow q11 q19 (Scale.R.val m)) q46 :);
                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q14 q47 :)
                   have q50 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q23 7 q19 19 rfl rfl) _ _ q45 rfl q49
                   have q51 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q50)
                   have q54 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q44)
                   let q56 := Tropic.Step.two q11
                   have q57 := Tropic.spot_intro q11 q23 13 (Q 509999900) 19 rfl rfl
                   have q58 := @Nat.le_of_ble_eq_true (Nat.succ 5) 509999900 rfl
                   have q59 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 5) (Q 509999900) q12) (@Iff.refl _) (Q_gap q58)
                   have q60 := Tropic.Mag.ofUnit _ _ (Q 5) _ (Tropic.Mag.negUnit _ _ _ q44)
                   have q63 := fun (q61 : Tropic.Good q11 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q61)
                   have q67 := Tropic.checked q11 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) 19 rfl rfl
                   have q69 := fun (q55 : Tropic.Cmp q11 q56 q16 q12) => have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 0 q16 19 rfl rfl) _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) q55 q63 (Tropic.Mag.twoMark q11
                     (Q 5)) :); have q65 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q23 0 q16 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q60 _ q64) (@Tropic.checked q11 q23 _ 19 rfl rfl) :);
                     have q66 := (Tropic.Mag.weak _ _ _ _ _ _ q57 _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q59) q65 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
                     (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) _ _ q57 q59 q14 _ q66 q67 :); (Tropic.Mag.finish _ _ q68 :)
                   have q70 := Tropic.Mag.weak _ _ _ q56 _ _ (Tropic.spot_intro q11 q23 0 q16 19 rfl rfl) _ _ (Tropic.spot_intro q11 q23 2 q15 19 rfl rfl) (Tropic.Step.cost_ub _ _ q69) q63 (Tropic.Mag.twoMark q11 q26)
                   have q72 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q11 q23 _ (@Tropic.Lin.rscale q11 q23 _ _ (@Tropic.spot_intro q11 q23 15 _ 19 rfl rfl) q12 _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) 1 2
                     (@Tropic.Op.castRow q11 2)) _ (@Tropic.Lin.radd q11 q23 _ _ (@Tropic.spot_intro q11 q23 16 _ 19 rfl rfl) q15 _ (Tropic.spot_intro q11 q23 2 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q11 q23 15 _ 19 rfl rfl)
                     (@Tropic.Op.subRow q11 _ q15)))
                   have q74 := Tropic.spot_intro q11 q23 16 (Tropic.Op.sub q11 2 q15) 19 rfl rfl
                   have q75 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 2 q15)) (Tropic.Op.leSub q11 2 q15) (Scale.two_le (QS 509999900))
                   have q78 := fun (q71 : ¬Tropic.Promo q11 true q12 q15) => have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q23 2 q15 19 rfl rfl) q71 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 19 2))) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q74 q75) :);
                     (Tropic.Lin.finish q11 q23 true q12 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 19 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot (Nat.pow 19 2)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))))
                        (Tropic.Lin.plus _ _ _ _ _ q72 _ q76) 1 (@Tropic.checked q11 q23 _ 19 rfl rfl) (Tropic.Step.pos_one q11) :)
                   have q79 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q78)
                   have q80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 2 q15 19 rfl rfl) _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q56 _ _ q79 q14)
                     (Tropic.Mag.leftMark _ _ _ _ q27)
                   have q81 := Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q70 _ q80)
                   have q82 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q23 0 q16 19 rfl rfl) _ q81 (@Tropic.checked q11 q23 _ 19 rfl rfl)
                   have q85 := Tropic.spot_intro q11 q23 4 (Scale.v pebble) 19 rfl rfl
                   have q87 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q11 q25)
                   have q88 := Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) (And.right (QS_cmp 509999930)) (Tropic.Step.cmp_z _ _ _ _ q13) q87
                   have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) _ _ q24 q13 q14 _ q88 q29
                   have q92 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q44)
                   have q93 := Tropic.Mag.weak _ _ _ q56 _ _ (Tropic.spot_intro q11 q23 0 q16 19 rfl rfl) _ _ (Tropic.spot_intro q11 q23 2 q15 19 rfl rfl) (Tropic.Step.cost_ub _ _ q69) q63 (Tropic.Mag.twoMark q11 q25)
                   have q94 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q25)
                   have q95 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 2 q15 19 rfl rfl) _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q56 _ _ q79 q14) q94
                   have q96 := Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.plus _ _ _ _ q93 _ q95)
                   have q97 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q23 0 q16 19 rfl rfl) _ q96 (@Tropic.checked q11 q23 _ 19 rfl rfl)
                   have q102 := fun (q100 : Tropic.Good q11 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q100)
                   have q113 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q11 q23 _ (@Tropic.Lin.rscale q11 q23 _ _ (@Tropic.spot_intro q11 q23 15 _ 19 rfl rfl) q12 _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) 1 2
                     (@Tropic.Op.castRow q11 2)) _ (@Tropic.Lin.radd q11 q23 _ _ (@Tropic.spot_intro q11 q23 17 _ 19 rfl rfl) _ _ q85 _ _ (@Tropic.spot_intro q11 q23 15 _ 19 rfl rfl) (@Tropic.Op.subRow q11 _ _)))
                   have q114 := Tropic.spot_intro q11 q23 17 (Tropic.Op.sub q11 2 (Scale.v pebble)) 19 rfl rfl
                   have q115 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 2 (Scale.v pebble))) (Tropic.Op.leSub q11 2 (Scale.v pebble)) (Scale.two_le (QS 5))
                   have q118 := fun (q112 : ¬Tropic.Promo q11 true q12 (Scale.v pebble)) => have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q85 q112)
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q114 q115) :);
                     (Tropic.Lin.finish q11 q23 true q12 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 19 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 4)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17)))))
                        (Tropic.Lin.plus _ _ _ _ _ q113 _ q116) 1 (@Tropic.checked q11 q23 _ 19 rfl rfl) (Tropic.Step.pos_one q11) :)
                   have q119 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q118)
                   have q120 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q11 q26)
                   have q121 := Tropic.Mag.weak _ _ _ _ _ _ q85 _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q56 _ _ q119 q14) q120
                   have q128 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q44) _ (@Tropic.Mag.plus q11 q23 q26 _ (@Tropic.Mag.marked q11 q23 q26 _ _ (@Tropic.spot_intro q11 q23 14 _ 19 rfl rfl)
                     (Tropic.Mag.leftMark _ _ _ _ q27)) _ (@Tropic.Mag.weak q11 q23 q26 q56 _ _ q57 _ _ (@Tropic.spot_intro q11 q23 14 _ 19 rfl rfl) (@Tropic.Step.cost_lb q11 _) (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Mag.twoMark q11 q26)))
                   have q129 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) _ _ q57 q59 q14 _ q128 (@Tropic.checked q11 q23 _ 19 rfl rfl)
                   have q131 := fun (q1 : ¬Small (QS 509999900) (dim V) q8) => have q33 := (fun (q32 : ¬Tropic.Cmp q11 q15 q12 (q18 / q19)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q35 := (fun
                     (q31 : Tropic.Good q11 false false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q14 (@Tropic.Step.prod_left q11 q18 _ _ (@Tropic.Op.divRow q11 q18 q19) q31) :);
                     have q43 := (Tropic.Step.prod_nz q11 q18 q20 (q18 / Scale.R.val m) (Tropic.Op.divRow q11 q18 (Scale.R.val m)) q35 q42 :); have q52 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.ofUnit q11 q23 q26 _
                     (@Tropic.Mag.ofMul q11 q23 q18 _ (@Tropic.spot_intro q11 q23 9 q18 19 rfl rfl) _ _ q45 _ _ (@Tropic.spot_intro q11 q23 10 _ 19 rfl rfl) (@Tropic.Op.divRow q11 q18 q19) (@Tropic.Step.cmp_link q11 q15 q12 _
                     (Classical.byContradiction q33) q14))) :); have q53 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q44) _ q52 :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) _ _
                     (@Tropic.spot_intro q11 q23 10 _ 19 rfl rfl) (Classical.byContradiction q33) q14 q82 :); have q84 := (Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.ofUnit q11 q23 q26 _ (@Tropic.Mag.ofMul q11 q23 q19 _
                     (Tropic.spot_intro q11 q23 7 q19 19 rfl rfl) q20 _ (@Tropic.spot_intro q11 q23 11 q20 19 rfl rfl) q21 _ (@Tropic.spot_intro q11 q23 12 q21 19 rfl rfl) (Tropic.Op.divRow q11 q19 (Scale.R.val m))
                     (@Tropic.Step.cmp_link q11 _ q12 q21 (Classical.byContradiction q39) q14))) :); have q90 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q23 q25 _ (Tropic.Mag.negUnit _ _ _ q50)) _ (@Tropic.Mag.ofUnit q11 q23 q25 _
                     (@Tropic.Mag.ofMul q11 q23 q18 _ (@Tropic.spot_intro q11 q23 9 q18 19 rfl rfl) _ _ q45 _ _ (@Tropic.spot_intro q11 q23 10 _ 19 rfl rfl) (@Tropic.Op.divRow q11 q18 q19) (@Tropic.Step.cmp_link q11 q15 q12 _
                     (Classical.byContradiction q33) q14))) :); have q91 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q44) _ q90 :); have q98 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) _ _
                     (@Tropic.spot_intro q11 q23 10 _ 19 rfl rfl) (Classical.byContradiction q33) q14 q97 :); have q99 := (Tropic.Mag.plus _ _ _ _ q98 _ (@Tropic.Mag.ofUnit q11 q23 q25 _ (@Tropic.Mag.ofMul q11 q23 q19 _
                     (Tropic.spot_intro q11 q23 7 q19 19 rfl rfl) q20 _ (@Tropic.spot_intro q11 q23 11 q20 19 rfl rfl) q21 _ (Tropic.spot_intro q11 q23 12 q21 19 rfl rfl) (Tropic.Op.divRow q11 q19 (Scale.R.val m))
                     (@Tropic.Step.cmp_link q11 _ q12 q21 (Classical.byContradiction q39) q14))) :); have q106 := (Tropic.Mag.ofUnit _ _ q25 _ (@Tropic.Mag.negUnit q11 q23 _ (@Tropic.Mag.ofMul q11 q23 q18 _
                     (@Tropic.spot_intro q11 q23 9 q18 19 rfl rfl) q20 _ (@Tropic.spot_intro q11 q23 11 q20 19 rfl rfl) _ _ (@Tropic.spot_intro q11 q23 6 _ 19 rfl rfl) (Tropic.Op.divRow q11 q18 (Scale.R.val m)) q43)) :); have q110 := (fun
                     (q86 : Tropic.Cmp q11 q56 q17 q12) => have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 3 q17 19 rfl rfl) _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) q86 q102 (Tropic.Mag.twoMark q11 q25) :);
                     have q104 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q23 3 q17 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q92 _ q103) (@Tropic.checked q11 q23 _ 19 rfl rfl) :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) _ _ (Tropic.spot_intro q11 q23 12 q21 19 rfl rfl) (Classical.byContradiction q39) q14 q104 :); have q107 := (Tropic.Mag.plus _ _ _ _ q99 _
                     (Tropic.Mag.plus _ _ _ _ q105 _ q106) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q23 6 _ 19 rfl rfl) _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                     (@Surf.perm G κ C V A qi1 _ f X m (@surf G κ C V A qi1 f X m s h) a p)) q43 _ (Tropic.Mag.plus _ _ _ _ q91 _ q107) (@Tropic.checked q11 q23 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _
                     (Tropic.Mag.joinOut _ _ _ _ q89 q108) :) :); have q111 := (Tropic.Mag.weak _ _ _ q56 _ _ (Tropic.spot_intro q11 q23 3 q17 19 rfl rfl) _ _ q85 (Tropic.Step.cost_ub _ _ q110) q102 (Tropic.Mag.twoMark q11 q26) :);
                     have q122 := (Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q111 _ q121) :); have q123 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q23 3 q17 19 rfl rfl) _ q122
                     (@Tropic.checked q11 q23 _ 19 rfl rfl) :); have q124 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) _ _ (Tropic.spot_intro q11 q23 12 q21 19 rfl rfl)
                     (Classical.byContradiction q39) q14 q123 :); have q125 := (Tropic.Mag.ofUnit _ _ q26 _ (@Tropic.Mag.negUnit q11 q23 _ (@Tropic.Mag.ofMul q11 q23 q18 _ (@Tropic.spot_intro q11 q23 9 q18 19 rfl rfl) q20 _
                     (@Tropic.spot_intro q11 q23 11 q20 19 rfl rfl) _ _ (@Tropic.spot_intro q11 q23 6 _ 19 rfl rfl) (Tropic.Op.divRow q11 q18 (Scale.R.val m)) q43)) :); have q126 := (Tropic.Mag.plus _ _ _ _ q84 _
                     (Tropic.Mag.plus _ _ _ _ q124 _ q125) :); have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q23 6 _ 19 rfl rfl) _ _ (Tropic.spot_intro q11 q23 1 q12 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                     (@Surf.perm G κ C V A qi1 _ f X m (@surf G κ C V A qi1 f X m s h) a p)) q43 _ (Tropic.Mag.plus _ _ _ _ q53 _ q126) (@Tropic.checked q11 q23 _ 19 rfl rfl) :); have q130 := (Tropic.Mag.joinOut _ _ _ _
                     (Tropic.Mag.joinOut _ _ _ _ q30 q127) q129 :); (Tropic.Mag.finish _ _ q130 :)
                   exact Classical.byContradiction q131)

set_option maxHeartbeats 4000000 in
theorem active (i : A) :
    ¬ Small locPrice V.dim (d2 (reset X {i}) (reset X ∅)) := by
  have l : Legal X := h.surf.legal
  obtain ⟨j,d⟩ := h.signal
  obtain ⟨p,e⟩ : ∃ p : HPerm A, himage p {j} = {i} := by
    (suffices q0 : ∀ {A : Type} (j i : A), ∃ p, Finset.map (Equiv.toEmbedding p) {j} = {i} from (by
        set_option backward.isDefEq.respectTransparency false in
        have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q32 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage j q5) =>
          have q30 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2
          (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run i))) q10
          (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :); have q24 := (fun (q13 : NSA.Obj.El (HPerm A)) (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q2 (q4.run
          (q7.run (q14.run i))) ≃ q2 (q4.run (q7.run (q14.run i)))) (q16 : Rep q14.stage q13 q15) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 A j) _ (@Transfer.Prog.models_push _ _ _ A _ j _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ A _ (Rep.reidx (Rep.reidx q3 q4) q7) q14)) (@Rep.reidx _ A _ j _ (@Rep.reidx _ A _ j q5 q6 q7) q14)) :);
          have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm A) _ q13 _ q15 q18 q16 :); have q20 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => Finset ρ.1.2) (HFinset A)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) q13) ({j}) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run
          (q14.run i)))⟩, q15 i⟩) (fun i => {q5 (q7.run (q14.run i))}) q19 q17 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@himage._proof_1 A q13 ({j})) _ q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.instSingletonEl._proof_1 A i) _ (@Transfer.Prog.models_push _ _ _ A _ i _ _ q18 (@Rep.reidx _ A _ i q8 q9 q14)) :); (Transfer.tr_eq _ _ (himage q13 {j}) _ _ _ q21 q22 :) :); have q25 := (@Transfer.tr_ex q7.stage
          (HPerm A) (fun i => q2 (q4.run (q7.run i)) ≃ q2 (q4.run (q7.run i))) (fun p => himage p {j} = {i}) (fun i p => Finset.map (Equiv.toEmbedding p) {q5 (q7.run i)} = {q8 i}) q12 q24 :); have q28 := (fun (q26 : ShelfModel.Sample) =>
          @q0 (q2 (q4.run (q7.run q26))) (q5 (q7.run q26)) (q8 q26) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q25 q28) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q30 :) :);
          (Transfer.discharge _ _ _ _ _ q3 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q33 :)
        exact Transfer.doneClose _ _ q35); rename_i qc0; clear A qc0 X f s h active i l j d; intro A j i)
    classical
    exact ⟨Equiv.swap j i,by simp⟩
  have u := h.perm {j} p
  rw [e] at u
  have v := via (lx := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_reset I) (legal_auto V I)) (legal_auto A I)) (l I)) (legal_auto {j} I))
    (ly := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_reset J) (legal_auto V J)) (legal_auto A J)) (l J)) (legal_auto {i} J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tape A Reed) (Tape A Reed)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tape A Reed)) (Tape A Reed)) (align (sew p))) J) ‹Plot x›)))
    (lz := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_reset I) (legal_auto V I)) (legal_auto A I)) (l I)) (legal_auto ∅ I)) (reset X {j}) (fun x => reset X {i} (align (sew p) x)) (reset X ∅)
  have k := compose (lx := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_reset I) (legal_auto V I)) (legal_auto A I)) (l I)) (legal_auto {i} I))
    (ly := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_reset I) (legal_auto V I)) (legal_auto A I)) (l I)) (legal_auto ∅ I)) (reset X {i}) (reset X ∅) (align (sew p))
  simp only [reset_empty] at v k
  rw [k,← reset_empty (X:=X)] at v
  have n : 0 ≤ d2 (reset X {j}) (reset X ∅) := d2_nn (lx := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_reset I) (legal_auto V I)) (legal_auto A I)) (l I)) (legal_auto {j} I))
    (ly := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_reset I) (legal_auto V I)) (legal_auto A I)) (l I)) (legal_auto ∅ I))
  unfold locTier at u; unfold locPrice
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
   have q3 := @Scale.instSmallProdObj _ _ _ q2 instSmallRootSheet
   have q4 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
   have q5 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q4)
   have q6 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q3 q5)
   have q7 := @tape_nonempty A Reed
   let q8 := d2 (reset X {i}) (reset X ∅)
   have q9 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 509999930 rfl
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Q 509999900
   let q13 := Tropic.Step.one q11
   have q14 := @Iff.mp _ (¬Tropic.Cmp q11 q12 (Q 509999930) q13) (@Iff.refl _) (Q_gap q9)
   let q15 := Scale.v beach
   have q16 := Tropic.Step.cmp_link q11 q15 (Q 509999930) q13 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
   let q17 := Q 100
   let q18 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q12 q15) (Q 5)) q17
   have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q18)
   have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
   let q21 := Scale.v pebble
   let q22 := Tropic.Step.cost q11 q21
   let q23 := d2 (X {j}) (X ∅)
   let q24 := d2 (reset X {j}) (reset X ∅)
   let q25 := Scale.R.val (dim V)
   let q26 := Tropic.Op.inv q11 q25
   let q27 := Scale.R.val q23
   let q28 := Tropic.Op.inv q11 (Scale.R.val m)
   let q29 := Scale.R.val q24
   let q30 := q27 - q29
   let q31 := Scale.R.val q8
   let q32 := q31 / q25
   have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q34 := Tropic.Op.sub q11 2 q21
   let q35 := d2 (reset X {j}) fun x => reset X {i} (HEquiv.eval (align (sew p)) x)
   let q36 := Scale.R.val q35
   let q37 := 2 * q35
   let q38 := 2 * q8
   let q39 := Tropic.Op.sub q11 q29 (Scale.R.val q37 + Scale.R.val q38)
   let q40 := @Tropic.Basis.mk q11 23 (@Tropic.fork q11 12 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q22) (Tropic.fork q11 1 (fun h => q13) fun h => q21)) (Tropic.fork q11 3 (fun h => Q 509999930) (Tropic.fork q11 4
     (fun h => Scale.R.val (q23 - q24) / q25) fun h => q25))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q26) (Tropic.fork q11 7 (fun h => q27) fun h => q28)) (Tropic.fork q11 10 (Tropic.fork q11 9 (fun h => q27 / Scale.R.val m)
     fun h => q30) (Tropic.fork q11 11 (fun h => q25 / Scale.R.val m) fun h => q17)))) (@Tropic.fork q11 19 (Tropic.fork q11 15 (Tropic.fork q11 13 (fun h => Tropic.Step.cost q11 q17) (Tropic.fork q11 14 (fun h => q12) fun h =>
     Tropic.Step.cost q11 q12)) (Tropic.fork q11 17 (Tropic.fork q11 16 (fun h => q29) fun h => q32) (Tropic.fork q11 18 (fun h => q31) fun h => 2))) (@Tropic.fork q11 22 (@Tropic.fork q11 20 (fun h => q34) (@Tropic.fork q11 21 (fun
     (x65 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q36) (fun h => q36))) (@Tropic.fork q11 24 (@Tropic.fork q11 23 (fun (x65 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q31) (fun h => Scale.R.val q37 + Scale.R.val q38)) (Tropic.fork q11 25 (fun h => q39) fun h => q36 / q25)))))
   have q41 := Tropic.spot_intro q11 q40 3 (Q 509999930) 23 rfl rfl
   have q42 := Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (And.right (QS_cmp 509999930)) (Tropic.Step.cmp_z _ _ _ _ q14) q20
   have q43 := Tropic.checked q11 q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 3))))) 23 rfl rfl
   have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) _ _ q41 q14 q16 _ q42 q43
   let q46 := Tropic.Step.two q11
   have q47 := Tropic.Lin.ofZero _ _ false q27 _ (@Tropic.Lin.rzNeg q11 q40 _ (@Tropic.Lin.radd q11 q40 q30 _ (@Tropic.spot_intro q11 q40 10 q30 23 rfl rfl) q29 _ (@Tropic.spot_intro q11 q40 16 q29 23 rfl rfl) q27 _
     (Tropic.spot_intro q11 q40 7 q27 23 rfl rfl) (@Tropic.Op.subRow q11 q27 q29)))
   have q49 := @Nat.le_of_ble_eq_true (Nat.succ 100) 509999900 rfl
   have q50 := @Iff.mp _ (¬Tropic.Cmp q11 q17 q12 q13) (@Iff.refl _) (Q_gap q49)
   let q51 := Scale.v (QS 509999900)
   let q52 := Tropic.Mag.join q11 (Tropic.Mag.join q11 q17 q51) (Q 5)
   have q53 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q52)
   have q54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q40 14 q12 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (And.right (QS_cmp 509999900)) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.rightMark _ _ _ _ q53)
   have q55 := Tropic.checked q11 q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 14))))) 23 rfl rfl
   have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 14 q12 23 rfl rfl) q50 q16 _ q54 q55
   have q58 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q11 q40 _ _ (@Tropic.spot_intro q11 q40 21 _ 23 rfl rfl) q36 _ (@Tropic.spot_intro q11 q40 22 q36 23 rfl rfl) 1 2 (@Tropic.Op.scaleMul q11 _ q36 _ 1 2 rfl
     (@Tropic.Op.castRow q11 2)))
   have q59 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q11 q40 _ _ (@Tropic.spot_intro q11 q40 23 _ 23 rfl rfl) q31 _ (@Tropic.spot_intro q11 q40 18 q31 23 rfl rfl) 1 2 (@Tropic.Op.scaleMul q11 _ q31 _ 1 2 rfl
     (@Tropic.Op.castRow q11 2)))
   have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q58 _ q59) _ (@Tropic.Lin.rzPlus q11 q40 _ (@Tropic.Lin.radd q11 q40 _ _ (@Tropic.spot_intro q11 q40 21 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 23 _ 23 rfl rfl) _ _
     (@Tropic.spot_intro q11 q40 24 _ 23 rfl rfl) rfl) _ (@Tropic.Lin.radd q11 q40 q39 _ (@Tropic.spot_intro q11 q40 25 q39 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 24 _ 23 rfl rfl) q29 _ (Tropic.spot_intro q11 q40 16 q29 23 rfl rfl)
     (@Tropic.Op.subRow q11 q29 _)))
   let q63 := Scale.v (QS 100)
   have q69 := fun (q67 : ¬Tropic.Cmp q11 q21 q13 (q27 / Scale.R.val m)) => @Iff.mp _ (¬¬Grow q21 1 (Scale.R.val (q23 / m))) (@Iff.refl _) d (@Iff.mpr _ _ (@Iff.refl _) q67)
   have q71 := fun (q66 : Tropic.Good q11 false false q27) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) q16 (@Tropic.Step.prod_left q11 q27 q28 _ (@Tropic.Op.divRow q11 q27 _) q66)
   have q74 := Iff.mp (@RTrop.lt G 0 (dim V)) (@pos _ _ _ _ _ qi1 _ _ _ _ h)
   have q76 := fun (q73 : Tropic.Good q11 false false q26) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q25) (¬Tropic.Good q11 true true q25) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q25) q74 (@Iff.mp _ _
     (@Tropic.Step.inv_good q11 q25 q26 rfl _ _) (@Tropic.Step.of_zero q11 q26 _ q73))
   have q82 := fun (q78 : Tropic.Good q11 false false q25) => have q79 := (Iff.mpr (Tropic.Step.inv_good q11 q25 q26 rfl false false) q78 :); have q80 := (Iff.mp (Tropic.Step.inv_good q11 q25 q26 rfl true true)
     (Tropic.Step.of_zero _ _ true q79) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q25) (¬Tropic.Good q11 true true q25) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q25) q74 q80 :)
   have q83 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q40 5 q25 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 6 q26 23 rfl rfl) rfl q82
   let q84 := Tropic.Mag.join q11 q63 (Q 5)
   have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q40 _ _ (@Tropic.Mag.negUnit q11 q40 _ (@Tropic.Mag.ofOne q11 q40 _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl)))) _ (Tropic.Mag.ofUnit _ _ q84 _ q83)
   have q87 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl)
   have q88 := Tropic.Mag.ofUnit _ _ q84 _ (Tropic.Mag.negUnit _ _ _ q87)
   have q90 := Tropic.Mag.ofUnit _ _ q63 _ (Tropic.Mag.negUnit _ _ _ q87)
   have q91 := Tropic.Mag.ofUnit _ _ q63 _ q83
   have q96 := fun (q94 : Tropic.Good q11 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q94)
   have q100 := Tropic.spot_intro q11 q40 11 (q25 / Scale.R.val m) 23 rfl rfl
   have q103 := fun (q101 : Tropic.Good q11 false false q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) q16 (@Tropic.Step.prod_right q11 q27 q28 _ (@Tropic.Op.divRow q11 q27 _) q101)
   have q104 := Tropic.Step.prod_nz q11 q25 q28 (q25 / Scale.R.val m) (Tropic.Op.divRow q11 q25 (Scale.R.val m)) q82 q103
   have q105 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q40 5 q25 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 8 q28 23 rfl rfl) _ _ q100 (Tropic.Op.divRow q11 q25 (Scale.R.val m)) q104
   have q106 := Tropic.Mag.ofUnit _ _ q63 _ (Tropic.Mag.negUnit _ _ _ q105)
   have q112 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q11 q40 _ (@Tropic.Lin.rscale q11 q40 _ _ (@Tropic.spot_intro q11 q40 19 _ 23 rfl rfl) q13 _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) 1 2 (@Tropic.Op.castRow q11 2)) _
     (@Tropic.Lin.radd q11 q40 q34 _ (@Tropic.spot_intro q11 q40 20 q34 23 rfl rfl) q21 _ (Tropic.spot_intro q11 q40 2 q21 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 19 _ 23 rfl rfl) (@Tropic.Op.subRow q11 _ q21)))
   have q114 := @Iff.mp _ (Tropic.Good q11 true true q34) (Tropic.Op.leSub q11 2 q21) (Scale.two_le (QS 5))
   have q115 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q11 q40 20 q34 23 rfl rfl) q114
   have q118 := fun (q111 : ¬Tropic.Promo q11 true q13 q21) => have q113 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q40 2 q21 23 rfl rfl) q111 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 2))) q113 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))) q115 :); (Tropic.Lin.finish q11 q40 true q13 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 23 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 23 20))))) (Tropic.Lin.plus _ _ _ _ _ q112 _ q116) 1 (@Tropic.checked q11 q40 _ 23 rfl rfl) (Tropic.Step.pos_one q11) :)
   have q119 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q118)
   have q120 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q11 q84)
   have q121 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q40 2 q21 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q46 _ _ q119 q16) q120
   have q129 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 100 rfl)
   have q130 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 5) q17 q13) (@Iff.refl _) q129
   have q131 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q84)
   have q132 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q40 12 q17 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q130) q131
   have q133 := Tropic.checked q11 q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 12))))) 23 rfl rfl
   have q134 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 12 q17 23 rfl rfl) q130 q16 _ q132 q133
   have q142 := @Iff.mp (q29 ≤ Scale.R.val (q37 + q38)) (Tropic.Good q11 true true q39) (@Tropic.Op.leSub q11 q29 _) (@Iff.mp _ _ (@RTrop.le G q24 _) v)
   have q143 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q11 q40 25 q39 23 rfl rfl) q142
   have q146 := @Iff.mp _ (Tropic.Good q11 true false q29) (@RTrop.le G 0 q24) n
   have q154 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.negUnit _ _ _ q87)
   have q155 := Tropic.Mag.plus _ _ _ _ q154 _ (Tropic.Mag.ofUnit _ _ q52 _ q83)
   have q159 := Tropic.Mag.ofUnit _ _ q51 _ (Tropic.Mag.negUnit _ _ _ q87)
   have q160 := Tropic.Mag.ofUnit _ _ q51 _ q83
   have q173 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q40 2 q21 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q46 _ _ q119 q16)
     (@Tropic.Mag.rightMark q11 q52 _ _ (Tropic.Mag.rootMark q11 q52))
   have q181 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q87) _ (@Tropic.Mag.plus q11 q40 q52 _ (@Tropic.Mag.marked q11 q40 q52 q17 _ (@Tropic.spot_intro q11 q40 13 _ 23 rfl rfl) (@Tropic.Mag.leftMark q11 q52 q17 q51 q53)) _
     (@Tropic.Mag.weak q11 q40 q52 q46 q17 _ (Tropic.spot_intro q11 q40 12 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 13 _ 23 rfl rfl) (@Tropic.Step.cost_lb q11 q17) (Tropic.Step.cmp_z _ _ _ _ q130) (Tropic.Mag.twoMark q11 q52)))
   have q182 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 12 q17 23 rfl rfl) q130 q16 _ q181 (@Tropic.checked q11 q40 _ 23 rfl rfl)
   have q192 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q87)
   have q193 := Tropic.Mag.plus _ _ _ _ q192 _ (Tropic.Mag.ofUnit _ _ q18 _ q83)
   have q195 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q87)
   have q196 := Tropic.Mag.ofUnit _ _ q15 _ q83
   have q207 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q40 2 q21 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q46 _ _ q119 q16)
     (@Tropic.Mag.rightMark q11 q18 _ _ q19)
   have q217 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q87) _ (@Tropic.Mag.plus q11 q40 q18 _ (@Tropic.Mag.marked q11 q40 q18 q17 _ (@Tropic.spot_intro q11 q40 13 _ 23 rfl rfl) (@Tropic.Mag.rightMark q11 q18 _ q17
     (Tropic.Mag.rootMark q11 q18))) _ (@Tropic.Mag.weak q11 q40 q18 q46 q17 _ (Tropic.spot_intro q11 q40 12 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 13 _ 23 rfl rfl) (@Tropic.Step.cost_lb q11 q17) (Tropic.Step.cmp_z _ _ _ _ q130)
     (Tropic.Mag.twoMark q11 q18)))
   have q218 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 12 q17 23 rfl rfl) q130 q16 _ q217 (@Tropic.checked q11 q40 _ 23 rfl rfl)
   have q220 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q87) _ (@Tropic.Mag.plus q11 q40 q18 _ (@Tropic.Mag.marked q11 q40 q18 q12 _ (@Tropic.spot_intro q11 q40 15 _ 23 rfl rfl) (@Tropic.Mag.leftMark q11 q18 q12 q15
     (Tropic.Mag.leftMark _ _ _ _ q19))) _ (@Tropic.Mag.weak q11 q40 q18 q46 q12 _ (Tropic.spot_intro q11 q40 14 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 15 _ 23 rfl rfl) (@Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q50)
     (Tropic.Mag.twoMark q11 q18)))
   have q221 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 14 q12 23 rfl rfl) q50 q16 _ q220 (@Tropic.checked q11 q40 _ 23 rfl rfl)
   have q223 := fun (q1 : ¬¬Small (QS 100) (dim V) q8) => have q64 := (fun (q62 : ¬¬Grow q63 1 (Scale.R.val (q8 / dim V))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q62) :); have q65 := (@Iff.mp _ (¬Tropic.Cmp q11 q63 q13 q32) (@Iff.refl _)
     (Classical.byContradiction q64) :); have q184 := (fun (q48 : Tropic.Cmp q11 q46 q27 q29) => have q136 := (fun (q61 : Tropic.Promo q11 true q29 q31) => have q72 := (Tropic.Step.cmp_link _ q46 _ _ (Tropic.Step.promo_cmp _ _ _ _ q61)
     (Tropic.Step.cmp_link _ _ _ _ q48 q71) :); have q77 := (Tropic.Step.prod_nz _ q31 _ q32 (Tropic.Op.divRow q11 q31 q25) q72 q76 :); have q86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q40 q84 _ (@Tropic.Mag.negUnit q11 q40 _
     (@Tropic.Mag.ofMul q11 q40 q31 _ (Tropic.spot_intro q11 q40 18 q31 23 rfl rfl) q26 _ (Tropic.spot_intro q11 q40 6 q26 23 rfl rfl) q32 _ (Tropic.spot_intro q11 q40 17 q32 23 rfl rfl) (Tropic.Op.divRow q11 q31 q25) q77))) _
     (@Tropic.Mag.ofUnit q11 q40 q84 _ (@Tropic.Mag.ofMul q11 q40 q27 _ (Tropic.spot_intro q11 q40 7 q27 23 rfl rfl) q28 _ (@Tropic.spot_intro q11 q40 8 q28 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 9 _ 23 rfl rfl)
     (@Tropic.Op.divRow q11 q27 _) (@Tropic.Step.cmp_link q11 q21 q13 _ (Classical.byContradiction q69) q16))) :); have q92 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q40 q63 _ (@Tropic.Mag.negUnit q11 q40 _
     (@Tropic.Mag.ofMul q11 q40 q31 _ (Tropic.spot_intro q11 q40 18 q31 23 rfl rfl) q26 _ (Tropic.spot_intro q11 q40 6 q26 23 rfl rfl) q32 _ (Tropic.spot_intro q11 q40 17 q32 23 rfl rfl) (Tropic.Op.divRow q11 q31 q25) q77))) _
     (@Tropic.Mag.ofUnit q11 q40 q63 _ (@Tropic.Mag.ofMul q11 q40 q27 _ (Tropic.spot_intro q11 q40 7 q27 23 rfl rfl) q28 _ (@Tropic.spot_intro q11 q40 8 q28 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 9 _ 23 rfl rfl)
     (@Tropic.Op.divRow q11 q27 _) (@Tropic.Step.cmp_link q11 q21 q13 _ (Classical.byContradiction q69) q16))) :); have q93 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q90 _ q91) _ q92 :); have q109 := (fun
     (q89 : Tropic.Cmp q11 q46 q22 q13) => have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q40 0 q22 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) q89 q96 (Tropic.Mag.twoMark q11 q63) :);
     have q98 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q40 0 q22 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q90 _ q97) (@Tropic.checked q11 q40 _ 23 rfl rfl) :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 9 _ 23 rfl rfl) (Classical.byContradiction q69) q16 q98 :); have q107 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q99 _ q106) _
     (@Tropic.Mag.plus q11 q40 q63 _ (@Tropic.Mag.weak q11 q40 q63 q21 _ _ q100 q13 _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (@weight G κ C V A qi1 f X m s h) q104 q98) _ (@Tropic.Mag.plus q11 q40 q63 _
     (@Tropic.Mag.weak q11 q40 q63 q46 q27 _ (Tropic.spot_intro q11 q40 7 q27 23 rfl rfl) q29 _ (Tropic.spot_intro q11 q40 16 q29 23 rfl rfl) q48 q71 (Tropic.Mag.twoMark q11 q63)) _ (@Tropic.Mag.weak q11 q40 q63 q46 q29 _
     (Tropic.spot_intro q11 q40 16 q29 23 rfl rfl) q31 _ (Tropic.spot_intro q11 q40 18 q31 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q61) (Tropic.Step.cmp_link _ _ _ _ q48 q71) (Tropic.Mag.twoMark q11 q63)))) :);
     have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q40 17 q32 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) q65 q77 _ (Tropic.Mag.plus _ _ _ _ q93 _ q107) (@Tropic.checked q11 q40 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q108 :) :); have q110 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q11 q40 0 q22 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 2 q21 23 rfl rfl) (Tropic.Step.cost_ub _ _ q109) q96
     (Tropic.Mag.twoMark q11 q84) :); have q122 := (Tropic.Mag.plus _ _ _ _ q88 _ (Tropic.Mag.plus _ _ _ _ q110 _ q121) :); have q123 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q40 0 q22 23 rfl rfl) _ q122
     (@Tropic.checked q11 q40 _ 23 rfl rfl) :); have q124 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 9 _ 23 rfl rfl) (Classical.byContradiction q69) q16 q123 :);
     have q125 := (Tropic.Mag.plus _ _ _ _ q124 _ (@Tropic.Mag.ofUnit q11 q40 q84 _ (Tropic.Mag.negUnit _ _ _ q105)) :); have q126 := (Tropic.Mag.plus _ _ _ _ q125 _ (@Tropic.Mag.plus q11 q40 q84 _
     (@Tropic.Mag.weak q11 q40 q84 q21 _ _ q100 q13 _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (@weight G κ C V A qi1 f X m s h) q104 q123) _ (@Tropic.Mag.plus q11 q40 q84 _ (@Tropic.Mag.weak q11 q40 q84 q46 q27 _
     (Tropic.spot_intro q11 q40 7 q27 23 rfl rfl) q29 _ (Tropic.spot_intro q11 q40 16 q29 23 rfl rfl) q48 q71 (Tropic.Mag.twoMark q11 q84)) _ (@Tropic.Mag.weak q11 q40 q84 q46 q29 _ (Tropic.spot_intro q11 q40 16 q29 23 rfl rfl) q31 _
     (Tropic.spot_intro q11 q40 18 q31 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q61) (Tropic.Step.cmp_link _ _ _ _ q48 q71) (Tropic.Mag.twoMark q11 q84)))) :); have q127 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q85 _ q86) _ q126 :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q40 17 q32 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) q65 q77 _ q127
     (@Tropic.checked q11 q40 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q128 q134) :) :); have q137 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q40 18 q31 23 rfl rfl) q136 :);
     have q138 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q137 2 :); have q139 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q60) _ q138 :); have q148 := (fun
     (q145 : Tropic.Good q11 true true q29) => Tropic.Step.cmp_link _ _ _ _ q48 q71 (Tropic.Step.sign_zero _ _ q146 q145) :); have q150 := (fun (q57 : ¬Tropic.Promo q11 true q29 q36) => have q140 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q11 q40 22 q36 23 rfl rfl) q57 :); have q141 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))) q140 2 :); have q144 := (Tropic.Lin.plus _ _ _ _ _ q141 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 25))) q143 :); (Tropic.Lin.finish q11 q40 true q29 true (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.spot_intro q11 q40 16 q29 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 22)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21))
     (Tropic.Pack.spot (Nat.pow 23 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 16)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 25))))) (Tropic.Lin.plus _ _ _ _ _ q139 _ q144) 0 (@Tropic.checked q11 q40 _ 23 rfl rfl) q148 :) :); have q151 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q150) :);
     have q152 := (Tropic.Step.cmp_link _ q46 _ _ q151 (Tropic.Step.cmp_link _ _ _ _ q48 q71) :); have q153 := (Tropic.Step.prod_nz _ q36 _ (q36 / q25) (Tropic.Op.divRow q11 q36 q25) q152 q76 :); have q156 := (Tropic.Mag.ofUnit _ _ q52 _
     (@Tropic.Mag.negUnit q11 q40 _ (@Tropic.Mag.ofMul q11 q40 q36 _ (Tropic.spot_intro q11 q40 22 q36 23 rfl rfl) q26 _ (Tropic.spot_intro q11 q40 6 q26 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 26 _ 23 rfl rfl)
     (Tropic.Op.divRow q11 q36 q25) q153)) :); have q157 := (Tropic.Mag.plus _ _ _ _ q156 _ (@Tropic.Mag.ofUnit q11 q40 q52 _ (@Tropic.Mag.ofMul q11 q40 q27 _ (Tropic.spot_intro q11 q40 7 q27 23 rfl rfl) q28 _
     (Tropic.spot_intro q11 q40 8 q28 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 9 _ 23 rfl rfl) (@Tropic.Op.divRow q11 q27 _) (@Tropic.Step.cmp_link q11 q21 q13 _ (Classical.byContradiction q69) q16))) :);
     have q161 := (Tropic.Mag.ofUnit _ _ q51 _ (@Tropic.Mag.negUnit q11 q40 _ (@Tropic.Mag.ofMul q11 q40 q36 _ (Tropic.spot_intro q11 q40 22 q36 23 rfl rfl) q26 _ (Tropic.spot_intro q11 q40 6 q26 23 rfl rfl) _ _
     (@Tropic.spot_intro q11 q40 26 _ 23 rfl rfl) (Tropic.Op.divRow q11 q36 q25) q153)) :); have q162 := (Tropic.Mag.plus _ _ _ _ q161 _ (@Tropic.Mag.ofUnit q11 q40 q51 _ (@Tropic.Mag.ofMul q11 q40 q27 _
     (Tropic.spot_intro q11 q40 7 q27 23 rfl rfl) q28 _ (Tropic.spot_intro q11 q40 8 q28 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 9 _ 23 rfl rfl) (@Tropic.Op.divRow q11 q27 _) (@Tropic.Step.cmp_link q11 q21 q13 _
     (Classical.byContradiction q69) q16))) :); have q163 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q159 _ q160) _ q162 :); have q171 := (fun (q158 : Tropic.Cmp q11 q46 q22 q13) => have q164 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q11 q40 0 q22 23 rfl rfl) _ (@Tropic.Mag.plus q11 q40 q51 _ q159 _ (@Tropic.Mag.weak q11 q40 q51 q46 q22 _ (Tropic.spot_intro q11 q40 0 q22 23 rfl rfl) q13 _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) q158 q96
     (@Tropic.Mag.twoMark q11 q51))) (@Tropic.checked q11 q40 _ 23 rfl rfl) :); have q165 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 9 _ 23 rfl rfl)
     (Classical.byContradiction q69) q16 q164 :); have q166 := (Tropic.Mag.plus _ _ _ _ q165 _ (@Tropic.Mag.ofUnit q11 q40 q51 _ (Tropic.Mag.negUnit _ _ _ q105)) :); have q167 := (Tropic.Mag.weak _ _ _ _ _ _ q100 _ _
     (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (@weight _ _ _ _ _ qi1 _ _ _ _ h) q104 q164 :); have q168 := (Tropic.Mag.plus _ _ _ _ q167 _ (@Tropic.Mag.plus q11 q40 q51 _ (@Tropic.Mag.weak q11 q40 q51 q46 q27 _
     (Tropic.spot_intro q11 q40 7 q27 23 rfl rfl) q29 _ (Tropic.spot_intro q11 q40 16 q29 23 rfl rfl) q48 q71 (@Tropic.Mag.twoMark q11 q51)) _ (@Tropic.Mag.weak q11 q40 q51 q46 q29 _ (Tropic.spot_intro q11 q40 16 q29 23 rfl rfl) q36 _
     (Tropic.spot_intro q11 q40 22 q36 23 rfl rfl) q151 (Tropic.Step.cmp_link _ _ _ _ q48 q71) (@Tropic.Mag.twoMark q11 q51))) :); have q169 := (Tropic.Mag.plus _ _ _ _ q163 _ (Tropic.Mag.plus _ _ _ _ q166 _ q168) :);
     have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q40 26 _ 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) u) q153 _ q169 (@Tropic.checked q11 q40 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q170 :) :); have q172 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q11 q40 0 q22 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 2 q21 23 rfl rfl) (Tropic.Step.cost_ub _ _ q171) q96
     (Tropic.Mag.twoMark q11 q52) :); have q174 := (Tropic.Mag.plus _ _ _ _ q154 _ (Tropic.Mag.plus _ _ _ _ q172 _ q173) :); have q175 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q40 0 q22 23 rfl rfl) _ q174
     (@Tropic.checked q11 q40 _ 23 rfl rfl) :); have q176 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 9 _ 23 rfl rfl) (Classical.byContradiction q69) q16 q175 :);
     have q177 := (Tropic.Mag.plus _ _ _ _ q176 _ (@Tropic.Mag.ofUnit q11 q40 q52 _ (Tropic.Mag.negUnit _ _ _ q105)) :); have q178 := (Tropic.Mag.plus _ _ _ _ q177 _ (@Tropic.Mag.plus q11 q40 q52 _
     (@Tropic.Mag.weak q11 q40 q52 q21 _ _ q100 q13 _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (@weight _ _ _ _ _ qi1 _ _ _ _ h) q104 q175) _ (@Tropic.Mag.plus q11 q40 q52 _ (@Tropic.Mag.weak q11 q40 q52 q46 q27 _
     (Tropic.spot_intro q11 q40 7 q27 23 rfl rfl) q29 _ (Tropic.spot_intro q11 q40 16 q29 23 rfl rfl) q48 q71 (Tropic.Mag.twoMark q11 q52)) _ (@Tropic.Mag.weak q11 q40 q52 q46 q29 _ (Tropic.spot_intro q11 q40 16 q29 23 rfl rfl) q36 _
     (Tropic.spot_intro q11 q40 22 q36 23 rfl rfl) q151 (Tropic.Step.cmp_link _ _ _ _ q48 q71) (Tropic.Mag.twoMark q11 q52)))) :); have q179 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q155 _ q157) _ q178 :);
     have q180 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q40 26 _ 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) u) q153 _ q179 (@Tropic.checked q11 q40 _ 23 rfl rfl) :);
     have q183 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q56 q180) q182 :); (Tropic.Mag.finish _ _ q183 :) :); have q185 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q40 16 q29 23 rfl rfl) q184 :);
     have q189 := (fun (q45 : ¬Tropic.Cmp q11 q46 q27 q30) => have q186 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q40 10 q30 23 rfl rfl) q45 :); have q187 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 23 16)) q185 (Tropic.Pack.spot (Nat.pow 23 10)) q186 :); (Tropic.Lin.finish q11 q40 false q27 false (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q11 q40 7 q27 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot
     (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q187) 0 (@Tropic.checked q11 q40 _ 23 rfl rfl) q71 :) :); have q190 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q189) q71 :); have q191 := (Tropic.Step.prod_nz _ q30 _
     (Scale.R.val (q23 - q24) / q25) (Tropic.Op.divRow q11 q30 q25) q190 q76 :); have q201 := (Tropic.Mag.ofUnit _ _ q15 _ (@Tropic.Mag.negUnit q11 q40 _ (@Tropic.Mag.ofMul q11 q40 q30 _ (Tropic.spot_intro q11 q40 10 q30 23 rfl rfl) q26 _
     (Tropic.spot_intro q11 q40 6 q26 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 4 _ 23 rfl rfl) (Tropic.Op.divRow q11 q30 q25) q191)) :); have q202 := (Tropic.Mag.plus _ _ _ _ q201 _ (@Tropic.Mag.ofUnit q11 q40 q15 _
     (Tropic.Mag.negUnit _ _ _ q105)) :); have q205 := (fun (q194 : Tropic.Cmp q11 q46 q22 q13) => have q197 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q40 0 q22 23 rfl rfl) _ (@Tropic.Mag.plus q11 q40 q15 _ q195 _
     (@Tropic.Mag.weak q11 q40 q15 q46 q22 _ (Tropic.spot_intro q11 q40 0 q22 23 rfl rfl) q13 _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) q194 q96 (@Tropic.Mag.twoMark q11 q15))) (@Tropic.checked q11 q40 _ 23 rfl rfl) :);
     have q198 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 9 _ 23 rfl rfl) (Classical.byContradiction q69) q16 q197 :); have q199 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q11 q40 q15 _ (@Tropic.Mag.ofMul q11 q40 q27 _ (Tropic.spot_intro q11 q40 7 q27 23 rfl rfl) q28 _ (Tropic.spot_intro q11 q40 8 q28 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 9 _ 23 rfl rfl)
     (@Tropic.Op.divRow q11 q27 _) (@Tropic.Step.cmp_link q11 q21 q13 _ (Classical.byContradiction q69) q16))) _ q198 :); have q200 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q195 _ q196) _ q199 :);
     have q203 := (Tropic.Mag.plus _ _ _ _ q202 _ (@Tropic.Mag.plus q11 q40 q15 _ (@Tropic.Mag.weak q11 q40 q15 q21 _ _ q100 q13 _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (@weight _ _ _ _ _ qi1 _ _ _ _ h) q104 q197) _
     (@Tropic.Mag.weak q11 q40 q15 q46 q27 _ (Tropic.spot_intro q11 q40 7 q27 23 rfl rfl) q30 _ (Tropic.spot_intro q11 q40 10 q30 23 rfl rfl) (Classical.byContradiction q189) q71 (@Tropic.Mag.twoMark q11 q15))) :);
     have q204 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q40 4 _ 23 rfl rfl) _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h _ _)) q191 _
     (Tropic.Mag.plus _ _ _ _ q200 _ q203) (@Tropic.checked q11 q40 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q204 :) :); have q206 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q11 q40 0 q22 23 rfl rfl) _ _
     (Tropic.spot_intro q11 q40 2 q21 23 rfl rfl) (Tropic.Step.cost_ub _ _ q205) q96 (Tropic.Mag.twoMark q11 q18) :); have q208 := (Tropic.Mag.plus _ _ _ _ q192 _ (Tropic.Mag.plus _ _ _ _ q206 _ q207) :);
     have q209 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q40 0 q22 23 rfl rfl) _ q208 (@Tropic.checked q11 q40 _ 23 rfl rfl) :); have q210 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) _ _
     (@Tropic.spot_intro q11 q40 9 _ 23 rfl rfl) (Classical.byContradiction q69) q16 q209 :); have q211 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q40 q18 _ (@Tropic.Mag.ofMul q11 q40 q27 _
     (Tropic.spot_intro q11 q40 7 q27 23 rfl rfl) q28 _ (Tropic.spot_intro q11 q40 8 q28 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 9 _ 23 rfl rfl) (@Tropic.Op.divRow q11 q27 _) (@Tropic.Step.cmp_link q11 q21 q13 _
     (Classical.byContradiction q69) q16))) _ q210 :); have q212 := (Tropic.Mag.ofUnit _ _ q18 _ (@Tropic.Mag.negUnit q11 q40 _ (@Tropic.Mag.ofMul q11 q40 q30 _ (Tropic.spot_intro q11 q40 10 q30 23 rfl rfl) q26 _
     (Tropic.spot_intro q11 q40 6 q26 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q40 4 _ 23 rfl rfl) (Tropic.Op.divRow q11 q30 q25) q191)) :); have q213 := (Tropic.Mag.plus _ _ _ _ q212 _ (@Tropic.Mag.ofUnit q11 q40 q18 _
     (Tropic.Mag.negUnit _ _ _ q105)) :); have q214 := (Tropic.Mag.plus _ _ _ _ q213 _ (@Tropic.Mag.plus q11 q40 q18 _ (@Tropic.Mag.weak q11 q40 q18 q21 _ _ q100 q13 _ (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl)
     (@weight _ _ _ _ _ qi1 _ _ _ _ h) q104 q209) _ (@Tropic.Mag.weak q11 q40 q18 q46 q27 _ (Tropic.spot_intro q11 q40 7 q27 23 rfl rfl) q30 _ (Tropic.spot_intro q11 q40 10 q30 23 rfl rfl) (Classical.byContradiction q189) q71
     (Tropic.Mag.twoMark q11 q18))) :); have q215 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q193 _ q211) _ q214 :); have q216 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q40 4 _ 23 rfl rfl) _ _
     (Tropic.spot_intro q11 q40 1 q13 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@change_pair G κ C V A qi1 X f m s h _ _)) q191 _ q215 (@Tropic.checked q11 q40 _ 23 rfl rfl) :); have q219 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q44 q216) q218 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q219 q221) :)
   exact Classical.byContradiction q223)
